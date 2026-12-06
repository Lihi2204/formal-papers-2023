module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Savvopoulos, Panayiotis Stavrinos,
   "Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime",
   arXiv:2308.13308 (v1), https://arxiv.org/abs/2308.13308, DOI:
   https://doi.org/10.1103/PhysRevD.108.044048. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13308.Defs

import Papers.arxiv_2308_13308.AdaptedCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# 4D FLRW Base Metric, Christoffel Symbols, and Cartan Nonlinear Connection

Instantiates the pseudo-Riemannian tangent-bundle framework on the 4-dimensional FLRW Lorentzian
base metric `γ(t, r, θ, φ) = diag(-1, a(t)²/(1 - κ r²), (r a(t))², (r a(t) sin θ)²)` on
`EuclideanSpace ℝ (Fin 4)` from Section 5 and Appendix A of *Anisotropic Conformal Dark Gravity on
the Lorentz Tangent Bundle Spacetime* (`arXiv:2308.13308v1`).

## Main declarations

* `flrwCoordMatrix`, `flrwBaseMetric`, `flrwBaseMetric_apply`, `metricMatrix_flrwBaseMetric`,
  `flrwBaseMetric_isSymm`, `flrwBaseMetric_nondegenerate`, `flrwMetricInv_eq_diagonal`,
  `flrwMetricInv_apply`, `differentiableAt_flrwBaseMetric`, `contDiffAt_flrwBaseMetric`.
* `baseChristoffel_flrw_eq` and all 19 non-zero FLRW Christoffel symbol evaluations
  `baseChristoffel_flrw_011` through `baseChristoffel_flrw_332`, plus vanishing of remaining
  components (`baseChristoffel_flrw_eq_zero`).
* All 16 Appendix A Cartan nonlinear connection components `cartanNonlinearConn_flrw_00` through
  `cartanNonlinearConn_flrw_33` (Eqs. (675)--(690)), repairing the spurious `y^2` factor in
  Eq. (682) (`paperAppendixAN13`, `cartanNonlinearConn_flrw_13_ne_paperAppendixAN13`).
* `nonlinIntegrability_flrw_exp_001` and `not_isIntegrableNonlinearConn_flrw_exp`, proving
  non-integrability of the Cartan nonlinear connection for the FLRW metric (`a(t) = exp t`,
  `κ = 0`).

## Source correspondence

* `apssamp.tex` (Section 5, line 448; Appendix A, lines 663--693):
  4D FLRW base metric `γ_{μν}`, Christoffel symbols `γ^λ_{μν}`, Cartan nonlinear connection
  components `N^a_μ` (Eqs. (675)--(690)), and non-integrability of the Cartan nonlinear
  connection.

## Formalization Notes

* Appendix A Eq. (682) (`apssamp.tex` line 682): the printed formula for `N^1_3` contains a
  spurious factor `y^2`, reading `-r(1 - κ r²) y^2 sin²θ y^3` instead of the true Cartan
  component `γ^1_{33} y^3 = -r(1 - κ r²) sin²θ y^3`. Verified in
  `cartanNonlinearConn_flrw_13_ne_paperAppendixAN13` and
  `cartanNonlinearConn_flrw_13_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13308

open Filter Matrix Set Topology
open scoped ContDiff

/-! ### 1. Canonical 4D FLRW Base Metric, Inverse, and Regularity -/

section FLRWMetric

/-- Coordinate matrix `γ_{μν}(x) = diag(-1, a(t)²/(1 - κ r²), (r a(t))², (r a(t) sin θ)²)` of
the 4D FLRW Lorentzian base metric (`t = x 0`, `r = x 1`, `θ = x 2`, `φ = x 3`). -/
@[nolint defsWithUnderscore]
def flrwCoordMatrix (a : ℝ → ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal
    ![-1, a (x 0) ^ 2 / (1 - κ * x 1 ^ 2), (x 1 * a (x 0)) ^ 2,
      (x 1 * a (x 0) * Real.sin (x 2)) ^ 2]

/-- Definitional formula for `flrwCoordMatrix`. -/
theorem flrwCoordMatrix_def (a : ℝ → ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    flrwCoordMatrix a κ x = Matrix.diagonal
      ![-1, a (x 0) ^ 2 / (1 - κ * x 1 ^ 2), (x 1 * a (x 0)) ^ 2,
        (x 1 * a (x 0) * Real.sin (x 2)) ^ 2] := by rfl

/-- Entrywise evaluation of `flrwCoordMatrix` along the diagonal vector. -/
theorem flrwCoordMatrix_apply (a : ℝ → ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (i j : Fin 4) :
    flrwCoordMatrix a κ x i j =
      if i = j then
        ![-1, a (x 0) ^ 2 / (1 - κ * x 1 ^ 2), (x 1 * a (x 0)) ^ 2,
          (x 1 * a (x 0) * Real.sin (x 2)) ^ 2] i
      else 0 := by
  simp only [flrwCoordMatrix_def, Matrix.diagonal_apply]

/-- `(0, 0)` entry of `flrwCoordMatrix`. -/
@[simp]
theorem flrwCoordMatrix_zero_zero (a : ℝ → ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    flrwCoordMatrix a κ x 0 0 = -1 := by
  simp [flrwCoordMatrix_def]

/-- `(1, 1)` entry of `flrwCoordMatrix`. -/
@[simp]
theorem flrwCoordMatrix_one_one (a : ℝ → ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    flrwCoordMatrix a κ x 1 1 = a (x 0) ^ 2 / (1 - κ * x 1 ^ 2) := by
  simp [flrwCoordMatrix_def]

/-- `(2, 2)` entry of `flrwCoordMatrix`. -/
@[simp]
theorem flrwCoordMatrix_two_two (a : ℝ → ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    flrwCoordMatrix a κ x 2 2 = (x 1 * a (x 0)) ^ 2 := by
  simp [flrwCoordMatrix_def]

/-- `(3, 3)` entry of `flrwCoordMatrix`. -/
@[simp]
theorem flrwCoordMatrix_three_three (a : ℝ → ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    flrwCoordMatrix a κ x 3 3 = (x 1 * a (x 0) * Real.sin (x 2)) ^ 2 := by
  simp [flrwCoordMatrix_def]

/-- Off-diagonal entries of `flrwCoordMatrix` vanish. -/
theorem flrwCoordMatrix_of_ne (a : ℝ → ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    {i j : Fin 4} (hij : i ≠ j) :
    flrwCoordMatrix a κ x i j = 0 := by
  simp [flrwCoordMatrix_def, hij]

/-- Symmetry of `flrwCoordMatrix`. -/
theorem flrwCoordMatrix_isSymm (a : ℝ → ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (flrwCoordMatrix a κ x).IsSymm := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [flrwCoordMatrix_of_ne, h, Ne.symm h]

/-- Canonical 4D FLRW base metric `γ(x)` on `EuclideanSpace ℝ (Fin 4)` as a continuous bilinear
form field. -/
@[nolint defsWithUnderscore]
def flrwBaseMetric (a : ℝ → ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  ∑ i : Fin 4, flrwCoordMatrix a κ x i i •
    ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i))

/-- Definitional formula for `flrwBaseMetric`. -/
theorem flrwBaseMetric_def (a : ℝ → ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    flrwBaseMetric a κ x =
      ∑ i : Fin 4, flrwCoordMatrix a κ x i i •
        ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i)) := by rfl

/-- Pointwise evaluation of `flrwBaseMetric` on tangent vectors `u, v`. -/
@[simp]
theorem flrwBaseMetric_apply (a : ℝ → ℝ) (κ : ℝ) (x u v : EuclideanSpace ℝ (Fin 4)) :
    flrwBaseMetric a κ x u v =
      -(u 0 * v 0) + (a (x 0) ^ 2 / (1 - κ * x 1 ^ 2)) * (u 1 * v 1) +
        (x 1 * a (x 0)) ^ 2 * (u 2 * v 2) +
        (x 1 * a (x 0) * Real.sin (x 2)) ^ 2 * (u 3 * v 3) := by
  rw [flrwBaseMetric_def]
  simp only [Fin.sum_univ_four, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, flrwCoordMatrix_zero_zero,
    flrwCoordMatrix_one_one, flrwCoordMatrix_two_two, flrwCoordMatrix_three_three]
  ring

/-- The coordinate matrix `metricMatrix (flrwBaseMetric a κ) x` equals `flrwCoordMatrix a κ x`. -/
theorem metricMatrix_flrwBaseMetric (a : ℝ → ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    metricMatrix (flrwBaseMetric a κ) x = flrwCoordMatrix a κ x := by
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> simp [metricMatrix_apply, flrwBaseMetric_apply]
  · rw [flrwCoordMatrix_of_ne a κ x hij]
    fin_cases i <;> fin_cases j <;> simp_all [metricMatrix_apply, flrwBaseMetric_apply]

/-- Symmetry of `(flrwBaseMetric a κ x).toBilinForm` everywhere. -/
theorem flrwBaseMetric_isSymm (a : ℝ → ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (flrwBaseMetric a κ x).toBilinForm.IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, flrwBaseMetric_apply]
  ring

/-- Eventual symmetry of `flrwBaseMetric a κ` in every neighborhood. -/
theorem flrwBaseMetric_eventually_isSymm (a : ℝ → ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ∀ᶠ z in 𝓝 x, (flrwBaseMetric a κ z).toBilinForm.IsSymm :=
  Filter.Eventually.of_forall fun z ↦ flrwBaseMetric_isSymm a κ z

/-- Nondegeneracy of `(flrwBaseMetric a κ x).toBilinForm` on the FLRW coordinate chart locus
(`a(t) ≠ 0`, `1 - κ r² ≠ 0`, `r ≠ 0`, `sin θ ≠ 0`). -/
theorem flrwBaseMetric_nondegenerate
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    (flrwBaseMetric a κ x).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : EuclideanSpace ℝ (Fin 4),
      (∀ v, (flrwBaseMetric a κ x).toBilinForm u v = 0) → u = 0 := by
    intro u hu
    ext i
    have hi := hu (EuclideanSpace.single i 1)
    simp only [ContinuousLinearMap.toBilinForm_apply, flrwBaseMetric_apply,
      PiLp.single_apply] at hi
    fin_cases i
    · simpa using hi
    · have hcoeff : a (x 0) ^ 2 / (1 - κ * x 1 ^ 2) ≠ 0 := div_ne_zero (pow_ne_zero 2 ha) hk
      have h' : (a (x 0) ^ 2 / (1 - κ * x 1 ^ 2)) * u 1 = 0 := by simpa using hi
      exact (mul_eq_zero.mp h').resolve_left hcoeff
    · have hcoeff : (x 1 * a (x 0)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hr ha)
      have h' : (x 1 * a (x 0)) ^ 2 * u 2 = 0 := by simpa using hi
      exact (mul_eq_zero.mp h').resolve_left hcoeff
    · have hcoeff : (x 1 * a (x 0) * Real.sin (x 2)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hr ha) hsin)
      have h' : (x 1 * a (x 0) * Real.sin (x 2)) ^ 2 * u 3 = 0 := by simpa using hi
      exact (mul_eq_zero.mp h').resolve_left hcoeff
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
    rw [(flrwBaseMetric_isSymm a κ x).eq]; exact hv u⟩

/-- Explicit diagonal form of the inverse metric `metricInv (flrwBaseMetric a κ) x` on the FLRW
chart locus. -/
theorem flrwMetricInv_eq_diagonal
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    metricInv (flrwBaseMetric a κ) x =
      Matrix.diagonal
        ![-1, (1 - κ * x 1 ^ 2) / a (x 0) ^ 2, 1 / (x 1 * a (x 0)) ^ 2,
          1 / (x 1 * a (x 0) * Real.sin (x 2)) ^ 2] := by
  rw [metricInv_def, metricMatrix_flrwBaseMetric]
  refine Matrix.inv_eq_left_inv ?_
  rw [flrwCoordMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> simp <;> field_simp [ha, hk, hr, hsin]
  · simp [hij]

/-- Entrywise evaluation of `metricInv (flrwBaseMetric a κ) x` on the FLRW chart locus. -/
theorem flrwMetricInv_apply
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) (i j : Fin 4) :
    metricInv (flrwBaseMetric a κ) x i j =
      Matrix.diagonal
        ![-1, (1 - κ * x 1 ^ 2) / a (x 0) ^ 2, 1 / (x 1 * a (x 0)) ^ 2,
          1 / (x 1 * a (x 0) * Real.sin (x 2)) ^ 2] i j := by
  rw [flrwMetricInv_eq_diagonal ha hk hr hsin]

/-- `(0, 0)` entry of `metricInv (flrwBaseMetric a κ) x`. -/
theorem flrwMetricInv_zero_zero
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    metricInv (flrwBaseMetric a κ) x 0 0 = -1 := by
  simp [flrwMetricInv_eq_diagonal ha hk hr hsin]

/-- `(1, 1)` entry of `metricInv (flrwBaseMetric a κ) x`. -/
theorem flrwMetricInv_one_one
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    metricInv (flrwBaseMetric a κ) x 1 1 = (1 - κ * x 1 ^ 2) / a (x 0) ^ 2 := by
  simp [flrwMetricInv_eq_diagonal ha hk hr hsin]

/-- `(2, 2)` entry of `metricInv (flrwBaseMetric a κ) x`. -/
theorem flrwMetricInv_two_two
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    metricInv (flrwBaseMetric a κ) x 2 2 = 1 / (x 1 * a (x 0)) ^ 2 := by
  simp [flrwMetricInv_eq_diagonal ha hk hr hsin]

/-- `(3, 3)` entry of `metricInv (flrwBaseMetric a κ) x`. -/
theorem flrwMetricInv_three_three
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    metricInv (flrwBaseMetric a κ) x 3 3 = 1 / (x 1 * a (x 0) * Real.sin (x 2)) ^ 2 := by
  simp [flrwMetricInv_eq_diagonal ha hk hr hsin]

/-- Off-diagonal entries of `metricInv (flrwBaseMetric a κ) x` vanish. -/
theorem flrwMetricInv_of_ne
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) {i j : Fin 4} (hij : i ≠ j) :
    metricInv (flrwBaseMetric a κ) x i j = 0 := by
  simp [flrwMetricInv_eq_diagonal ha hk hr hsin, hij]

private lemma differentiableAt_flrwCoord_diag
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha : DifferentiableAt ℝ a (x 0)) (hk : 1 - κ * x 1 ^ 2 ≠ 0) (i : Fin 4) :
    DifferentiableAt ℝ (fun z ↦ flrwCoordMatrix a κ z i i) x := by
  have hp0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).differentiableAt
  have hp2 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).differentiableAt
  have hax : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ a (z 0)) x :=
    ha.comp x hp0
  have h0 : DifferentiableAt ℝ (fun z ↦ flrwCoordMatrix a κ z 0 0) x := by
    simp only [flrwCoordMatrix_zero_zero]; exact differentiableAt_const (-1 : ℝ)
  have h1 : DifferentiableAt ℝ (fun z ↦ flrwCoordMatrix a κ z 1 1) x := by
    simp only [flrwCoordMatrix_one_one, div_eq_mul_inv]
    exact (hax.fun_pow 2).fun_mul ((((hp1.fun_pow 2).const_mul κ).const_sub 1).fun_inv hk)
  have h2 : DifferentiableAt ℝ (fun z ↦ flrwCoordMatrix a κ z 2 2) x := by
    simp only [flrwCoordMatrix_two_two]
    exact (hp1.fun_mul hax).fun_pow 2
  have h3 : DifferentiableAt ℝ (fun z ↦ flrwCoordMatrix a κ z 3 3) x := by
    simp only [flrwCoordMatrix_three_three]
    exact ((hp1.fun_mul hax).fun_mul (Real.differentiable_sin.differentiableAt.comp x hp2)).fun_pow
      2
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Differentiability of `flrwBaseMetric a κ` at `x` when `a` is differentiable at `x 0` and
`1 - κ (x 1)^2 ≠ 0`. -/
theorem differentiableAt_flrwBaseMetric
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha : DifferentiableAt ℝ a (x 0)) (hk : 1 - κ * x 1 ^ 2 ≠ 0) :
    DifferentiableAt ℝ (flrwBaseMetric a κ) x := by
  have hfun : flrwBaseMetric a κ = fun z ↦ ∑ i : Fin 4, flrwCoordMatrix a κ z i i •
      ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i)) :=
    funext (flrwBaseMetric_def a κ)
  rw [hfun]
  exact DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_flrwCoord_diag ha hk i).smul_const _

/-- `C^k` regularity of `flrwBaseMetric a κ` at `x` when `a` is `C^k` at `x 0` and
`1 - κ (x 1)^2 ≠ 0`. -/
theorem contDiffAt_flrwBaseMetric
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)} {k : WithTop ℕ∞}
    (ha : ContDiffAt ℝ k a (x 0)) (hk : 1 - κ * x 1 ^ 2 ≠ 0) :
    ContDiffAt ℝ k (flrwBaseMetric a κ) x := by
  let p0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hp0 : ContDiffAt ℝ k (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) x := p0.contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ k (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) x := p1.contDiff.contDiffAt
  have hp2 : ContDiffAt ℝ k (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 2) x := p2.contDiff.contDiffAt
  have hax : ContDiffAt ℝ k (fun z : EuclideanSpace ℝ (Fin 4) ↦ a (z 0)) x :=
    ContDiffAt.comp x ha hp0
  have h0 : ContDiffAt ℝ k (fun z ↦ flrwCoordMatrix a κ z 0 0) x := by
    simp only [flrwCoordMatrix_zero_zero]; exact contDiffAt_const
  have h1 : ContDiffAt ℝ k (fun z ↦ flrwCoordMatrix a κ z 1 1) x := by
    simp only [flrwCoordMatrix_one_one]
    exact ContDiffAt.fun_div (ContDiffAt.pow hax 2)
      (ContDiffAt.sub contDiffAt_const
        (ContDiffAt.mul contDiffAt_const (ContDiffAt.pow hp1 2))) hk
  have h2 : ContDiffAt ℝ k (fun z ↦ flrwCoordMatrix a κ z 2 2) x := by
    simp only [flrwCoordMatrix_two_two]
    exact ContDiffAt.pow (ContDiffAt.mul hp1 hax) 2
  have h3 : ContDiffAt ℝ k (fun z ↦ flrwCoordMatrix a κ z 3 3) x := by
    simp only [flrwCoordMatrix_three_three]
    exact ContDiffAt.pow
      (ContDiffAt.mul (ContDiffAt.mul hp1 hax)
        (ContDiffAt.comp x Real.contDiff_sin.contDiffAt hp2)) 2
  have hdiag (i : Fin 4) : ContDiffAt ℝ k (fun z ↦ flrwCoordMatrix a κ z i i) x := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hfun : flrwBaseMetric a κ = fun z ↦ ∑ i : Fin 4, flrwCoordMatrix a κ z i i •
      ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i)) :=
    funext (flrwBaseMetric_def a κ)
  rw [hfun]
  exact ContDiffAt.sum fun i _ ↦ (hdiag i).smul_const _

end FLRWMetric

/-! ### 2. Partial Derivatives and FLRW Base Christoffel Symbols -/

section FLRWChristoffel

private lemma partialDeriv_eq_deriv_line
    {f : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hf : DifferentiableAt ℝ f x) (mu : Fin 4) {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single mu 1)) d 0) :
    FinslerGeometry.partialDeriv f x mu = d := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single mu (1 : ℝ))
      (EuclideanSpace.single mu 1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single mu (1 : ℝ)))
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single mu (1 : ℝ)) := by
    simpa [zero_smul, add_zero] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hline).unique hd

private lemma coord_add_smul_single
    (x : EuclideanSpace ℝ (Fin 4)) (s : ℝ) (mu k : Fin 4) :
    (x + s • EuclideanSpace.single mu (1 : ℝ)) k = x k + if k = mu then s else 0 := by
  simp [PiLp.single_apply]

private lemma hasDerivAt_shift (c : ℝ) : HasDerivAt (fun s : ℝ ↦ c + s) 1 0 := by
  simpa using (hasDerivAt_const (0 : ℝ) c).fun_add (hasDerivAt_id (0 : ℝ))

private lemma hasDerivAt_comp_shift {f : ℝ → ℝ} {c f' : ℝ} (hf : HasDerivAt f f' c) :
    HasDerivAt (fun s : ℝ ↦ f (c + s)) f' 0 := by
  simpa [Function.comp_def] using hf.comp_of_eq 0 (hasDerivAt_shift c) (add_zero c).symm

private lemma partialDeriv_flrwCoordMatrix_of_ne
    (a : ℝ → ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    {i j : Fin 4} (hij : i ≠ j) (mu : Fin 4) :
    FinslerGeometry.partialDeriv (fun z ↦ flrwCoordMatrix a κ z i j) x mu = 0 := by
  have hfun : (fun z ↦ flrwCoordMatrix a κ z i j) = fun _ ↦ 0 :=
    funext fun z ↦ flrwCoordMatrix_of_ne a κ z hij
  simp [FinslerGeometry.partialDeriv_apply, hfun]

private lemma partialDeriv_flrwCoordMatrix_00
    (a : ℝ → ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (mu : Fin 4) :
    FinslerGeometry.partialDeriv (fun z ↦ flrwCoordMatrix a κ z 0 0) x mu = 0 := by
  simp [FinslerGeometry.partialDeriv_apply, flrwCoordMatrix_zero_zero]

private lemma partialDeriv_flrwCoordMatrix_11
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha : DifferentiableAt ℝ a (x 0)) (hk : 1 - κ * x 1 ^ 2 ≠ 0) (mu : Fin 4) :
    FinslerGeometry.partialDeriv (fun z ↦ flrwCoordMatrix a κ z 1 1) x mu =
      match mu with
      | 0 => 2 * a (x 0) * deriv a (x 0) / (1 - κ * x 1 ^ 2)
      | 1 => 2 * κ * x 1 * a (x 0) ^ 2 / (1 - κ * x 1 ^ 2) ^ 2
      | _ => 0 := by
  have hd := differentiableAt_flrwCoord_diag ha hk 1
  refine partialDeriv_eq_deriv_line hd mu ?_
  simp only [flrwCoordMatrix_one_one, coord_add_smul_single]
  fin_cases mu
  · norm_num [Fin.ext_iff]
    have ha0 := hasDerivAt_comp_shift ha.hasDerivAt
    have hdiv := (ha0.fun_pow 2).div_const (1 - κ * x 1 ^ 2)
    convert hdiv using 1
    simp only [add_zero, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  · norm_num [Fin.ext_iff]
    have hdenom : HasDerivAt (fun s : ℝ ↦ 1 - κ * (x 1 + s) ^ 2) (-2 * κ * x 1) 0 := by
      have hp := (((hasDerivAt_shift (x 1)).fun_pow 2).const_mul κ).const_sub 1
      convert hp using 1
      ring
    have hinv := (hdenom.fun_inv (by simpa using hk)).const_mul (a (x 0) ^ 2)
    simp_rw [div_eq_mul_inv]
    convert hinv using 1
    ring
  · norm_num [Fin.ext_iff]
    exact hasDerivAt_const (0 : ℝ) _
  · norm_num [Fin.ext_iff]
    exact hasDerivAt_const (0 : ℝ) _

private lemma partialDeriv_flrwCoordMatrix_22
    {a : ℝ → ℝ} (κ : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (ha : DifferentiableAt ℝ a (x 0)) (hk : 1 - κ * x 1 ^ 2 ≠ 0) (mu : Fin 4) :
    FinslerGeometry.partialDeriv (fun z ↦ flrwCoordMatrix a κ z 2 2) x mu =
      match mu with
      | 0 => 2 * x 1 ^ 2 * a (x 0) * deriv a (x 0)
      | 1 => 2 * x 1 * a (x 0) ^ 2
      | _ => 0 := by
  have hd := differentiableAt_flrwCoord_diag ha hk 2
  refine partialDeriv_eq_deriv_line hd mu ?_
  simp only [flrwCoordMatrix_two_two, coord_add_smul_single]
  fin_cases mu
  · norm_num [Fin.ext_iff]
    have ha0 := hasDerivAt_comp_shift ha.hasDerivAt
    have hp := (ha0.const_mul (x 1)).fun_pow 2
    convert hp using 1
    simp only [add_zero, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring
  · norm_num [Fin.ext_iff]
    have hp := ((hasDerivAt_shift (x 1)).mul_const (a (x 0))).fun_pow 2
    convert hp using 1
    ring
  · norm_num [Fin.ext_iff]
    exact hasDerivAt_const (0 : ℝ) _
  · norm_num [Fin.ext_iff]
    exact hasDerivAt_const (0 : ℝ) _

private lemma partialDeriv_flrwCoordMatrix_33
    {a : ℝ → ℝ} (κ : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (ha : DifferentiableAt ℝ a (x 0)) (hk : 1 - κ * x 1 ^ 2 ≠ 0) (mu : Fin 4) :
    FinslerGeometry.partialDeriv (fun z ↦ flrwCoordMatrix a κ z 3 3) x mu =
      match mu with
      | 0 => 2 * x 1 ^ 2 * Real.sin (x 2) ^ 2 * a (x 0) * deriv a (x 0)
      | 1 => 2 * x 1 * a (x 0) ^ 2 * Real.sin (x 2) ^ 2
      | 2 => 2 * x 1 ^ 2 * a (x 0) ^ 2 * Real.sin (x 2) * Real.cos (x 2)
      | 3 => 0 := by
  have hd := differentiableAt_flrwCoord_diag ha hk 3
  refine partialDeriv_eq_deriv_line hd mu ?_
  simp only [flrwCoordMatrix_three_three, coord_add_smul_single]
  fin_cases mu
  · norm_num [Fin.ext_iff]
    have ha0 := hasDerivAt_comp_shift ha.hasDerivAt
    have hp := ((ha0.const_mul (x 1)).mul_const (Real.sin (x 2))).fun_pow 2
    convert hp using 1
    simp only [add_zero, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring
  · norm_num [Fin.ext_iff]
    have hp := (((hasDerivAt_shift (x 1)).mul_const (a (x 0))).mul_const (Real.sin (x 2))).fun_pow
      2
    convert hp using 1
    ring
  · norm_num [Fin.ext_iff]
    have hsin := hasDerivAt_comp_shift (Real.hasDerivAt_sin (x 2))
    have hp := (hsin.const_mul (x 1 * a (x 0))).fun_pow 2
    convert hp using 1
    simp only [add_zero, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring
  · norm_num [Fin.ext_iff]
    exact hasDerivAt_const (0 : ℝ) _

private lemma partialDeriv_flrwCoordMatrix_eq
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha : DifferentiableAt ℝ a (x 0)) (hk : 1 - κ * x 1 ^ 2 ≠ 0) (i j mu : Fin 4) :
    FinslerGeometry.partialDeriv (fun z ↦ metricMatrix (flrwBaseMetric a κ) z i j) x mu =
      match i, j, mu with
      | 1, 1, 0 => 2 * a (x 0) * deriv a (x 0) / (1 - κ * x 1 ^ 2)
      | 1, 1, 1 => 2 * κ * x 1 * a (x 0) ^ 2 / (1 - κ * x 1 ^ 2) ^ 2
      | 2, 2, 0 => 2 * x 1 ^ 2 * a (x 0) * deriv a (x 0)
      | 2, 2, 1 => 2 * x 1 * a (x 0) ^ 2
      | 3, 3, 0 => 2 * x 1 ^ 2 * Real.sin (x 2) ^ 2 * a (x 0) * deriv a (x 0)
      | 3, 3, 1 => 2 * x 1 * a (x 0) ^ 2 * Real.sin (x 2) ^ 2
      | 3, 3, 2 => 2 * x 1 ^ 2 * a (x 0) ^ 2 * Real.sin (x 2) * Real.cos (x 2)
      | _, _, _ => 0 := by
  have hfun : (fun z ↦ metricMatrix (flrwBaseMetric a κ) z i j) =
      fun z ↦ flrwCoordMatrix a κ z i j :=
    funext fun z ↦ congrFun (congrFun (metricMatrix_flrwBaseMetric a κ z) i) j
  rw [hfun]
  by_cases hij : i = j
  · subst hij
    have h0 := partialDeriv_flrwCoordMatrix_00 a κ x mu
    have h1 := partialDeriv_flrwCoordMatrix_11 ha hk mu
    have h2 := partialDeriv_flrwCoordMatrix_22 κ ha hk mu
    have h3 := partialDeriv_flrwCoordMatrix_33 κ ha hk mu
    fin_cases i
    · change FinslerGeometry.partialDeriv (fun z ↦ flrwCoordMatrix a κ z 0 0) x mu = _
      rw [h0]; rfl
    · change FinslerGeometry.partialDeriv (fun z ↦ flrwCoordMatrix a κ z 1 1) x mu = _
      rw [h1]; fin_cases mu <;> rfl
    · change FinslerGeometry.partialDeriv (fun z ↦ flrwCoordMatrix a κ z 2 2) x mu = _
      rw [h2]; fin_cases mu <;> rfl
    · change FinslerGeometry.partialDeriv (fun z ↦ flrwCoordMatrix a κ z 3 3) x mu = _
      rw [h3]; fin_cases mu <;> rfl
  · rw [partialDeriv_flrwCoordMatrix_of_ne a κ x hij mu]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

private lemma baseChristoffel_flrw_collapse
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0))
    (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) (lam mu nu : Fin 4) :
    baseChristoffel (flrwBaseMetric a κ) x lam mu nu =
      2⁻¹ * (metricInv (flrwBaseMetric a κ) x lam lam *
        (FinslerGeometry.partialDeriv
            (fun z ↦ metricMatrix (flrwBaseMetric a κ) z nu lam) x mu +
          FinslerGeometry.partialDeriv
            (fun z ↦ metricMatrix (flrwBaseMetric a κ) z mu lam) x nu -
          FinslerGeometry.partialDeriv
            (fun z ↦ metricMatrix (flrwBaseMetric a κ) z mu nu) x lam)) := by
  rw [baseChristoffel_eq (differentiableAt_flrwBaseMetric hdiff hk)
    (flrwBaseMetric_isSymm a κ x) (flrwBaseMetric_nondegenerate ha hk hr hsin)]
  congr 1
  refine Finset.sum_eq_single lam (fun rho _ hrho ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
  rw [flrwMetricInv_of_ne ha hk hr hsin hrho.symm, zero_mul]

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private lemma baseChristoffel_flrw_lam0
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0))
    (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) (mu nu : Fin 4) :
    baseChristoffel (flrwBaseMetric a κ) x 0 mu nu =
      match mu, nu with
      | 1, 1 => a (x 0) * deriv a (x 0) / (1 - κ * x 1 ^ 2)
      | 2, 2 => x 1 ^ 2 * a (x 0) * deriv a (x 0)
      | 3, 3 => x 1 ^ 2 * Real.sin (x 2) ^ 2 * a (x 0) * deriv a (x 0)
      | _, _ => 0 := by
  rw [baseChristoffel_flrw_collapse hdiff ha hk hr hsin,
    flrwMetricInv_zero_zero ha hk hr hsin,
    partialDeriv_flrwCoordMatrix_eq hdiff hk nu 0 mu,
    partialDeriv_flrwCoordMatrix_eq hdiff hk mu 0 nu,
    partialDeriv_flrwCoordMatrix_eq hdiff hk mu nu 0]
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    simp only <;> ring

private lemma baseChristoffel_flrw_lam1
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0))
    (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) (mu nu : Fin 4) :
    baseChristoffel (flrwBaseMetric a κ) x 1 mu nu =
      match mu, nu with
      | 0, 1 => deriv a (x 0) / a (x 0)
      | 1, 0 => deriv a (x 0) / a (x 0)
      | 1, 1 => κ * x 1 / (1 - κ * x 1 ^ 2)
      | 2, 2 => -x 1 * (1 - κ * x 1 ^ 2)
      | 3, 3 => -x 1 * (1 - κ * x 1 ^ 2) * Real.sin (x 2) ^ 2
      | _, _ => 0 := by
  rw [baseChristoffel_flrw_collapse hdiff ha hk hr hsin,
    flrwMetricInv_one_one ha hk hr hsin,
    partialDeriv_flrwCoordMatrix_eq hdiff hk nu 1 mu,
    partialDeriv_flrwCoordMatrix_eq hdiff hk mu 1 nu,
    partialDeriv_flrwCoordMatrix_eq hdiff hk mu nu 1]
  have ha2 : a (x 0) ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hk2 : (1 - κ * x 1 ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hk
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    simp only <;>
    first | ring1 | (field_simp [ha, ha2, hk, hk2]; ring1)

private lemma baseChristoffel_flrw_lam2
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0))
    (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) (mu nu : Fin 4) :
    baseChristoffel (flrwBaseMetric a κ) x 2 mu nu =
      match mu, nu with
      | 0, 2 => deriv a (x 0) / a (x 0)
      | 2, 0 => deriv a (x 0) / a (x 0)
      | 1, 2 => 1 / x 1
      | 2, 1 => 1 / x 1
      | 3, 3 => -Real.sin (x 2) * Real.cos (x 2)
      | _, _ => 0 := by
  rw [baseChristoffel_flrw_collapse hdiff ha hk hr hsin,
    flrwMetricInv_two_two ha hk hr hsin,
    partialDeriv_flrwCoordMatrix_eq hdiff hk nu 2 mu,
    partialDeriv_flrwCoordMatrix_eq hdiff hk mu 2 nu,
    partialDeriv_flrwCoordMatrix_eq hdiff hk mu nu 2]
  have hra : (x 1 * a (x 0)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hr ha)
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    simp only <;>
    first | ring1 | (field_simp [ha, hr, hra]; ring1)

private lemma baseChristoffel_flrw_lam3
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0))
    (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) (mu nu : Fin 4) :
    baseChristoffel (flrwBaseMetric a κ) x 3 mu nu =
      match mu, nu with
      | 0, 3 => deriv a (x 0) / a (x 0)
      | 3, 0 => deriv a (x 0) / a (x 0)
      | 1, 3 => 1 / x 1
      | 3, 1 => 1 / x 1
      | 2, 3 => Real.cos (x 2) / Real.sin (x 2)
      | 3, 2 => Real.cos (x 2) / Real.sin (x 2)
      | _, _ => 0 := by
  rw [baseChristoffel_flrw_collapse hdiff ha hk hr hsin,
    flrwMetricInv_three_three ha hk hr hsin,
    partialDeriv_flrwCoordMatrix_eq hdiff hk nu 3 mu,
    partialDeriv_flrwCoordMatrix_eq hdiff hk mu 3 nu,
    partialDeriv_flrwCoordMatrix_eq hdiff hk mu nu 3]
  have hden : (x 1 * a (x 0) * Real.sin (x 2)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hr ha) hsin)
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    simp only <;>
    first | ring1 | (field_simp [ha, hr, hsin, hden]; ring1)

/-- Complete coordinate formula for all 64 Christoffel symbols `γ^λ_{μν}` of the 4D FLRW base
metric on the chart locus. -/
theorem baseChristoffel_flrw_eq
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0))
    (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) (lam mu nu : Fin 4) :
    baseChristoffel (flrwBaseMetric a κ) x lam mu nu =
      match lam, mu, nu with
      | 0, 1, 1 => a (x 0) * deriv a (x 0) / (1 - κ * x 1 ^ 2)
      | 0, 2, 2 => x 1 ^ 2 * a (x 0) * deriv a (x 0)
      | 0, 3, 3 => x 1 ^ 2 * Real.sin (x 2) ^ 2 * a (x 0) * deriv a (x 0)
      | 1, 0, 1 => deriv a (x 0) / a (x 0)
      | 1, 1, 0 => deriv a (x 0) / a (x 0)
      | 1, 1, 1 => κ * x 1 / (1 - κ * x 1 ^ 2)
      | 1, 2, 2 => -x 1 * (1 - κ * x 1 ^ 2)
      | 1, 3, 3 => -x 1 * (1 - κ * x 1 ^ 2) * Real.sin (x 2) ^ 2
      | 2, 0, 2 => deriv a (x 0) / a (x 0)
      | 2, 2, 0 => deriv a (x 0) / a (x 0)
      | 2, 1, 2 => 1 / x 1
      | 2, 2, 1 => 1 / x 1
      | 2, 3, 3 => -Real.sin (x 2) * Real.cos (x 2)
      | 3, 0, 3 => deriv a (x 0) / a (x 0)
      | 3, 3, 0 => deriv a (x 0) / a (x 0)
      | 3, 1, 3 => 1 / x 1
      | 3, 3, 1 => 1 / x 1
      | 3, 2, 3 => Real.cos (x 2) / Real.sin (x 2)
      | 3, 3, 2 => Real.cos (x 2) / Real.sin (x 2)
      | _, _, _ => 0 := by
  fin_cases lam
  · change baseChristoffel (flrwBaseMetric a κ) x 0 mu nu = _
    rw [baseChristoffel_flrw_lam0 hdiff ha hk hr hsin]; fin_cases mu <;> fin_cases nu <;> rfl
  · change baseChristoffel (flrwBaseMetric a κ) x 1 mu nu = _
    rw [baseChristoffel_flrw_lam1 hdiff ha hk hr hsin]; fin_cases mu <;> fin_cases nu <;> rfl
  · change baseChristoffel (flrwBaseMetric a κ) x 2 mu nu = _
    rw [baseChristoffel_flrw_lam2 hdiff ha hk hr hsin]; fin_cases mu <;> fin_cases nu <;> rfl
  · change baseChristoffel (flrwBaseMetric a κ) x 3 mu nu = _
    rw [baseChristoffel_flrw_lam3 hdiff ha hk hr hsin]; fin_cases mu <;> fin_cases nu <;> rfl

/-- Explicit FLRW Christoffel symbol `γ^0_{11} = a a' / (1 - κ r²)`. -/
theorem baseChristoffel_flrw_011 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 0 1 1 =
      a (x 0) * deriv a (x 0) / (1 - κ * x 1 ^ 2) :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 0 1 1

/-- Explicit FLRW Christoffel symbol `γ^0_{22} = r² a a'`. -/
theorem baseChristoffel_flrw_022 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 0 2 2 = x 1 ^ 2 * a (x 0) * deriv a (x 0) :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 0 2 2

/-- Explicit FLRW Christoffel symbol `γ^0_{33} = r² sin²θ a a'`. -/
theorem baseChristoffel_flrw_033 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 0 3 3 =
      x 1 ^ 2 * Real.sin (x 2) ^ 2 * a (x 0) * deriv a (x 0) :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 0 3 3

/-- Explicit FLRW Christoffel symbol `γ^1_{01} = a'/a`. -/
theorem baseChristoffel_flrw_101 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 1 0 1 = deriv a (x 0) / a (x 0) :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 1 0 1

/-- Explicit FLRW Christoffel symbol `γ^1_{10} = a'/a`. -/
theorem baseChristoffel_flrw_110 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 1 1 0 = deriv a (x 0) / a (x 0) :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 1 1 0

/-- Explicit FLRW Christoffel symbol `γ^1_{11} = κ r / (1 - κ r²)`. -/
theorem baseChristoffel_flrw_111 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 1 1 1 = κ * x 1 / (1 - κ * x 1 ^ 2) :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 1 1 1

/-- Explicit FLRW Christoffel symbol `γ^1_{22} = -r (1 - κ r²)`. -/
theorem baseChristoffel_flrw_122 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 1 2 2 = -x 1 * (1 - κ * x 1 ^ 2) :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 1 2 2

/-- Explicit FLRW Christoffel symbol `γ^1_{33} = -r (1 - κ r²) sin²θ`. -/
theorem baseChristoffel_flrw_133 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 1 3 3 =
      -x 1 * (1 - κ * x 1 ^ 2) * Real.sin (x 2) ^ 2 :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 1 3 3

/-- Explicit FLRW Christoffel symbol `γ^2_{02} = a'/a`. -/
theorem baseChristoffel_flrw_202 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 2 0 2 = deriv a (x 0) / a (x 0) :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 2 0 2

/-- Explicit FLRW Christoffel symbol `γ^2_{20} = a'/a`. -/
theorem baseChristoffel_flrw_220 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 2 2 0 = deriv a (x 0) / a (x 0) :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 2 2 0

/-- Explicit FLRW Christoffel symbol `γ^2_{12} = 1/r`. -/
theorem baseChristoffel_flrw_212 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 2 1 2 = 1 / x 1 :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 2 1 2

/-- Explicit FLRW Christoffel symbol `γ^2_{21} = 1/r`. -/
theorem baseChristoffel_flrw_221 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 2 2 1 = 1 / x 1 :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 2 2 1

/-- Explicit FLRW Christoffel symbol `γ^2_{33} = -sin θ cos θ`. -/
theorem baseChristoffel_flrw_233 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 2 3 3 = -Real.sin (x 2) * Real.cos (x 2) :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 2 3 3

/-- Explicit FLRW Christoffel symbol `γ^3_{03} = a'/a`. -/
theorem baseChristoffel_flrw_303 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 3 0 3 = deriv a (x 0) / a (x 0) :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 3 0 3

/-- Explicit FLRW Christoffel symbol `γ^3_{30} = a'/a`. -/
theorem baseChristoffel_flrw_330 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 3 3 0 = deriv a (x 0) / a (x 0) :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 3 3 0

/-- Explicit FLRW Christoffel symbol `γ^3_{13} = 1/r`. -/
theorem baseChristoffel_flrw_313 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 3 1 3 = 1 / x 1 :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 3 1 3

/-- Explicit FLRW Christoffel symbol `γ^3_{31} = 1/r`. -/
theorem baseChristoffel_flrw_331 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 3 3 1 = 1 / x 1 :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 3 3 1

/-- Explicit FLRW Christoffel symbol `γ^3_{23} = cos θ / sin θ`. -/
theorem baseChristoffel_flrw_323 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 3 2 3 = Real.cos (x 2) / Real.sin (x 2) :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 3 2 3

/-- Explicit FLRW Christoffel symbol `γ^3_{32} = cos θ / sin θ`. -/
theorem baseChristoffel_flrw_332 {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseChristoffel (flrwBaseMetric a κ) x 3 3 2 = Real.cos (x 2) / Real.sin (x 2) :=
  baseChristoffel_flrw_eq hdiff ha hk hr hsin 3 3 2

/-- All remaining 45 Christoffel symbol components of `flrwBaseMetric a κ` vanish on the chart
locus. -/
theorem baseChristoffel_flrw_eq_zero
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) {lam mu nu : Fin 4}
    (hmem : (lam, mu, nu) ∉
      ({(0, 1, 1), (0, 2, 2), (0, 3, 3),
        (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 2, 2), (1, 3, 3),
        (2, 0, 2), (2, 2, 0), (2, 1, 2), (2, 2, 1), (2, 3, 3),
        (3, 0, 3), (3, 3, 0), (3, 1, 3), (3, 3, 1), (3, 2, 3), (3, 3, 2)} :
        Finset (Fin 4 × Fin 4 × Fin 4))) :
    baseChristoffel (flrwBaseMetric a κ) x lam mu nu = 0 := by
  rw [baseChristoffel_flrw_eq hdiff ha hk hr hsin]
  fin_cases lam <;> fin_cases mu <;> fin_cases nu <;>
    first | rfl | exact False.elim (hmem (by decide))

end FLRWChristoffel

/-! ### 3. Appendix A: Cartan Nonlinear Connection Components, Erratum, and Non-Integrability -/

section FLRWAppendixA

/-- Appendix A Eq. (675): `N^0_0 = 0`. -/
theorem cartanNonlinearConn_flrw_00
    {a : ℝ → ℝ} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    cartanNonlinearConn (flrwBaseMetric a κ) p 0 0 = 0 := by
  rw [cartanNonlinearConn_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- Appendix A Eq. (676): `N^0_1 = (a a' / (1 - κ r²)) y^1`. -/
theorem cartanNonlinearConn_flrw_01
    {a : ℝ → ℝ} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    cartanNonlinearConn (flrwBaseMetric a κ) p 0 1 =
      (a (p.1 0) * deriv a (p.1 0) / (1 - κ * p.1 1 ^ 2)) * p.2 1 := by
  rw [cartanNonlinearConn_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- Appendix A Eq. (677): `N^0_2 = a a' r² y^2`. -/
theorem cartanNonlinearConn_flrw_02
    {a : ℝ → ℝ} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    cartanNonlinearConn (flrwBaseMetric a κ) p 0 2 =
      a (p.1 0) * deriv a (p.1 0) * p.1 1 ^ 2 * p.2 2 := by
  rw [cartanNonlinearConn_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- Appendix A Eq. (678): `N^0_3 = a a' r² sin²θ y^3`. -/
theorem cartanNonlinearConn_flrw_03
    {a : ℝ → ℝ} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    cartanNonlinearConn (flrwBaseMetric a κ) p 0 3 =
      a (p.1 0) * deriv a (p.1 0) * p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * p.2 3 := by
  rw [cartanNonlinearConn_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- Appendix A Eq. (679): `N^1_0 = (a'/a) y^1`. -/
theorem cartanNonlinearConn_flrw_10
    {a : ℝ → ℝ} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    cartanNonlinearConn (flrwBaseMetric a κ) p 1 0 = (deriv a (p.1 0) / a (p.1 0)) * p.2 1 := by
  rw [cartanNonlinearConn_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- Appendix A Eq. (680): `N^1_1 = (a'/a) y^0 + (κ r / (1 - κ r²)) y^1`. -/
theorem cartanNonlinearConn_flrw_11
    {a : ℝ → ℝ} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    cartanNonlinearConn (flrwBaseMetric a κ) p 1 1 =
      (deriv a (p.1 0) / a (p.1 0)) * p.2 0 +
        (κ * p.1 1 / (1 - κ * p.1 1 ^ 2)) * p.2 1 := by
  rw [cartanNonlinearConn_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- Appendix A Eq. (681): `N^1_2 = -r (1 - κ r²) y^2`. -/
theorem cartanNonlinearConn_flrw_12
    {a : ℝ → ℝ} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    cartanNonlinearConn (flrwBaseMetric a κ) p 1 2 = -p.1 1 * (1 - κ * p.1 1 ^ 2) * p.2 2 := by
  rw [cartanNonlinearConn_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- Repaired Appendix A Eq. (682): `N^1_3 = -r (1 - κ r²) sin²θ y^3` (without the spurious
`y^2` factor printed in `apssamp.tex`). -/
theorem cartanNonlinearConn_flrw_13
    {a : ℝ → ℝ} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    cartanNonlinearConn (flrwBaseMetric a κ) p 1 3 =
      -p.1 1 * (1 - κ * p.1 1 ^ 2) * Real.sin (p.1 2) ^ 2 * p.2 3 := by
  rw [cartanNonlinearConn_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- Appendix A Eq. (683): `N^2_0 = (a'/a) y^2`. -/
theorem cartanNonlinearConn_flrw_20
    {a : ℝ → ℝ} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    cartanNonlinearConn (flrwBaseMetric a κ) p 2 0 = (deriv a (p.1 0) / a (p.1 0)) * p.2 2 := by
  rw [cartanNonlinearConn_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- Appendix A Eq. (684): `N^2_1 = (1/r) y^2`. -/
theorem cartanNonlinearConn_flrw_21
    {a : ℝ → ℝ} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    cartanNonlinearConn (flrwBaseMetric a κ) p 2 1 = (1 / p.1 1) * p.2 2 := by
  rw [cartanNonlinearConn_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- Appendix A Eq. (685): `N^2_2 = (a'/a) y^0 + (1/r) y^1`. -/
theorem cartanNonlinearConn_flrw_22
    {a : ℝ → ℝ} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    cartanNonlinearConn (flrwBaseMetric a κ) p 2 2 =
      (deriv a (p.1 0) / a (p.1 0)) * p.2 0 + (1 / p.1 1) * p.2 1 := by
  rw [cartanNonlinearConn_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- Appendix A Eq. (686): `N^2_3 = -sin θ cos θ y^3`. -/
theorem cartanNonlinearConn_flrw_23
    {a : ℝ → ℝ} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    cartanNonlinearConn (flrwBaseMetric a κ) p 2 3 =
      -Real.sin (p.1 2) * Real.cos (p.1 2) * p.2 3 := by
  rw [cartanNonlinearConn_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- Appendix A Eq. (687): `N^3_0 = (a'/a) y^3`. -/
theorem cartanNonlinearConn_flrw_30
    {a : ℝ → ℝ} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    cartanNonlinearConn (flrwBaseMetric a κ) p 3 0 = (deriv a (p.1 0) / a (p.1 0)) * p.2 3 := by
  rw [cartanNonlinearConn_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- Appendix A Eq. (688): `N^3_1 = (1/r) y^3`. -/
theorem cartanNonlinearConn_flrw_31
    {a : ℝ → ℝ} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    cartanNonlinearConn (flrwBaseMetric a κ) p 3 1 = (1 / p.1 1) * p.2 3 := by
  rw [cartanNonlinearConn_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- Appendix A Eq. (689): `N^3_2 = (cos θ / sin θ) y^3`. -/
theorem cartanNonlinearConn_flrw_32
    {a : ℝ → ℝ} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    cartanNonlinearConn (flrwBaseMetric a κ) p 3 2 =
      (Real.cos (p.1 2) / Real.sin (p.1 2)) * p.2 3 := by
  rw [cartanNonlinearConn_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- Appendix A Eq. (690): `N^3_3 = (a'/a) y^0 + (1/r) y^1 + (cos θ / sin θ) y^2`. -/
theorem cartanNonlinearConn_flrw_33
    {a : ℝ → ℝ} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    cartanNonlinearConn (flrwBaseMetric a κ) p 3 3 =
      (deriv a (p.1 0) / a (p.1 0)) * p.2 0 + (1 / p.1 1) * p.2 1 +
        (Real.cos (p.1 2) / Real.sin (p.1 2)) * p.2 2 := by
  rw [cartanNonlinearConn_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- Printed formula for `N^1_3` in Appendix A Eq. (682) of `apssamp.tex`, containing the
spurious `y^2` factor: `-r (1 - κ r²) y^2 sin²θ y^3`. -/
@[nolint defsWithUnderscore]
def paperAppendixAN13 (κ : ℝ) (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : ℝ :=
  -p.1 1 * (1 - κ * p.1 1 ^ 2) * p.2 2 * Real.sin (p.1 2) ^ 2 * p.2 3

/-- Definitional formula for `paperAppendixAN13`. -/
theorem paperAppendixAN13_def (κ : ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    paperAppendixAN13 κ p =
      -p.1 1 * (1 - κ * p.1 1 ^ 2) * p.2 2 * Real.sin (p.1 2) ^ 2 * p.2 3 := by rfl

/-- Discrepancy theorem for Appendix A Eq. (682): the Cartan nonlinear connection `N^1_3` differs
from the printed formula `paperAppendixAN13` whenever `r ≠ 0`, `1 - κ r² ≠ 0`, `a ≠ 0`,
`sin θ ≠ 0`, `y^3 ≠ 0`, and `y^2 ≠ 1`. -/
theorem cartanNonlinearConn_flrw_13_ne_paperAppendixAN13
    {a : ℝ → ℝ} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hy3 : p.2 3 ≠ 0) (hy2 : p.2 2 ≠ 1) :
    cartanNonlinearConn (flrwBaseMetric a κ) p 1 3 ≠ paperAppendixAN13 κ p := by
  rw [cartanNonlinearConn_flrw_13 hdiff ha hk hr hsin, paperAppendixAN13_def]
  intro heq
  have hdiff_zero :
      -p.1 1 * (1 - κ * p.1 1 ^ 2) * Real.sin (p.1 2) ^ 2 * p.2 3 * (1 - p.2 2) = 0 := by
    linarith
  rcases mul_eq_zero.mp hdiff_zero with h1 | h2
  · have hsin2 : Real.sin (p.1 2) ^ 2 ≠ 0 := pow_ne_zero 2 hsin
    have hr1 : -p.1 1 ≠ 0 := neg_ne_zero.mpr hr
    have hprod :
        -p.1 1 * (1 - κ * p.1 1 ^ 2) * Real.sin (p.1 2) ^ 2 * p.2 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hr1 hk) hsin2) hy3
    exact hprod h1
  · exact hy2 (sub_eq_zero.mp h2).symm

/-- Concrete counterexample demonstrating the Eq. (682) discrepancy at `a = fun _ ↦ 1`, `κ = 0`,
`x = (0, 1, π/2, 0)`, and `y = (0, 0, 2, 1)`. -/
theorem cartanNonlinearConn_flrw_13_counterexample :
    let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, Real.pi / 2, 0]
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 2, 1]
    cartanNonlinearConn (flrwBaseMetric (fun _ ↦ 1) 0) (x, y) 1 3 ≠
      paperAppendixAN13 0 (x, y) := by
  intro x y
  refine cartanNonlinearConn_flrw_13_ne_paperAppendixAN13
    (a := fun _ ↦ 1) (κ := 0) (p := (x, y)) (differentiableAt_const (1 : ℝ)) ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num [x]
  · norm_num [x]
  · simp [x]
  · norm_num [y]
  · norm_num [y]

private lemma horizPartial_congr
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (h : φ₁ =ᶠ[𝓝 p] φ₂) (mu : Fin 4) :
    horizPartial φ₁ mu p = horizPartial φ₂ mu p := by
  have ht : ContinuousAt (fun z ↦ (z, p.2)) p.1 := continuousAt_id.prodMk continuousAt_const
  have h1 : (fun z ↦ φ₁ (z, p.2)) =ᶠ[𝓝 p.1] fun z ↦ φ₂ (z, p.2) :=
    h.comp_tendsto (by simpa [Prod.mk.eta] using ht.tendsto)
  simp only [horizPartial_apply, h1.fderiv_eq]

private lemma vertPartial_congr
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (h : φ₁ =ᶠ[𝓝 p] φ₂) (a : Fin 4) :
    vertPartial φ₁ a p = vertPartial φ₂ a p := by
  have ht : ContinuousAt (fun w ↦ (p.1, w)) p.2 := continuousAt_const.prodMk continuousAt_id
  have h1 : (fun w ↦ φ₁ (p.1, w)) =ᶠ[𝓝 p.2] fun w ↦ φ₂ (p.1, w) :=
    h.comp_tendsto (by simpa [Prod.mk.eta] using ht.tendsto)
  simp only [vertPartial_apply, h1.fderiv_eq]

private lemma adaptedDeriv_congr
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (h : φ₁ =ᶠ[𝓝 p] φ₂) (mu : Fin 4) :
    adaptedDeriv N φ₁ mu p = adaptedDeriv N φ₂ mu p := by
  simp only [adaptedDeriv_def, horizPartial_congr h mu]
  congr 1
  exact Finset.sum_congr rfl fun c _ ↦ by rw [vertPartial_congr h c]

/-- Explicit non-integrability component `R^0_{01} = -e^{2t} y^1` of the Cartan nonlinear
connection for the exponentially expanding flat FLRW base metric (`a(t) = exp t`, `κ = 0`). -/
theorem nonlinIntegrability_flrw_exp_001
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    nonlinIntegrability (cartanNonlinearConn (flrwBaseMetric Real.exp 0)) p 0 0 1 =
      -(Real.exp (p.1 0) ^ 2 * p.2 1) := by
  let N := cartanNonlinearConn (flrwBaseMetric Real.exp 0)
  let U : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
    {q | q.1 1 ≠ 0 ∧ Real.sin (q.1 2) ≠ 0}
  have hU_open : IsOpen U := by
    have h1 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ q.1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_fst
    have h2 : Continuous
        (fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ Real.sin (q.1 2)) :=
      Real.continuous_sin.comp ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_fst)
    exact (isOpen_ne.preimage h1).inter (isOpen_ne.preimage h2)
  have hU_nhds : U ∈ 𝓝 p := hU_open.mem_nhds ⟨hr, hsin⟩
  have hN00 : (fun q ↦ N q 0 0) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hU_nhds] with q ⟨hqr, hqsin⟩
    exact cartanNonlinearConn_flrw_00 Real.differentiable_exp.differentiableAt
      (Real.exp_ne_zero _) (by norm_num) hqr hqsin
  have hN01 : (fun q ↦ N q 0 1) =ᶠ[𝓝 p] fun q ↦ Real.exp (q.1 0) ^ 2 * q.2 1 := by
    filter_upwards [hU_nhds] with q ⟨hqr, hqsin⟩
    dsimp only [N]
    rw [cartanNonlinearConn_flrw_01 (κ := 0) Real.differentiable_exp.differentiableAt
      (Real.exp_ne_zero _) (by norm_num) hqr hqsin, Real.deriv_exp]
    ring
  have hN10_p : N p 1 0 = p.2 1 := by
    dsimp only [N]
    rw [cartanNonlinearConn_flrw_10 (κ := 0) Real.differentiable_exp.differentiableAt
      (Real.exp_ne_zero _) (by norm_num) hr hsin, Real.deriv_exp,
      div_self (Real.exp_ne_zero _), one_mul]
  let g : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun q ↦ Real.exp (q.1 0) ^ 2 * q.2 1
  have hg_diff_l : DifferentiableAt ℝ (fun z ↦ g (z, p.2)) p.1 := by
    have hp0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) p.1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt
    exact ((Real.differentiable_exp.differentiableAt.comp p.1 hp0).fun_pow 2).mul_const (p.2 1)
  have hg_diff_r : DifferentiableAt ℝ (fun w ↦ g (p.1, w)) p.2 := by
    have hp1 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 1) p.2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).differentiableAt
    exact hp1.const_mul (Real.exp (p.1 0) ^ 2)
  have hHoriz : horizPartial g 0 p = 2 * Real.exp (p.1 0) ^ 2 * p.2 1 := by
    rw [horizPartial_apply]
    refine partialDeriv_eq_deriv_line hg_diff_l 0 ?_
    have hexp := hasDerivAt_comp_shift (Real.hasDerivAt_exp (p.1 0))
    have hmul : HasDerivAt (fun s ↦ Real.exp (p.1 0 + s) ^ 2 * p.2 1)
        (2 * Real.exp (p.1 0) ^ 2 * p.2 1) 0 :=
      (((hexp.fun_mul hexp).mul_const (p.2 1)).congr_deriv
        (by rw [add_zero]; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by ring)
    simpa only [g, coord_add_smul_single, ↓reduceIte] using hmul
  have hVert (c : Fin 4) : vertPartial g c p = if c = 1 then Real.exp (p.1 0) ^ 2 else 0 := by
    rw [vertPartial_apply]
    refine partialDeriv_eq_deriv_line hg_diff_r c ?_
    simp only [g, coord_add_smul_single]
    fin_cases c
    · norm_num [Fin.ext_iff]
      exact hasDerivAt_const (0 : ℝ) _
    · norm_num [Fin.ext_iff]
      have hmul := (hasDerivAt_shift (p.2 1)).const_mul (Real.exp (p.1 0) ^ 2)
      convert hmul using 1
      ring
    · norm_num [Fin.ext_iff]
      exact hasDerivAt_const (0 : ℝ) _
    · norm_num [Fin.ext_iff]
      exact hasDerivAt_const (0 : ℝ) _
  have hterm1 : adaptedDeriv N (fun q ↦ N q 0 0) 1 p = 0 := by
    rw [adaptedDeriv_congr N hN00 1]
    simp [adaptedDeriv_def, horizPartial_apply, vertPartial_apply]
  have hterm2 : adaptedDeriv N (fun q ↦ N q 0 1) 0 p = Real.exp (p.1 0) ^ 2 * p.2 1 := by
    rw [adaptedDeriv_congr N hN01 0]
    change adaptedDeriv N g 0 p = _
    rw [adaptedDeriv_def, hHoriz]
    simp only [hVert, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hN10_p]
    ring
  rw [nonlinIntegrability_def, hterm1, hterm2]
  ring

/-- Non-integrability of the Cartan nonlinear connection (`apssamp.tex` line 692): for the
exponentially expanding flat FLRW metric `a(t) = exp t`, `κ = 0`, `cartanNonlinearConn` is not
integrable. -/
theorem not_isIntegrableNonlinearConn_flrw_exp :
    ¬ IsIntegrableNonlinearConn (cartanNonlinearConn (flrwBaseMetric Real.exp 0)) := by
  intro hint
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, Real.pi / 2, 0]
  let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, 0, 0]
  have hval := (isIntegrableNonlinearConn_iff _).mp hint (x, y) 0 0 1
  have hr : (x, y).1 1 ≠ 0 := by simp [x]
  have hsin : Real.sin ((x, y).1 2) ≠ 0 := by simp [x]
  rw [nonlinIntegrability_flrw_exp_001 hr hsin] at hval
  simp [x, y] at hval

end FLRWAppendixA

end Papers.arxiv_2308_13308
