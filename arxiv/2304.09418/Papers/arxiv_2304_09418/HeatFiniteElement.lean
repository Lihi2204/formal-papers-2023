module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Amit Acharya, "Hidden
   convexity in the heat, linear transport, and Euler's rigid body equations: A computational
   approach", arXiv:2304.09418 (v1), https://arxiv.org/abs/2304.09418. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2304_09418.HeatDuality
public import Papers.arxiv_2304_09418.HeatWeakForm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Space-Time Galerkin Finite Element System for the Dual Heat Equation

This module formalizes the discrete space-time Galerkin finite element expansion, block stiffness
matrices, load vectors, symmetry, negative semidefiniteness, and exact weak-to-matrix equivalence
for the dual heat equation (Subsection 5.1) in Lean under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.09418».feSpaceTimeField`,
  `Papers.«arxiv-2304.09418».contDiff_feSpaceTimeField`,
  `Papers.«arxiv-2304.09418».partialX_feSpaceTimeField`,
  `Papers.«arxiv-2304.09418».partialT_feSpaceTimeField`: space-time finite element field expansion
  and regularity/linearity lemmas.
- `Papers.«arxiv-2304.09418».heatStiffK11`, `Papers.«arxiv-2304.09418».heatStiffK12`,
  `Papers.«arxiv-2304.09418».heatStiffK21`, `Papers.«arxiv-2304.09418».heatStiffK22`: discrete
  block stiffness matrices with symmetry and block-transpose symmetry lemmas.
- `Papers.«arxiv-2304.09418».heatLoadR1`, `Papers.«arxiv-2304.09418».heatLoadR2`,
  `Papers.«arxiv-2304.09418».heatDirichletLoadR1`,
  `Papers.«arxiv-2304.09418».heatDirichletLoadR2`: discrete load vectors for mixed Neumann-right
  and Dirichlet-right boundary conditions.
- `Papers.«arxiv-2304.09418».heatStiff_quadratic_nonpos`: negative semidefiniteness of the
  discrete block stiffness quadratic form.
- `Papers.«arxiv-2304.09418».dualHeatWeakResidual_fe_eq`,
  `Papers.«arxiv-2304.09418».dualHeatDirichletWeakResidual_fe_eq`,
  `Papers.«arxiv-2304.09418».dualHeatWeakResidual_fe_iff_nodal`,
  `Papers.«arxiv-2304.09418».dualHeatDirichletWeakResidual_fe_iff_nodal`: exact equivalence
  between continuous weak residuals on finite element subspaces and nodal matrix equations.

## Source correspondence

- Subsection 5.1 (`\label{eq:heat_discrete}`): discrete space-time Galerkin finite element
  stiffness blocks, load vectors, negative semidefiniteness, and nodal equations.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_09418

/-! ### Discrete Galerkin Finite Element System (Subsection 5.1) -/

/-- Discrete space-time Galerkin finite element expansion $u_h(x, t) = \sum_{A} d^A N^A(x, t)$
for nodal coefficients `d : Fin n → ℝ` and shape functions `N : Fin n → ℝ → ℝ → ℝ`. -/
def feSpaceTimeField {n : ℕ} (N : Fin n → ℝ → ℝ → ℝ) (d : Fin n → ℝ) (x t : ℝ) : ℝ :=
  ∑ A : Fin n, d A * N A x t

/-- Definitional unfolding of `feSpaceTimeField`. -/
theorem feSpaceTimeField_def {n : ℕ} (N : Fin n → ℝ → ℝ → ℝ) (d : Fin n → ℝ) :
    feSpaceTimeField N d = fun x t ↦ ∑ A : Fin n, d A * N A x t := by rfl

/-- Pointwise evaluation of `feSpaceTimeField`. -/
@[simp, grind =]
theorem feSpaceTimeField_apply {n : ℕ} (N : Fin n → ℝ → ℝ → ℝ) (d : Fin n → ℝ) (x t : ℝ) :
    feSpaceTimeField N d x t = ∑ A : Fin n, d A * N A x t := by rfl

/-- Regularity (`C^1`) of a discrete FE expansion built from $C^1$ shape functions `N`. -/
theorem contDiff_feSpaceTimeField {n : ℕ} {N : Fin n → ℝ → ℝ → ℝ}
    (hN : ∀ A, ContDiff ℝ 1 (Function.uncurry (N A))) (d : Fin n → ℝ) :
    ContDiff ℝ 1 (Function.uncurry (feSpaceTimeField N d)) := by
  change ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ ∑ A : Fin n, d A * Function.uncurry (N A) q)
  exact ContDiff.sum fun A _ ↦ contDiff_const.mul (hN A)

/-- Linearity of `partialX` on discrete finite element expansions built from $C^1$ shape
functions `N`. -/
theorem partialX_feSpaceTimeField {n : ℕ} {N : Fin n → ℝ → ℝ → ℝ}
    (hN : ∀ A, ContDiff ℝ 1 (Function.uncurry (N A))) (d : Fin n → ℝ) (x t : ℝ) :
    partialX (feSpaceTimeField N d) x t = ∑ A : Fin n, d A * partialX (N A) x t := by
  rw [partialX_apply]
  change deriv (fun x' ↦ ∑ A : Fin n, (fun y ↦ d A * N A y t) x') x = _
  rw [deriv_fun_sum fun A _ ↦
    (differentiableAt_partialX_arg (hN A) x t).const_mul (d A)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← partialX_apply (fun x' t' ↦ d A * N A x' t') x t, partialX_const_mul]

/-- Linearity of `partialT` on discrete finite element expansions built from $C^1$ shape
functions `N`. -/
theorem partialT_feSpaceTimeField {n : ℕ} {N : Fin n → ℝ → ℝ → ℝ}
    (hN : ∀ A, ContDiff ℝ 1 (Function.uncurry (N A))) (d : Fin n → ℝ) (x t : ℝ) :
    partialT (feSpaceTimeField N d) x t = ∑ A : Fin n, d A * partialT (N A) x t := by
  rw [partialT_apply]
  change deriv (fun t' ↦ ∑ A : Fin n, (fun s ↦ d A * N A x s) t') t = _
  rw [deriv_fun_sum fun A _ ↦
    (differentiableAt_partialT_arg (hN A) x t).const_mul (d A)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← partialT_apply (fun x' t' ↦ d A * N A x' t') x t, partialT_const_mul]

/-- Finite element stiffness block
$K_{11}^{AB} = \int_0^T dt \int_0^L dx\, (-\partial_x N^A \partial_x N^B - N^A N^B)$. -/
def heatStiffK11 {n : ℕ} (L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
    (-partialX (N A) x t * partialX (N B) x t - N A x t * N B x t)

/-- Definitional unfolding of `heatStiffK11`. -/
theorem heatStiffK11_def {n : ℕ} (L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) :
    heatStiffK11 L T N A B =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (-partialX (N A) x t * partialX (N B) x t - N A x t * N B x t) := by rfl

/-- Evaluation formula for `heatStiffK11`. -/
@[simp, grind =]
theorem heatStiffK11_apply {n : ℕ} (L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) :
    heatStiffK11 L T N A B =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (-partialX (N A) x t * partialX (N B) x t - N A x t * N B x t) := by rfl

/-- Finite element stiffness block
$K_{12}^{AB} = \int_0^T dt \int_0^L dx\, (-\partial_x N^A \partial_t N^B + k N^A \partial_x N^B)$.
-/
def heatStiffK12 {n : ℕ} (k L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
    (-partialX (N A) x t * partialT (N B) x t + k * N A x t * partialX (N B) x t)

/-- Definitional unfolding of `heatStiffK12`. -/
theorem heatStiffK12_def {n : ℕ} (k L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) :
    heatStiffK12 k L T N A B =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (-partialX (N A) x t * partialT (N B) x t + k * N A x t * partialX (N B) x t) := by rfl

/-- Evaluation formula for `heatStiffK12`. -/
@[simp, grind =]
theorem heatStiffK12_apply {n : ℕ} (k L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) :
    heatStiffK12 k L T N A B =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (-partialX (N A) x t * partialT (N B) x t + k * N A x t * partialX (N B) x t) := by rfl

/-- Finite element stiffness block
$K_{21}^{AB} = \int_0^T dt \int_0^L dx\, (-\partial_t N^A \partial_x N^B + k \partial_x N^A N^B)$.
-/
def heatStiffK21 {n : ℕ} (k L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
    (-partialT (N A) x t * partialX (N B) x t + k * partialX (N A) x t * N B x t)

/-- Definitional unfolding of `heatStiffK21`. -/
theorem heatStiffK21_def {n : ℕ} (k L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) :
    heatStiffK21 k L T N A B =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (-partialT (N A) x t * partialX (N B) x t + k * partialX (N A) x t * N B x t) := by rfl

/-- Evaluation formula for `heatStiffK21`. -/
@[simp, grind =]
theorem heatStiffK21_apply {n : ℕ} (k L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) :
    heatStiffK21 k L T N A B =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (-partialT (N A) x t * partialX (N B) x t + k * partialX (N A) x t * N B x t) := by rfl

/-- Finite element stiffness block
$K_{22}^{AB} = \int_0^T dt \int_0^L dx\,
(-\partial_t N^A \partial_t N^B - k^2 \partial_x N^A \partial_x N^B)$. -/
def heatStiffK22 {n : ℕ} (k L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
    (-partialT (N A) x t * partialT (N B) x t - k ^ 2 * partialX (N A) x t * partialX (N B) x t)

/-- Definitional unfolding of `heatStiffK22`. -/
theorem heatStiffK22_def {n : ℕ} (k L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) :
    heatStiffK22 k L T N A B =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (-partialT (N A) x t * partialT (N B) x t -
          k ^ 2 * partialX (N A) x t * partialX (N B) x t) := by rfl

/-- Evaluation formula for `heatStiffK22`. -/
@[simp, grind =]
theorem heatStiffK22_apply {n : ℕ} (k L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) :
    heatStiffK22 k L T N A B =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (-partialT (N A) x t * partialT (N B) x t -
          k ^ 2 * partialX (N A) x t * partialX (N B) x t) := by rfl

/-- Finite element load vector component $R_1^A = \int_0^T N^A(0, t) \theta_l(t)\,dt$ for the
mixed Neumann-right boundary formulation. -/
def heatLoadR1 {n : ℕ} (T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (θ_l : ℝ → ℝ) (A : Fin n) : ℝ :=
  ∫ t in (0 : ℝ)..T, N A 0 t * θ_l t

/-- Definitional unfolding of `heatLoadR1`. -/
theorem heatLoadR1_def {n : ℕ} (T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (θ_l : ℝ → ℝ) (A : Fin n) :
    heatLoadR1 T N θ_l A = ∫ t in (0 : ℝ)..T, N A 0 t * θ_l t := by rfl

/-- Evaluation formula for `heatLoadR1`. -/
@[simp, grind =]
theorem heatLoadR1_apply {n : ℕ} (T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (θ_l : ℝ → ℝ) (A : Fin n) :
    heatLoadR1 T N θ_l A = ∫ t in (0 : ℝ)..T, N A 0 t * θ_l t := by rfl

/-- Finite element load vector component
$R_2^A = \int_0^T N^A(L, t) k \pi_r(t)\,dt + \int_0^L N^A(x, 0) \theta_0(x)\,dx$ for the mixed
Neumann-right boundary formulation. -/
def heatLoadR2 {n : ℕ} (k L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (θ₀ π_r : ℝ → ℝ) (A : Fin n) : ℝ :=
  (∫ t in (0 : ℝ)..T, N A L t * (k * π_r t)) + ∫ x in (0 : ℝ)..L, N A x 0 * θ₀ x

/-- Definitional unfolding of `heatLoadR2`. -/
theorem heatLoadR2_def {n : ℕ} (k L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (θ₀ π_r : ℝ → ℝ)
    (A : Fin n) :
    heatLoadR2 k L T N θ₀ π_r A =
      (∫ t in (0 : ℝ)..T, N A L t * (k * π_r t)) + ∫ x in (0 : ℝ)..L, N A x 0 * θ₀ x := by rfl

/-- Evaluation formula for `heatLoadR2`. -/
@[simp, grind =]
theorem heatLoadR2_apply {n : ℕ} (k L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (θ₀ π_r : ℝ → ℝ)
    (A : Fin n) :
    heatLoadR2 k L T N θ₀ π_r A =
      (∫ t in (0 : ℝ)..T, N A L t * (k * π_r t)) + ∫ x in (0 : ℝ)..L, N A x 0 * θ₀ x := by rfl

/-- Finite element load vector component
$R_1^A = \int_0^T (N^A(0, t) \theta_l(t) - N^A(L, t) \theta_r(t))\,dt$ for the Dirichlet-right
boundary formulation. -/
def heatDirichletLoadR1 {n : ℕ} (L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (θ_l θ_r : ℝ → ℝ)
    (A : Fin n) : ℝ :=
  ∫ t in (0 : ℝ)..T, (N A 0 t * θ_l t - N A L t * θ_r t)

/-- Definitional unfolding of `heatDirichletLoadR1`. -/
theorem heatDirichletLoadR1_def {n : ℕ} (L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (θ_l θ_r : ℝ → ℝ)
    (A : Fin n) :
    heatDirichletLoadR1 L T N θ_l θ_r A =
      ∫ t in (0 : ℝ)..T, (N A 0 t * θ_l t - N A L t * θ_r t) := by rfl

/-- Evaluation formula for `heatDirichletLoadR1`. -/
@[simp, grind =]
theorem heatDirichletLoadR1_apply {n : ℕ} (L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (θ_l θ_r : ℝ → ℝ)
    (A : Fin n) :
    heatDirichletLoadR1 L T N θ_l θ_r A =
      ∫ t in (0 : ℝ)..T, (N A 0 t * θ_l t - N A L t * θ_r t) := by rfl

/-- Finite element load vector component $R_2^A = \int_0^L N^A(x, 0) \theta_0(x)\,dx$ for the
Dirichlet-right boundary formulation. -/
def heatDirichletLoadR2 {n : ℕ} (L : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (θ₀ : ℝ → ℝ) (A : Fin n) : ℝ :=
  ∫ x in (0 : ℝ)..L, N A x 0 * θ₀ x

/-- Definitional unfolding of `heatDirichletLoadR2`. -/
theorem heatDirichletLoadR2_def {n : ℕ} (L : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (θ₀ : ℝ → ℝ)
    (A : Fin n) :
    heatDirichletLoadR2 L N θ₀ A = ∫ x in (0 : ℝ)..L, N A x 0 * θ₀ x := by rfl

/-- Evaluation formula for `heatDirichletLoadR2`. -/
@[simp, grind =]
theorem heatDirichletLoadR2_apply {n : ℕ} (L : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (θ₀ : ℝ → ℝ)
    (A : Fin n) :
    heatDirichletLoadR2 L N θ₀ A = ∫ x in (0 : ℝ)..L, N A x 0 * θ₀ x := by rfl

/-- Symmetry of the upper-left finite element stiffness block: $K_{11}^{AB} = K_{11}^{BA}$. -/
theorem heatStiffK11_symm {n : ℕ} (L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) :
    heatStiffK11 L T N A B = heatStiffK11 L T N B A := by
  simp only [heatStiffK11_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

/-- Symmetry of the lower-right finite element stiffness block: $K_{22}^{AB} = K_{22}^{BA}$. -/
theorem heatStiffK22_symm {n : ℕ} (k L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) :
    heatStiffK22 k L T N A B = heatStiffK22 k L T N B A := by
  simp only [heatStiffK22_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

/-- Block transpose symmetry between the off-diagonal finite element stiffness blocks:
$K_{12}^{BA} = K_{21}^{AB}$. -/
theorem heatStiffK12_transpose_eq_heatStiffK21 {n : ℕ} (k L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ)
    (A B : Fin n) :
    heatStiffK12 k L T N B A = heatStiffK21 k L T N A B := by
  simp only [heatStiffK12_apply, heatStiffK21_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

private theorem fe_bilinear_bulk_identity {n : ℕ} (k L T : ℝ) {N : Fin n → ℝ → ℝ → ℝ}
    (hN : ∀ A, ContDiff ℝ 1 (Function.uncurry (N A))) (d₁ d₂ δd₁ δd₂ : Fin n → ℝ) :
    -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialX (feSpaceTimeField N δd₁) x t *
          (partialX (feSpaceTimeField N d₁) x t + partialT (feSpaceTimeField N d₂) x t)) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        feSpaceTimeField N δd₁ x t *
          (feSpaceTimeField N d₁ x t - k * partialX (feSpaceTimeField N d₂) x t)) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialT (feSpaceTimeField N δd₂) x t *
          (partialX (feSpaceTimeField N d₁) x t + partialT (feSpaceTimeField N d₂) x t)) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialX (feSpaceTimeField N δd₂) x t *
          (k * (feSpaceTimeField N d₁ x t - k * partialX (feSpaceTimeField N d₂) x t))) =
    ∑ A : Fin n, δd₁ A * ∑ B : Fin n, (heatStiffK11 L T N A B * d₁ B +
        heatStiffK12 k L T N A B * d₂ B) +
      ∑ A : Fin n, δd₂ A * ∑ B : Fin n, (heatStiffK21 k L T N A B * d₁ B +
        heatStiffK22 k L T N A B * d₂ B) := by
  have hcontK11 : ∀ A B, Continuous (Function.uncurry fun x t ↦
      -partialX (N A) x t * partialX (N B) x t - N A x t * N B x t) := fun A B ↦
    ((continuous_uncurry_partialX (hN A)).neg.mul (continuous_uncurry_partialX (hN B))).sub
      ((hN A).continuous.mul (hN B).continuous)
  have hcontK12 : ∀ A B, Continuous (Function.uncurry fun x t ↦
      -partialX (N A) x t * partialT (N B) x t + k * N A x t * partialX (N B) x t) := fun A B ↦
    ((continuous_uncurry_partialX (hN A)).neg.mul (continuous_uncurry_partialT (hN B))).add
      ((continuous_const.mul (hN A).continuous).mul (continuous_uncurry_partialX (hN B)))
  have hcontK21 : ∀ A B, Continuous (Function.uncurry fun x t ↦
      -partialT (N A) x t * partialX (N B) x t + k * partialX (N A) x t * N B x t) := fun A B ↦
    ((continuous_uncurry_partialT (hN A)).neg.mul (continuous_uncurry_partialX (hN B))).add
      ((continuous_const.mul (continuous_uncurry_partialX (hN A))).mul (hN B).continuous)
  have hcontK22 : ∀ A B, Continuous (Function.uncurry fun x t ↦
      -partialT (N A) x t * partialT (N B) x t -
        k ^ 2 * partialX (N A) x t * partialX (N B) x t) := fun A B ↦
    ((continuous_uncurry_partialT (hN A)).neg.mul (continuous_uncurry_partialT (hN B))).sub
      ((continuous_const.mul (continuous_uncurry_partialX (hN A))).mul
        (continuous_uncurry_partialX (hN B)))
  have hRHS_expand :
      (∑ A : Fin n, δd₁ A * ∑ B : Fin n, (heatStiffK11 L T N A B * d₁ B +
          heatStiffK12 k L T N A B * d₂ B) +
        ∑ A : Fin n, δd₂ A * ∑ B : Fin n, (heatStiffK21 k L T N A B * d₁ B +
          heatStiffK22 k L T N A B * d₂ B)) =
      ∑ A : Fin n, ∑ B : Fin n,
        ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          (δd₁ A * d₁ B * (-partialX (N A) x t * partialX (N B) x t - N A x t * N B x t) +
            δd₁ A * d₂ B *
              (-partialX (N A) x t * partialT (N B) x t + k * N A x t * partialX (N B) x t) +
            δd₂ A * d₁ B *
              (-partialT (N A) x t * partialX (N B) x t + k * partialX (N A) x t * N B x t) +
            δd₂ A * d₂ B *
              (-partialT (N A) x t * partialT (N B) x t -
                k ^ 2 * partialX (N A) x t * partialX (N B) x t)) := by
    simp only [Finset.mul_sum]
    have hsum1 :
        (∑ x : Fin n, ∑ i : Fin n, δd₁ x * (heatStiffK11 L T N x i * d₁ i +
            heatStiffK12 k L T N x i * d₂ i)) +
          (∑ x : Fin n, ∑ i : Fin n, δd₂ x * (heatStiffK21 k L T N x i * d₁ i +
            heatStiffK22 k L T N x i * d₂ i)) =
        ∑ A : Fin n, ∑ B : Fin n,
          (δd₁ A * d₁ B * heatStiffK11 L T N A B + δd₁ A * d₂ B * heatStiffK12 k L T N A B +
            δd₂ A * d₁ B * heatStiffK21 k L T N A B + δd₂ A * d₂ B * heatStiffK22 k L T N A B) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B _ ↦ by ring
    rw [hsum1]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
    simp only [heatStiffK11_apply, heatStiffK12_apply, heatStiffK21_apply, heatStiffK22_apply]
    have hi11 : IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..L,
        δd₁ A * d₁ B * (-partialX (N A) x t * partialX (N B) x t - N A x t * N B x t))
        MeasureTheory.volume 0 T :=
      intervalIntegrable_intX L 0 T (continuous_const.mul (hcontK11 A B))
    have hi12 : IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..L,
        δd₁ A * d₂ B * (-partialX (N A) x t * partialT (N B) x t +
          k * N A x t * partialX (N B) x t)) MeasureTheory.volume 0 T :=
      intervalIntegrable_intX L 0 T (continuous_const.mul (hcontK12 A B))
    have hi21 : IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..L,
        δd₂ A * d₁ B * (-partialT (N A) x t * partialX (N B) x t +
          k * partialX (N A) x t * N B x t)) MeasureTheory.volume 0 T :=
      intervalIntegrable_intX L 0 T (continuous_const.mul (hcontK21 A B))
    have hi22 : IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..L,
        δd₂ A * d₂ B * (-partialT (N A) x t * partialT (N B) x t -
          k ^ 2 * partialX (N A) x t * partialX (N B) x t)) MeasureTheory.volume 0 T :=
      intervalIntegrable_intX L 0 T (continuous_const.mul (hcontK22 A B))
    have hmul : ∀ (c : ℝ) (F : ℝ → ℝ → ℝ),
        c * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, F x t) =
          ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, c * F x t := fun c F ↦ by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      exact (intervalIntegral.integral_const_mul c (fun x ↦ F x t)).symm
    rw [hmul, hmul, hmul, hmul, ← intervalIntegral.integral_add hi11 hi12,
      ← intervalIntegral.integral_add (hi11.add hi12) hi21,
      ← intervalIntegral.integral_add ((hi11.add hi12).add hi21) hi22]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hs11 : IntervalIntegrable (fun x ↦
        δd₁ A * d₁ B * (-partialX (N A) x t * partialX (N B) x t - N A x t * N B x t))
        MeasureTheory.volume 0 L :=
      (intervalIntegrable_sliceX 0 L t (hcontK11 A B)).const_mul (δd₁ A * d₁ B)
    have hs12 : IntervalIntegrable (fun x ↦
        δd₁ A * d₂ B * (-partialX (N A) x t * partialT (N B) x t +
          k * N A x t * partialX (N B) x t)) MeasureTheory.volume 0 L :=
      (intervalIntegrable_sliceX 0 L t (hcontK12 A B)).const_mul (δd₁ A * d₂ B)
    have hs21 : IntervalIntegrable (fun x ↦
        δd₂ A * d₁ B * (-partialT (N A) x t * partialX (N B) x t +
          k * partialX (N A) x t * N B x t)) MeasureTheory.volume 0 L :=
      (intervalIntegrable_sliceX 0 L t (hcontK21 A B)).const_mul (δd₂ A * d₁ B)
    have hs22 : IntervalIntegrable (fun x ↦
        δd₂ A * d₂ B * (-partialT (N A) x t * partialT (N B) x t -
          k ^ 2 * partialX (N A) x t * partialX (N B) x t)) MeasureTheory.volume 0 L :=
      (intervalIntegrable_sliceX 0 L t (hcontK22 A B)).const_mul (δd₂ A * d₂ B)
    rw [← intervalIntegral.integral_add hs11 hs12,
      ← intervalIntegral.integral_add (hs11.add hs12) hs21,
      ← intervalIntegral.integral_add ((hs11.add hs12).add hs21) hs22]
  let G : Fin n → Fin n → ℝ → ℝ → ℝ := fun A B x t ↦
    δd₁ A * d₁ B * (-partialX (N A) x t * partialX (N B) x t - N A x t * N B x t) +
      δd₁ A * d₂ B *
        (-partialX (N A) x t * partialT (N B) x t + k * N A x t * partialX (N B) x t) +
      δd₂ A * d₁ B *
        (-partialT (N A) x t * partialX (N B) x t + k * partialX (N A) x t * N B x t) +
      δd₂ A * d₂ B *
        (-partialT (N A) x t * partialT (N B) x t -
          k ^ 2 * partialX (N A) x t * partialX (N B) x t)
  have hGcont : ∀ A B, Continuous (Function.uncurry (G A B)) := fun A B ↦
    (((continuous_const.mul (hcontK11 A B)).add (continuous_const.mul (hcontK12 A B))).add
      (continuous_const.mul (hcontK21 A B))).add (continuous_const.mul (hcontK22 A B))
  have hswap1 : ∀ A, Continuous (Function.uncurry fun x t ↦ ∑ B : Fin n, G A B x t) := fun A ↦ by
    have heq : (Function.uncurry fun x t ↦ ∑ B : Fin n, G A B x t) =
        fun q : ℝ × ℝ ↦ ∑ B : Fin n, Function.uncurry (G A B) q := rfl
    rw [heq]
    exact continuous_finsetSum Finset.univ fun B _ ↦ hGcont A B
  have hsum_int : (∑ A : Fin n, ∑ B : Fin n,
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, G A B x t) =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, ∑ A : Fin n, ∑ B : Fin n, G A B x t := by
    have hinner : ∀ A, (∑ B : Fin n, ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, G A B x t) =
        ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, ∑ B : Fin n, G A B x t := fun A ↦ by
      rw [← intervalIntegral.integral_finsetSum
        fun B _ ↦ intervalIntegrable_intX L 0 T (hGcont A B)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      exact (intervalIntegral.integral_finsetSum fun B _ ↦
        intervalIntegrable_sliceX 0 L t (hGcont A B)).symm
    simp_rw [hinner]
    rw [← intervalIntegral.integral_finsetSum fun A _ ↦ intervalIntegrable_intX L 0 T (hswap1 A)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    exact (intervalIntegral.integral_finsetSum fun A _ ↦
      intervalIntegrable_sliceX 0 L t (hswap1 A)).symm
  have hp1 := contDiff_feSpaceTimeField hN d₁
  have hp2 := contDiff_feSpaceTimeField hN d₂
  have hδ1 := contDiff_feSpaceTimeField hN δd₁
  have hδ2 := contDiff_feSpaceTimeField hN δd₂
  have hcA : Continuous (Function.uncurry fun x t ↦
      partialX (feSpaceTimeField N δd₁) x t *
        (partialX (feSpaceTimeField N d₁) x t + partialT (feSpaceTimeField N d₂) x t)) :=
    (continuous_uncurry_partialX hδ1).mul
      ((continuous_uncurry_partialX hp1).add (continuous_uncurry_partialT hp2))
  have hcB : Continuous (Function.uncurry fun x t ↦
      feSpaceTimeField N δd₁ x t *
        (feSpaceTimeField N d₁ x t - k * partialX (feSpaceTimeField N d₂) x t)) :=
    hδ1.continuous.mul (hp1.continuous.sub (continuous_const.mul (continuous_uncurry_partialX hp2)))
  have hcC : Continuous (Function.uncurry fun x t ↦
      partialT (feSpaceTimeField N δd₂) x t *
        (partialX (feSpaceTimeField N d₁) x t + partialT (feSpaceTimeField N d₂) x t)) :=
    (continuous_uncurry_partialT hδ2).mul
      ((continuous_uncurry_partialX hp1).add (continuous_uncurry_partialT hp2))
  have hcD : Continuous (Function.uncurry fun x t ↦
      partialX (feSpaceTimeField N δd₂) x t *
        (k * (feSpaceTimeField N d₁ x t - k * partialX (feSpaceTimeField N d₂) x t))) :=
    (continuous_uncurry_partialX hδ2).mul
      (continuous_const.mul
        (hp1.continuous.sub (continuous_const.mul (continuous_uncurry_partialX hp2))))
  have hLHS_comb :
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialX (feSpaceTimeField N δd₁) x t *
            (partialX (feSpaceTimeField N d₁) x t + partialT (feSpaceTimeField N d₂) x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          feSpaceTimeField N δd₁ x t *
            (feSpaceTimeField N d₁ x t - k * partialX (feSpaceTimeField N d₂) x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialT (feSpaceTimeField N δd₂) x t *
            (partialX (feSpaceTimeField N d₁) x t + partialT (feSpaceTimeField N d₂) x t)) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialX (feSpaceTimeField N δd₂) x t *
            (k * (feSpaceTimeField N d₁ x t - k * partialX (feSpaceTimeField N d₂) x t))) =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (-(partialX (feSpaceTimeField N δd₁) x t *
            (partialX (feSpaceTimeField N d₁) x t + partialT (feSpaceTimeField N d₂) x t)) -
          feSpaceTimeField N δd₁ x t *
            (feSpaceTimeField N d₁ x t - k * partialX (feSpaceTimeField N d₂) x t) -
          partialT (feSpaceTimeField N δd₂) x t *
            (partialX (feSpaceTimeField N d₁) x t + partialT (feSpaceTimeField N d₂) x t) +
          partialX (feSpaceTimeField N δd₂) x t *
            (k * (feSpaceTimeField N d₁ x t - k * partialX (feSpaceTimeField N d₂) x t))) := by
    have hiA := intervalIntegrable_intX L 0 T hcA
    have hiB := intervalIntegrable_intX L 0 T hcB
    have hiC := intervalIntegrable_intX L 0 T hcC
    have hiD := intervalIntegrable_intX L 0 T hcD
    let fA : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L,
      partialX (feSpaceTimeField N δd₁) x t *
        (partialX (feSpaceTimeField N d₁) x t + partialT (feSpaceTimeField N d₂) x t)
    let fB : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L,
      feSpaceTimeField N δd₁ x t *
        (feSpaceTimeField N d₁ x t - k * partialX (feSpaceTimeField N d₂) x t)
    let fC : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L,
      partialT (feSpaceTimeField N δd₂) x t *
        (partialX (feSpaceTimeField N d₁) x t + partialT (feSpaceTimeField N d₂) x t)
    let fD : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L,
      partialX (feSpaceTimeField N δd₂) x t *
        (k * (feSpaceTimeField N d₁ x t - k * partialX (feSpaceTimeField N d₂) x t))
    have hT_eq : -(∫ t in (0 : ℝ)..T, fA t) - (∫ t in (0 : ℝ)..T, fB t) -
        (∫ t in (0 : ℝ)..T, fC t) + (∫ t in (0 : ℝ)..T, fD t) =
        ∫ t in (0 : ℝ)..T, (-fA t - fB t - fC t + fD t) := by
      have hiAB : IntervalIntegrable (fun t ↦ -fA t - fB t) MeasureTheory.volume 0 T :=
        hiA.neg.sub hiB
      rw [← intervalIntegral.integral_neg (f := fA),
        ← intervalIntegral.integral_sub (f := fun t ↦ -fA t) (g := fB) hiA.neg hiB,
        ← intervalIntegral.integral_sub hiAB hiC,
        ← intervalIntegral.integral_add (hiAB.sub hiC) hiD]
    rw [show -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialX (feSpaceTimeField N δd₁) x t *
          (partialX (feSpaceTimeField N d₁) x t + partialT (feSpaceTimeField N d₂) x t)) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        feSpaceTimeField N δd₁ x t *
          (feSpaceTimeField N d₁ x t - k * partialX (feSpaceTimeField N d₂) x t)) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialT (feSpaceTimeField N δd₂) x t *
          (partialX (feSpaceTimeField N d₁) x t + partialT (feSpaceTimeField N d₂) x t)) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialX (feSpaceTimeField N δd₂) x t *
          (k * (feSpaceTimeField N d₁ x t - k * partialX (feSpaceTimeField N d₂) x t))) =
      -(∫ t in (0 : ℝ)..T, fA t) - (∫ t in (0 : ℝ)..T, fB t) -
        (∫ t in (0 : ℝ)..T, fC t) + (∫ t in (0 : ℝ)..T, fD t) from rfl, hT_eq]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hsA := intervalIntegrable_sliceX 0 L t hcA
    have hsB := intervalIntegrable_sliceX 0 L t hcB
    have hsC := intervalIntegrable_sliceX 0 L t hcC
    have hsD := intervalIntegrable_sliceX 0 L t hcD
    let gA : ℝ → ℝ := fun x ↦ partialX (feSpaceTimeField N δd₁) x t *
      (partialX (feSpaceTimeField N d₁) x t + partialT (feSpaceTimeField N d₂) x t)
    let gB : ℝ → ℝ := fun x ↦ feSpaceTimeField N δd₁ x t *
      (feSpaceTimeField N d₁ x t - k * partialX (feSpaceTimeField N d₂) x t)
    let gC : ℝ → ℝ := fun x ↦ partialT (feSpaceTimeField N δd₂) x t *
      (partialX (feSpaceTimeField N d₁) x t + partialT (feSpaceTimeField N d₂) x t)
    let gD : ℝ → ℝ := fun x ↦ partialX (feSpaceTimeField N δd₂) x t *
      (k * (feSpaceTimeField N d₁ x t - k * partialX (feSpaceTimeField N d₂) x t))
    have hsAB : IntervalIntegrable (fun x ↦ -gA x - gB x) MeasureTheory.volume 0 L :=
      hsA.neg.sub hsB
    change -fA t - fB t - fC t + fD t = ∫ x in (0 : ℝ)..L, (-gA x - gB x - gC x + gD x)
    dsimp [fA, fB, fC, fD]
    rw [← intervalIntegral.integral_neg (f := gA),
      ← intervalIntegral.integral_sub (f := fun x ↦ -gA x) (g := gB) hsA.neg hsB,
      ← intervalIntegral.integral_sub hsAB hsC,
      ← intervalIntegral.integral_add (hsAB.sub hsC) hsD]
  rw [hRHS_expand]
  change _ = ∑ A : Fin n, ∑ B : Fin n, ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, G A B x t
  rw [hsum_int, hLHS_comb]
  refine intervalIntegral.integral_congr fun t _ ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [partialX_feSpaceTimeField hN δd₁ x t, partialX_feSpaceTimeField hN d₁ x t,
    partialT_feSpaceTimeField hN d₂ x t, partialX_feSpaceTimeField hN d₂ x t,
    partialT_feSpaceTimeField hN δd₂ x t, partialX_feSpaceTimeField hN δd₂ x t,
    feSpaceTimeField_apply, feSpaceTimeField_apply]
  have hterm : ∀ A B,
      -(δd₁ A * partialX (N A) x t * (d₁ B * partialX (N B) x t)) -
        δd₁ A * partialX (N A) x t * (d₂ B * partialT (N B) x t) -
        δd₁ A * N A x t * (d₁ B * N B x t) +
        δd₁ A * N A x t * (k * (d₂ B * partialX (N B) x t)) -
        δd₂ A * partialT (N A) x t * (d₁ B * partialX (N B) x t) -
        δd₂ A * partialT (N A) x t * (d₂ B * partialT (N B) x t) +
        δd₂ A * partialX (N A) x t * (k * (d₁ B * N B x t)) -
        δd₂ A * partialX (N A) x t * (k * (k * (d₂ B * partialX (N B) x t))) =
      δd₁ A * d₁ B * (-partialX (N A) x t * partialX (N B) x t - N A x t * N B x t) +
        δd₁ A * d₂ B *
          (-partialX (N A) x t * partialT (N B) x t + k * N A x t * partialX (N B) x t) +
        δd₂ A * d₁ B *
          (-partialT (N A) x t * partialX (N B) x t + k * partialX (N A) x t * N B x t) +
        δd₂ A * d₂ B *
          (-partialT (N A) x t * partialT (N B) x t -
            k ^ 2 * partialX (N A) x t * partialX (N B) x t) := fun A B ↦ by ring
  have h1 :
      -((∑ A : Fin n, δd₁ A * partialX (N A) x t) *
          ((∑ B : Fin n, d₁ B * partialX (N B) x t) + ∑ B : Fin n, d₂ B * partialT (N B) x t)) -
        (∑ A : Fin n, δd₁ A * N A x t) *
          ((∑ B : Fin n, d₁ B * N B x t) - k * ∑ B : Fin n, d₂ B * partialX (N B) x t) -
        (∑ A : Fin n, δd₂ A * partialT (N A) x t) *
          ((∑ B : Fin n, d₁ B * partialX (N B) x t) + ∑ B : Fin n, d₂ B * partialT (N B) x t) +
        (∑ A : Fin n, δd₂ A * partialX (N A) x t) *
          (k * ((∑ B : Fin n, d₁ B * N B x t) - k * ∑ B : Fin n, d₂ B * partialX (N B) x t)) =
      ∑ A : Fin n, ∑ B : Fin n,
        (-(δd₁ A * partialX (N A) x t * (d₁ B * partialX (N B) x t)) -
          δd₁ A * partialX (N A) x t * (d₂ B * partialT (N B) x t) -
          δd₁ A * N A x t * (d₁ B * N B x t) +
          δd₁ A * N A x t * (k * (d₂ B * partialX (N B) x t)) -
          δd₂ A * partialT (N A) x t * (d₁ B * partialX (N B) x t) -
          δd₂ A * partialT (N A) x t * (d₂ B * partialT (N B) x t) +
          δd₂ A * partialX (N A) x t * (k * (d₁ B * N B x t)) -
          δd₂ A * partialX (N A) x t * (k * (k * (d₂ B * partialX (N B) x t)))) := by
    simp only [mul_add, mul_sub, Finset.sum_mul, Finset.mul_sum]
    have hsplit : ∀ (f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : Fin n → Fin n → ℝ),
        -((∑ A : Fin n, ∑ B : Fin n, f₁ A B) + (∑ A : Fin n, ∑ B : Fin n, f₂ A B)) -
          ((∑ A : Fin n, ∑ B : Fin n, f₃ A B) - (∑ A : Fin n, ∑ B : Fin n, f₄ A B)) -
          ((∑ A : Fin n, ∑ B : Fin n, f₅ A B) + (∑ A : Fin n, ∑ B : Fin n, f₆ A B)) +
          ((∑ A : Fin n, ∑ B : Fin n, f₇ A B) - (∑ A : Fin n, ∑ B : Fin n, f₈ A B)) =
        ∑ A : Fin n, ∑ B : Fin n,
          (-(f₁ A B) - f₂ A B - f₃ A B + f₄ A B - f₅ A B - f₆ A B + f₇ A B - f₈ A B) := by
      intro f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      ring
    have e1 : (∑ x_1 : Fin n, ∑ x_2 : Fin n,
          δd₁ x_2 * partialX (N x_2) x t * (d₁ x_1 * partialX (N x_1) x t)) =
        ∑ A : Fin n, ∑ B : Fin n,
          δd₁ A * partialX (N A) x t * (d₁ B * partialX (N B) x t) := Finset.sum_comm
    have e2 : (∑ x_1 : Fin n, ∑ x_2 : Fin n,
          δd₁ x_2 * partialX (N x_2) x t * (d₂ x_1 * partialT (N x_1) x t)) =
        ∑ A : Fin n, ∑ B : Fin n,
          δd₁ A * partialX (N A) x t * (d₂ B * partialT (N B) x t) := Finset.sum_comm
    have e3 : (∑ x_1 : Fin n, ∑ x_2 : Fin n, δd₁ x_2 * N x_2 x t * (d₁ x_1 * N x_1 x t)) =
        ∑ A : Fin n, ∑ B : Fin n, δd₁ A * N A x t * (d₁ B * N B x t) := Finset.sum_comm
    have e4 : (∑ x_1 : Fin n, ∑ x_2 : Fin n,
          δd₁ x_2 * N x_2 x t * (k * (d₂ x_1 * partialX (N x_1) x t))) =
        ∑ A : Fin n, ∑ B : Fin n,
          δd₁ A * N A x t * (k * (d₂ B * partialX (N B) x t)) := Finset.sum_comm
    have e5 : (∑ x_1 : Fin n, ∑ x_2 : Fin n,
          δd₂ x_2 * partialT (N x_2) x t * (d₁ x_1 * partialX (N x_1) x t)) =
        ∑ A : Fin n, ∑ B : Fin n,
          δd₂ A * partialT (N A) x t * (d₁ B * partialX (N B) x t) := Finset.sum_comm
    have e6 : (∑ x_1 : Fin n, ∑ x_2 : Fin n,
          δd₂ x_2 * partialT (N x_2) x t * (d₂ x_1 * partialT (N x_1) x t)) =
        ∑ A : Fin n, ∑ B : Fin n,
          δd₂ A * partialT (N A) x t * (d₂ B * partialT (N B) x t) := Finset.sum_comm
    have e7 : (∑ x_1 : Fin n, ∑ x_2 : Fin n,
          δd₂ x_2 * partialX (N x_2) x t * (k * (d₁ x_1 * N x_1 x t))) =
        ∑ A : Fin n, ∑ B : Fin n,
          δd₂ A * partialX (N A) x t * (k * (d₁ B * N B x t)) := Finset.sum_comm
    have e8 : (∑ x_1 : Fin n, ∑ x_2 : Fin n,
          δd₂ x_2 * partialX (N x_2) x t * (k * (k * (d₂ x_1 * partialX (N x_1) x t)))) =
        ∑ A : Fin n, ∑ B : Fin n,
          δd₂ A * partialX (N A) x t * (k * (k * (d₂ B * partialX (N B) x t))) := Finset.sum_comm
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    exact hsplit _ _ _ _ _ _ _ _
  rw [h1]
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ hterm A B

/-- Negative semidefiniteness of the discrete finite element block stiffness quadratic form: for
any $C^1$ shape functions `N` and nodal vectors `d₁, d₂`, the block quadratic form equals
$-\int_0^T \int_0^L ((\partial_x p_h + \partial_t l_h)^2 + (p_h - k \partial_x l_h)^2)\,dx\,dt
\le 0$ whenever `0 ≤ L` and `0 ≤ T`. -/
theorem heatStiff_quadratic_nonpos {n : ℕ} {k L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    {N : Fin n → ℝ → ℝ → ℝ} (hN : ∀ A, ContDiff ℝ 1 (Function.uncurry (N A)))
    (d₁ d₂ : Fin n → ℝ) :
    (∑ A : Fin n, d₁ A * ∑ B : Fin n, (heatStiffK11 L T N A B * d₁ B +
        heatStiffK12 k L T N A B * d₂ B) +
      ∑ A : Fin n, d₂ A * ∑ B : Fin n, (heatStiffK21 k L T N A B * d₁ B +
        heatStiffK22 k L T N A B * d₂ B)) =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        ((partialX (feSpaceTimeField N d₁) x t + partialT (feSpaceTimeField N d₂) x t) ^ 2 +
          (feSpaceTimeField N d₁ x t - k * partialX (feSpaceTimeField N d₂) x t) ^ 2)) ∧
    (∑ A : Fin n, d₁ A * ∑ B : Fin n, (heatStiffK11 L T N A B * d₁ B +
        heatStiffK12 k L T N A B * d₂ B) +
      ∑ A : Fin n, d₂ A * ∑ B : Fin n, (heatStiffK21 k L T N A B * d₁ B +
        heatStiffK22 k L T N A B * d₂ B)) ≤ 0 := by
  let p := feSpaceTimeField N d₁
  let l := feSpaceTimeField N d₂
  have hp1 := contDiff_feSpaceTimeField hN d₁
  have hl1 := contDiff_feSpaceTimeField hN d₂
  have hcA : Continuous (Function.uncurry fun x t ↦
      partialX p x t * (partialX p x t + partialT l x t)) :=
    (continuous_uncurry_partialX hp1).mul
      ((continuous_uncurry_partialX hp1).add (continuous_uncurry_partialT hl1))
  have hcB : Continuous (Function.uncurry fun x t ↦ p x t * (p x t - k * partialX l x t)) :=
    hp1.continuous.mul (hp1.continuous.sub (continuous_const.mul (continuous_uncurry_partialX hl1)))
  have hcC : Continuous (Function.uncurry fun x t ↦
      partialT l x t * (partialX p x t + partialT l x t)) :=
    (continuous_uncurry_partialT hl1).mul
      ((continuous_uncurry_partialX hp1).add (continuous_uncurry_partialT hl1))
  have hcD : Continuous (Function.uncurry fun x t ↦
      partialX l x t * (k * (p x t - k * partialX l x t))) :=
    (continuous_uncurry_partialX hl1).mul
      (continuous_const.mul
        (hp1.continuous.sub (continuous_const.mul (continuous_uncurry_partialX hl1))))
  have hid := fe_bilinear_bulk_identity k L T hN d₁ d₂ d₁ d₂
  have heq : -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialX p x t * (partialX p x t + partialT l x t)) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, p x t * (p x t - k * partialX l x t)) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialT l x t * (partialX p x t + partialT l x t)) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialX l x t * (k * (p x t - k * partialX l x t))) =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        ((partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2)) := by
    have hiA := intervalIntegrable_intX L 0 T hcA
    have hiB := intervalIntegrable_intX L 0 T hcB
    have hiC := intervalIntegrable_intX L 0 T hcC
    have hiD := intervalIntegrable_intX L 0 T hcD
    let fA : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L, partialX p x t * (partialX p x t + partialT l x t)
    let fB : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L, p x t * (p x t - k * partialX l x t)
    let fC : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L, partialT l x t * (partialX p x t + partialT l x t)
    let fD : ℝ → ℝ := fun t ↦
      ∫ x in (0 : ℝ)..L, partialX l x t * (k * (p x t - k * partialX l x t))
    have hiAB : IntervalIntegrable (fun t ↦ fA t + fB t) MeasureTheory.volume 0 T := hiA.add hiB
    have hT_pos : (∫ t in (0 : ℝ)..T, fA t) + (∫ t in (0 : ℝ)..T, fB t) +
        (∫ t in (0 : ℝ)..T, fC t) - (∫ t in (0 : ℝ)..T, fD t) =
        ∫ t in (0 : ℝ)..T, (fA t + fB t + fC t - fD t) := by
      rw [← intervalIntegral.integral_add hiA hiB,
        ← intervalIntegral.integral_add hiAB hiC,
        ← intervalIntegral.integral_sub (hiAB.add hiC) hiD]
    have hinner : ∀ t : ℝ, fA t + fB t + fC t - fD t =
        ∫ x in (0 : ℝ)..L,
          ((partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2) :=
      fun t ↦ by
        have hsA := intervalIntegrable_sliceX 0 L t hcA
        have hsB := intervalIntegrable_sliceX 0 L t hcB
        have hsC := intervalIntegrable_sliceX 0 L t hcC
        have hsD := intervalIntegrable_sliceX 0 L t hcD
        dsimp [fA, fB, fC, fD]
        rw [← intervalIntegral.integral_add hsA hsB,
          ← intervalIntegral.integral_add (hsA.add hsB) hsC,
          ← intervalIntegral.integral_sub ((hsA.add hsB).add hsC) hsD]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    change -(∫ t in (0 : ℝ)..T, fA t) - (∫ t in (0 : ℝ)..T, fB t) -
        (∫ t in (0 : ℝ)..T, fC t) + (∫ t in (0 : ℝ)..T, fD t) = _
    have hneg_pos : -(∫ t in (0 : ℝ)..T, fA t) - (∫ t in (0 : ℝ)..T, fB t) -
        (∫ t in (0 : ℝ)..T, fC t) + (∫ t in (0 : ℝ)..T, fD t) =
        -((∫ t in (0 : ℝ)..T, fA t) + (∫ t in (0 : ℝ)..T, fB t) +
          (∫ t in (0 : ℝ)..T, fC t) - (∫ t in (0 : ℝ)..T, fD t)) := by ring
    rw [hneg_pos, hT_pos]
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ hinner t
  have hfinal : (∑ A : Fin n, d₁ A * ∑ B : Fin n, (heatStiffK11 L T N A B * d₁ B +
        heatStiffK12 k L T N A B * d₂ B) +
      ∑ A : Fin n, d₂ A * ∑ B : Fin n, (heatStiffK21 k L T N A B * d₁ B +
        heatStiffK22 k L T N A B * d₂ B)) =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        ((partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2)) :=
    hid.symm.trans heq
  refine ⟨hfinal, ?_⟩
  rw [hfinal, neg_nonpos]
  exact intervalIntegral.integral_nonneg hT fun _ _ ↦
    intervalIntegral.integral_nonneg hL fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Exact Galerkin weak-to-matrix identity (mixed Neumann-right boundary conditions): for $C^1$
shape functions `N` and continuous primal data `(θ₀, θ_l, π_r)`, evaluating
`dualHeatWeakResidual` at `(l_h, p_h)` against `(δl_h, δp_h)` equals the finite element matrix
bilinear pairing with blocks `K₁₁, K₁₂, K₂₁, K₂₂` and load vectors `R₁, R₂`. -/
theorem dualHeatWeakResidual_fe_eq {n : ℕ} (k L T : ℝ) {N : Fin n → ℝ → ℝ → ℝ}
    {θ₀ θ_l π_r : ℝ → ℝ} (hN : ∀ A, ContDiff ℝ 1 (Function.uncurry (N A)))
    (hθ₀ : ContinuousOn θ₀ (Set.uIcc 0 L)) (hθ_l : ContinuousOn θ_l (Set.uIcc 0 T))
    (hπ_r : ContinuousOn π_r (Set.uIcc 0 T)) (d₁ d₂ δd₁ δd₂ : Fin n → ℝ) :
    dualHeatWeakResidual k L T θ₀ θ_l π_r
      (feSpaceTimeField N d₂) (feSpaceTimeField N d₁)
      (feSpaceTimeField N δd₂) (feSpaceTimeField N δd₁) =
    ∑ A : Fin n, δd₁ A *
        ((∑ B : Fin n, (heatStiffK11 L T N A B * d₁ B + heatStiffK12 k L T N A B * d₂ B)) -
          heatLoadR1 T N θ_l A) +
      ∑ A : Fin n, δd₂ A *
        ((∑ B : Fin n, (heatStiffK21 k L T N A B * d₁ B + heatStiffK22 k L T N A B * d₂ B)) -
          heatLoadR2 k L T N θ₀ π_r A) := by
  have hbulk := fe_bilinear_bulk_identity k L T hN d₁ d₂ δd₁ δd₂
  have hR1 : (∫ t in (0 : ℝ)..T, θ_l t * feSpaceTimeField N δd₁ 0 t) =
      ∑ A : Fin n, δd₁ A * heatLoadR1 T N θ_l A := by
    have hfun : (fun t ↦ θ_l t * feSpaceTimeField N δd₁ 0 t) =
        fun t ↦ ∑ A : Fin n, δd₁ A * (N A 0 t * θ_l t) := by
      ext t; simp only [feSpaceTimeField_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum fun A _ ↦ ?_]
    · simp [heatLoadR1_apply, intervalIntegral.integral_const_mul]
    · exact (continuousOn_const.mul
        (((hN A).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
          hθ_l)).intervalIntegrable
  have hR2a : (∫ x in (0 : ℝ)..L, θ₀ x * feSpaceTimeField N δd₂ x 0) =
      ∑ A : Fin n, δd₂ A * (∫ x in (0 : ℝ)..L, N A x 0 * θ₀ x) := by
    have hfun : (fun x ↦ θ₀ x * feSpaceTimeField N δd₂ x 0) =
        fun x ↦ ∑ A : Fin n, δd₂ A * (N A x 0 * θ₀ x) := by
      ext x; simp only [feSpaceTimeField_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum fun A _ ↦ ?_]
    · simp [intervalIntegral.integral_const_mul]
    · exact (continuousOn_const.mul
        (((hN A).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.mul
          hθ₀)).intervalIntegrable
  have hR2b : (∫ t in (0 : ℝ)..T, k * π_r t * feSpaceTimeField N δd₂ L t) =
      ∑ A : Fin n, δd₂ A * (∫ t in (0 : ℝ)..T, N A L t * (k * π_r t)) := by
    have hfun : (fun t ↦ k * π_r t * feSpaceTimeField N δd₂ L t) =
        fun t ↦ ∑ A : Fin n, δd₂ A * (N A L t * (k * π_r t)) := by
      ext t; simp only [feSpaceTimeField_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum fun A _ ↦ ?_]
    · simp [intervalIntegral.integral_const_mul]
    · exact (continuousOn_const.mul
        (((hN A).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
          (continuousOn_const.mul hπ_r))).intervalIntegrable
  rw [dualHeatWeakResidual_apply, hbulk, hR1, hR2a, hR2b]
  simp only [heatLoadR2_apply, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Exact Galerkin weak-to-matrix identity (Dirichlet-right boundary conditions): for $C^1$ shape
functions `N` and continuous primal data `(θ₀, θ_l, θ_r)`, evaluating
`dualHeatDirichletWeakResidual` at `(l_h, p_h)` against `(δl_h, δp_h)` equals the finite element
matrix bilinear pairing with blocks `K₁₁, K₁₂, K₂₁, K₂₂` and Dirichlet loads. -/
theorem dualHeatDirichletWeakResidual_fe_eq {n : ℕ} (k L T : ℝ) {N : Fin n → ℝ → ℝ → ℝ}
    {θ₀ θ_l θ_r : ℝ → ℝ} (hN : ∀ A, ContDiff ℝ 1 (Function.uncurry (N A)))
    (hθ₀ : ContinuousOn θ₀ (Set.uIcc 0 L)) (hθ_l : ContinuousOn θ_l (Set.uIcc 0 T))
    (hθ_r : ContinuousOn θ_r (Set.uIcc 0 T)) (d₁ d₂ δd₁ δd₂ : Fin n → ℝ) :
    dualHeatDirichletWeakResidual k L T θ₀ θ_l θ_r
      (feSpaceTimeField N d₂) (feSpaceTimeField N d₁)
      (feSpaceTimeField N δd₂) (feSpaceTimeField N δd₁) =
    ∑ A : Fin n, δd₁ A *
        ((∑ B : Fin n, (heatStiffK11 L T N A B * d₁ B + heatStiffK12 k L T N A B * d₂ B)) -
          heatDirichletLoadR1 L T N θ_l θ_r A) +
      ∑ A : Fin n, δd₂ A *
        ((∑ B : Fin n, (heatStiffK21 k L T N A B * d₁ B + heatStiffK22 k L T N A B * d₂ B)) -
          heatDirichletLoadR2 L N θ₀ A) := by
  have hbulk := fe_bilinear_bulk_identity k L T hN d₁ d₂ δd₁ δd₂
  have hR1 : (∫ t in (0 : ℝ)..T, θ_r t * feSpaceTimeField N δd₁ L t) -
      (∫ t in (0 : ℝ)..T, θ_l t * feSpaceTimeField N δd₁ 0 t) =
      -(∑ A : Fin n, δd₁ A * heatDirichletLoadR1 L T N θ_l θ_r A) := by
    have hR : (∫ t in (0 : ℝ)..T, θ_r t * feSpaceTimeField N δd₁ L t) =
        ∑ A : Fin n, δd₁ A * (∫ t in (0 : ℝ)..T, N A L t * θ_r t) := by
      have hfun : (fun t ↦ θ_r t * feSpaceTimeField N δd₁ L t) =
          fun t ↦ ∑ A : Fin n, δd₁ A * (N A L t * θ_r t) := by
        ext t; simp only [feSpaceTimeField_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfun, intervalIntegral.integral_finsetSum fun A _ ↦ ?_]
      · simp [intervalIntegral.integral_const_mul]
      · exact (continuousOn_const.mul
          (((hN A).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
            hθ_r)).intervalIntegrable
    have hL' : (∫ t in (0 : ℝ)..T, θ_l t * feSpaceTimeField N δd₁ 0 t) =
        ∑ A : Fin n, δd₁ A * (∫ t in (0 : ℝ)..T, N A 0 t * θ_l t) := by
      have hfun : (fun t ↦ θ_l t * feSpaceTimeField N δd₁ 0 t) =
          fun t ↦ ∑ A : Fin n, δd₁ A * (N A 0 t * θ_l t) := by
        ext t; simp only [feSpaceTimeField_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfun, intervalIntegral.integral_finsetSum fun A _ ↦ ?_]
      · simp [intervalIntegral.integral_const_mul]
      · exact (continuousOn_const.mul
          (((hN A).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
            hθ_l)).intervalIntegrable
    have hload : ∀ A, heatDirichletLoadR1 L T N θ_l θ_r A =
        (∫ t in (0 : ℝ)..T, N A 0 t * θ_l t) - ∫ t in (0 : ℝ)..T, N A L t * θ_r t := fun A ↦ by
      rw [heatDirichletLoadR1_apply, intervalIntegral.integral_sub]
      · exact (((hN A).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
          hθ_l).intervalIntegrable
      · exact (((hN A).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
          hθ_r).intervalIntegrable
    rw [hR, hL']; simp_rw [hload, mul_sub, Finset.sum_sub_distrib]; ring
  have hR2 : (∫ x in (0 : ℝ)..L, θ₀ x * feSpaceTimeField N δd₂ x 0) =
      ∑ A : Fin n, δd₂ A * heatDirichletLoadR2 L N θ₀ A := by
    have hfun : (fun x ↦ θ₀ x * feSpaceTimeField N δd₂ x 0) =
        fun x ↦ ∑ A : Fin n, δd₂ A * (N A x 0 * θ₀ x) := by
      ext x; simp only [feSpaceTimeField_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum fun A _ ↦ ?_]
    · simp [heatDirichletLoadR2_apply, intervalIntegral.integral_const_mul]
    · exact (continuousOn_const.mul
        (((hN A).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.mul
          hθ₀)).intervalIntegrable
  rw [dualHeatDirichletWeakResidual_apply]
  have hsplit : -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialX (feSpaceTimeField N δd₁) x t *
          (partialX (feSpaceTimeField N d₁) x t + partialT (feSpaceTimeField N d₂) x t)) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        feSpaceTimeField N δd₁ x t *
          (feSpaceTimeField N d₁ x t - k * partialX (feSpaceTimeField N d₂) x t)) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialT (feSpaceTimeField N δd₂) x t *
          (partialX (feSpaceTimeField N d₁) x t + partialT (feSpaceTimeField N d₂) x t)) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialX (feSpaceTimeField N δd₂) x t *
          (k * (feSpaceTimeField N d₁ x t - k * partialX (feSpaceTimeField N d₂) x t))) -
      (∫ x in (0 : ℝ)..L, θ₀ x * feSpaceTimeField N δd₂ x 0) +
      (∫ t in (0 : ℝ)..T, θ_r t * feSpaceTimeField N δd₁ L t) -
      (∫ t in (0 : ℝ)..T, θ_l t * feSpaceTimeField N δd₁ 0 t) =
      (∑ A : Fin n, δd₁ A * ∑ B : Fin n, (heatStiffK11 L T N A B * d₁ B +
          heatStiffK12 k L T N A B * d₂ B) +
        ∑ A : Fin n, δd₂ A * ∑ B : Fin n, (heatStiffK21 k L T N A B * d₁ B +
          heatStiffK22 k L T N A B * d₂ B)) -
      (∑ A : Fin n, δd₂ A * heatDirichletLoadR2 L N θ₀ A) +
      (-(∑ A : Fin n, δd₁ A * heatDirichletLoadR1 L T N θ_l θ_r A)) := by
    linarith [hbulk, hR1, hR2]
  rw [hsplit]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Equivalence between vanishing of the Galerkin `dualHeatWeakResidual` over all free test vectors
supported on `freeP, freeL : Set (Fin n)` and the unconstrained finite element nodal equations
`∑ B, (K₁₁^{AB} d₁^B + K₁₂^{AB} d₂^B) = R₁^A` (`A ∈ freeP`) and
`∑ B, (K₂₁^{AB} d₁^B + K₂₂^{AB} d₂^B) = R₂^A` (`A ∈ freeL`). -/
theorem dualHeatWeakResidual_fe_iff_nodal {n : ℕ} (k L T : ℝ) {N : Fin n → ℝ → ℝ → ℝ}
    {θ₀ θ_l π_r : ℝ → ℝ} (hN : ∀ A, ContDiff ℝ 1 (Function.uncurry (N A)))
    (hθ₀ : ContinuousOn θ₀ (Set.uIcc 0 L)) (hθ_l : ContinuousOn θ_l (Set.uIcc 0 T))
    (hπ_r : ContinuousOn π_r (Set.uIcc 0 T)) (freeP freeL : Set (Fin n)) (d₁ d₂ : Fin n → ℝ) :
    (∀ δd₁ δd₂ : Fin n → ℝ,
      (∀ A, A ∉ freeP → δd₁ A = 0) → (∀ A, A ∉ freeL → δd₂ A = 0) →
      dualHeatWeakResidual k L T θ₀ θ_l π_r
        (feSpaceTimeField N d₂) (feSpaceTimeField N d₁)
        (feSpaceTimeField N δd₂) (feSpaceTimeField N δd₁) = 0) ↔
    (∀ A ∈ freeP,
      ∑ B : Fin n, (heatStiffK11 L T N A B * d₁ B + heatStiffK12 k L T N A B * d₂ B) =
        heatLoadR1 T N θ_l A) ∧
    (∀ A ∈ freeL,
      ∑ B : Fin n, (heatStiffK21 k L T N A B * d₁ B + heatStiffK22 k L T N A B * d₂ B) =
        heatLoadR2 k L T N θ₀ π_r A) := by
  classical
  constructor
  · intro h
    refine ⟨fun A hA ↦ ?_, fun A hA ↦ ?_⟩
    · have h0 := h (Pi.single A 1) 0 (fun B hB ↦ by simp [ne_of_mem_of_not_mem hA hB])
        (fun _ _ ↦ rfl)
      rw [dualHeatWeakResidual_fe_eq k L T hN hθ₀ hθ_l hπ_r] at h0
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Pi.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      exact sub_eq_zero.mp h0
    · have h0 := h 0 (Pi.single A 1) (fun _ _ ↦ rfl)
        (fun B hB ↦ by simp [ne_of_mem_of_not_mem hA hB])
      rw [dualHeatWeakResidual_fe_eq k L T hN hθ₀ hθ_l hπ_r] at h0
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Pi.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      exact sub_eq_zero.mp h0
  · rintro ⟨h1, h2⟩ δd₁ δd₂ hδ1 hδ2
    rw [dualHeatWeakResidual_fe_eq k L T hN hθ₀ hθ_l hπ_r]
    have s1 : (∑ A : Fin n, δd₁ A *
        ((∑ B : Fin n, (heatStiffK11 L T N A B * d₁ B + heatStiffK12 k L T N A B * d₂ B)) -
          heatLoadR1 T N θ_l A)) = 0 :=
      Finset.sum_eq_zero fun A _ ↦ by
        by_cases hA : A ∈ freeP
        · rw [h1 A hA, sub_self, mul_zero]
        · rw [hδ1 A hA, zero_mul]
    have s2 : (∑ A : Fin n, δd₂ A *
        ((∑ B : Fin n, (heatStiffK21 k L T N A B * d₁ B + heatStiffK22 k L T N A B * d₂ B)) -
          heatLoadR2 k L T N θ₀ π_r A)) = 0 :=
      Finset.sum_eq_zero fun A _ ↦ by
        by_cases hA : A ∈ freeL
        · rw [h2 A hA, sub_self, mul_zero]
        · rw [hδ2 A hA, zero_mul]
    rw [s1, s2, add_zero]

/-- Equivalence between vanishing of the Galerkin `dualHeatDirichletWeakResidual` over all free
test vectors supported on `freeP, freeL : Set (Fin n)` and the unconstrained finite element nodal
equations `∑ B, (K₁₁^{AB} d₁^B + K₁₂^{AB} d₂^B) = R_{1,\mathrm{Dir}}^A` (`A ∈ freeP`) and
`∑ B, (K₂₁^{AB} d₁^B + K₂₂^{AB} d₂^B) = R_{2,\mathrm{Dir}}^A` (`A ∈ freeL`). -/
theorem dualHeatDirichletWeakResidual_fe_iff_nodal {n : ℕ} (k L T : ℝ) {N : Fin n → ℝ → ℝ → ℝ}
    {θ₀ θ_l θ_r : ℝ → ℝ} (hN : ∀ A, ContDiff ℝ 1 (Function.uncurry (N A)))
    (hθ₀ : ContinuousOn θ₀ (Set.uIcc 0 L)) (hθ_l : ContinuousOn θ_l (Set.uIcc 0 T))
    (hθ_r : ContinuousOn θ_r (Set.uIcc 0 T)) (freeP freeL : Set (Fin n)) (d₁ d₂ : Fin n → ℝ) :
    (∀ δd₁ δd₂ : Fin n → ℝ,
      (∀ A, A ∉ freeP → δd₁ A = 0) → (∀ A, A ∉ freeL → δd₂ A = 0) →
      dualHeatDirichletWeakResidual k L T θ₀ θ_l θ_r
        (feSpaceTimeField N d₂) (feSpaceTimeField N d₁)
        (feSpaceTimeField N δd₂) (feSpaceTimeField N δd₁) = 0) ↔
    (∀ A ∈ freeP,
      ∑ B : Fin n, (heatStiffK11 L T N A B * d₁ B + heatStiffK12 k L T N A B * d₂ B) =
        heatDirichletLoadR1 L T N θ_l θ_r A) ∧
    (∀ A ∈ freeL,
      ∑ B : Fin n, (heatStiffK21 k L T N A B * d₁ B + heatStiffK22 k L T N A B * d₂ B) =
        heatDirichletLoadR2 L N θ₀ A) := by
  classical
  constructor
  · intro h
    refine ⟨fun A hA ↦ ?_, fun A hA ↦ ?_⟩
    · have h0 := h (Pi.single A 1) 0 (fun B hB ↦ by simp [ne_of_mem_of_not_mem hA hB])
        (fun _ _ ↦ rfl)
      rw [dualHeatDirichletWeakResidual_fe_eq k L T hN hθ₀ hθ_l hθ_r] at h0
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Pi.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      exact sub_eq_zero.mp h0
    · have h0 := h 0 (Pi.single A 1) (fun _ _ ↦ rfl)
        (fun B hB ↦ by simp [ne_of_mem_of_not_mem hA hB])
      rw [dualHeatDirichletWeakResidual_fe_eq k L T hN hθ₀ hθ_l hθ_r] at h0
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Pi.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      exact sub_eq_zero.mp h0
  · rintro ⟨h1, h2⟩ δd₁ δd₂ hδ1 hδ2
    rw [dualHeatDirichletWeakResidual_fe_eq k L T hN hθ₀ hθ_l hθ_r]
    have s1 : (∑ A : Fin n, δd₁ A *
        ((∑ B : Fin n, (heatStiffK11 L T N A B * d₁ B + heatStiffK12 k L T N A B * d₂ B)) -
          heatDirichletLoadR1 L T N θ_l θ_r A)) = 0 :=
      Finset.sum_eq_zero fun A _ ↦ by
        by_cases hA : A ∈ freeP
        · rw [h1 A hA, sub_self, mul_zero]
        · rw [hδ1 A hA, zero_mul]
    have s2 : (∑ A : Fin n, δd₂ A *
        ((∑ B : Fin n, (heatStiffK21 k L T N A B * d₁ B + heatStiffK22 k L T N A B * d₂ B)) -
          heatDirichletLoadR2 L N θ₀ A)) = 0 :=
      Finset.sum_eq_zero fun A _ ↦ by
        by_cases hA : A ∈ freeL
        · rw [h2 A hA, sub_self, mul_zero]
        · rw [hδ2 A hA, zero_mul]
    rw [s1, s2, add_zero]

end Papers.arxiv_2304_09418
