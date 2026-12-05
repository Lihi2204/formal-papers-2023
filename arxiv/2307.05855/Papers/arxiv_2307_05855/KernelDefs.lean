module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André L. Marchildon and David W. Zingg, "A Solution to the Ill-Conditioning of Gradient-Enhanced
Covariance Matrices for Gaussian Processes", arXiv:2307.05855 (v1),
https://arxiv.org/abs/2307.05855v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2307_05855.SpectralConditioning
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Anisotropic Gaussian Kernel, Analytic Derivatives, and Gradient-Enhanced Kernel Matrices

This module defines the anisotropic Gaussian kernel (`gaussianKernel`), proves its first and mixed
second partial derivatives via `HasDerivAt` together with the dimensionless chain rule
(`Eq_grad_xtil`), and defines the gradient-free kernel matrix `gaussianKernelMatrix` (`K`), the
coordinate-difference matrix `coordDiffMatrix` (`R_i`), the gradient-enhanced kernel matrix
`gradKernelMatrix` (`K_∇`), the diagonal preconditioner `precondMatrix` (`P`), the preconditioned
matrix `precondGradKernelMatrix` (`K̃_∇`), and the regularized covariance matrices.

## Main declarations

- `Papers.arxiv_2307_05855.gaussianKernel`,
  `Papers.arxiv_2307_05855.gaussianKernel_hasDerivAt_left`,
  `Papers.arxiv_2307_05855.gaussianKernel_hasDerivAt_right`,
  `Papers.arxiv_2307_05855.gaussianKernelDerivLeft_hasDerivAt_right`,
  `Papers.arxiv_2307_05855.gaussianKernel_hasDerivAt_scaled`.
- `Papers.arxiv_2307_05855.GradIdx`, `Papers.arxiv_2307_05855.gaussianKernelMatrix`,
  `Papers.arxiv_2307_05855.coordDiffMatrix`,
  `Papers.arxiv_2307_05855.coordDiffMatrix_eq_vecMulVec_sub`,
  `Papers.arxiv_2307_05855.scaledPoints`, `Papers.arxiv_2307_05855.gradKernelMatrix`,
  `Papers.arxiv_2307_05855.gradKernelMatrix_block_hadamard`,
  `Papers.arxiv_2307_05855.precondMatrix`,
  `Papers.arxiv_2307_05855.precondGradKernelMatrix`,
  `Papers.arxiv_2307_05855.precondGradKernelMatrix_block_hadamard`,
  `Papers.arxiv_2307_05855.precond_conj_gradKernelMatrix`,
  `Papers.arxiv_2307_05855.gradCovMatrix_precond_identity`.

## Source correspondence

- `Sections/paper_core.tex` (`arXiv:2307.05855v1`):
  - `Eq_Gaussian_kernel` (l. 24), `Eq_matrix_K` (l. 29), Eq. (53).
  - `Eq_Kg_entry_grad_w_obj` (l. 66), `Eq_Kg_entry_obj_w_grad` (l. 68),
    `Eq_Kg_entry_grad_w_grad` (l. 70), `Eq_Kg_form` / `Eq_Kg` (l. 77–91), `Eq_matR` (l. 98–106),
    `Eq_diag_Kg` (l. 112), `Eq_grad_cov_mat` (l. 118).
  - `Eq_Pmat_gen` / `Eq_Pmat` (l. 237–239), `Eq_grad_xtil` (l. 247), `Eq_Kgtil` (l. 253–269),
    Eq. (275).

## Formalization Notes

- In `Sections/paper_core.tex`, Eq. (230) writes
  `((1 / σ_K) P⁻¹)⁻¹ Σ_∇ ((1 / σ_K) P⁻¹)⁻¹ = P⁻¹ K_∇ P⁻¹`, whereas the outer inverse produces
  `σ_K⁴ P K_∇ P` rather than `P⁻¹ K_∇ P⁻¹`; the intended normalization is
  `(σ_K P)⁻¹ Σ_∇ (σ_K P)⁻¹ = P⁻¹ K_∇ P⁻¹`. See `README.md#formalization-notes`.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2307_05855

/-! ### Gaussian kernel, analytic derivatives, and chain-rule preconditioning -/

section GaussianKernel

/-- The anisotropic Gaussian (squared exponential) kernel (`Eq_Gaussian_kernel`):
`k(x, y; γ) = exp (-(1/2) * ∑ i, γ_i² * (x_i - y_i)²)`. -/
noncomputable def gaussianKernel {d : ℕ} (γ x y : Fin d → ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin d, (γ i) ^ 2 * (x i - y i) ^ 2)

/-- Definitional expansion of `gaussianKernel`. -/
theorem gaussianKernel_def {d : ℕ} (γ x y : Fin d → ℝ) :
    gaussianKernel γ x y =
      Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin d, (γ i) ^ 2 * (x i - y i) ^ 2) := by
  rfl

/-- `gaussianKernel` is strictly positive everywhere. -/
theorem gaussianKernel_pos {d : ℕ} (γ x y : Fin d → ℝ) : 0 < gaussianKernel γ x y :=
  Real.exp_pos _

/-- `gaussianKernel` is symmetric in `x` and `y`. -/
theorem gaussianKernel_symm {d : ℕ} (γ x y : Fin d → ℝ) :
    gaussianKernel γ x y = gaussianKernel γ y x := by
  simp only [gaussianKernel_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- On the diagonal `x = y`, `gaussianKernel` equals `1`. -/
@[simp, grind =]
theorem gaussianKernel_self {d : ℕ} (γ x : Fin d → ℝ) : gaussianKernel γ x x = 1 := by
  simp [gaussianKernel_def]

/-- `gaussianKernel` is bounded above by `1`. -/
theorem gaussianKernel_le_one {d : ℕ} (γ x y : Fin d → ℝ) : gaussianKernel γ x y ≤ 1 := by
  rw [gaussianKernel_def, Real.exp_le_one_iff]
  have hsum : 0 ≤ ∑ i : Fin d, (γ i) ^ 2 * (x i - y i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- Factorization of `gaussianKernel` into 1D factors along each coordinate. -/
theorem gaussianKernel_eq_prod {d : ℕ} (γ x y : Fin d → ℝ) :
    gaussianKernel γ x y =
      ∏ i : Fin d, Real.exp (-(1 / 2 : ℝ) * (γ i) ^ 2 * (x i - y i) ^ 2) := by
  rw [gaussianKernel_def, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring_nf

/-- Rescaling invariance:
`gaussianKernel γ x y = gaussianKernel 1 (fun i ↦ γ i * x i) (fun i ↦ γ i * y i)`. -/
theorem gaussianKernel_eq_unit_scaled {d : ℕ} (γ x y : Fin d → ℝ) :
    gaussianKernel γ x y =
      gaussianKernel (fun _ ↦ 1) (fun i ↦ γ i * x i) (fun i ↦ γ i * y i) := by
  simp only [gaussianKernel_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- First partial derivative `∂k(x, y)/∂x_i` (`Eq_Kg_entry_grad_w_obj`). -/
noncomputable def gaussianKernelDerivLeft {d : ℕ} (γ x y : Fin d → ℝ) (i : Fin d) : ℝ :=
  -(γ i) ^ 2 * (x i - y i) * gaussianKernel γ x y

/-- Definitional expansion of `gaussianKernelDerivLeft`. -/
theorem gaussianKernelDerivLeft_def {d : ℕ} (γ x y : Fin d → ℝ) (i : Fin d) :
    gaussianKernelDerivLeft γ x y i = -(γ i) ^ 2 * (x i - y i) * gaussianKernel γ x y := by
  rfl

/-- First partial derivative `∂k(x, y)/∂y_j` (`Eq_Kg_entry_obj_w_grad`). -/
noncomputable def gaussianKernelDerivRight {d : ℕ} (γ x y : Fin d → ℝ) (j : Fin d) : ℝ :=
  (γ j) ^ 2 * (x j - y j) * gaussianKernel γ x y

/-- Definitional expansion of `gaussianKernelDerivRight`. -/
theorem gaussianKernelDerivRight_def {d : ℕ} (γ x y : Fin d → ℝ) (j : Fin d) :
    gaussianKernelDerivRight γ x y j = (γ j) ^ 2 * (x j - y j) * gaussianKernel γ x y := by
  rfl

/-- Mixed second partial derivative `∂²k(x, y)/(∂x_i ∂y_j)` (`Eq_Kg_entry_grad_w_grad`). -/
noncomputable def gaussianKernelMixedDeriv {d : ℕ} (γ x y : Fin d → ℝ) (i j : Fin d) : ℝ :=
  ((if i = j then (γ i) ^ 2 else 0) - (γ i) ^ 2 * (γ j) ^ 2 * (x i - y i) * (x j - y j)) *
    gaussianKernel γ x y

/-- Definitional expansion of `gaussianKernelMixedDeriv`. -/
theorem gaussianKernelMixedDeriv_def {d : ℕ} (γ x y : Fin d → ℝ) (i j : Fin d) :
    gaussianKernelMixedDeriv γ x y i j =
      ((if i = j then (γ i) ^ 2 else 0) -
        (γ i) ^ 2 * (γ j) ^ 2 * (x i - y i) * (x j - y j)) *
      gaussianKernel γ x y := by
  rfl

/-- Analytic verification of `Eq_Kg_entry_grad_w_obj`: `∂k(x, y)/∂x_i` equals
`gaussianKernelDerivLeft γ x y i`. -/
theorem gaussianKernel_hasDerivAt_left {d : ℕ} (γ x y : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t ↦ gaussianKernel γ (Function.update x i t) y)
      (gaussianKernelDerivLeft γ x y i) (x i) := by
  have hsum : HasDerivAt
      (fun t ↦ -(1 / 2 : ℝ) * ∑ l : Fin d, (γ l) ^ 2 * (Function.update x i t l - y l) ^ 2)
      (-(γ i) ^ 2 * (x i - y i)) (x i) := by
    have hterm : ∀ l : Fin d, HasDerivAt
        (fun t ↦ (γ l) ^ 2 * (Function.update x i t l - y l) ^ 2)
        (if l = i then 2 * (γ i) ^ 2 * (x i - y i) else 0) (x i) := by
      intro l
      by_cases hli : l = i
      · subst hli
        have h1 : HasDerivAt (fun t : ℝ ↦ t - y l) 1 (x l) := (hasDerivAt_id (x l)).sub_const (y l)
        have h2 := h1.pow 2
        have h3 := h2.const_mul ((γ l) ^ 2)
        simpa [Function.update_self, mul_assoc, mul_left_comm, mul_comm] using h3
      · have hconst : (fun t ↦ (γ l) ^ 2 * (Function.update x i t l - y l) ^ 2) =
            fun _ ↦ (γ l) ^ 2 * (x l - y l) ^ 2 := by
          ext t; simp [Function.update_of_ne hli]
        rw [hconst, ite_eq_right_iff.mpr (fun h ↦ absurd h hli)]
        exact hasDerivAt_const (x i) _
    have hs := (HasDerivAt.sum fun l (_ : l ∈ Finset.univ) ↦ hterm l).const_mul (-(1 / 2 : ℝ))
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs
    convert hs using 1
    · ext t; simp [Finset.sum_apply]
    · ring
  have hexp := hsum.exp
  have hval : Function.update x i (x i) = x := Function.update_eq_self i x
  convert hexp using 1
  · ext t; rfl
  · rw [gaussianKernelDerivLeft_def, gaussianKernel_def, hval]
    ring

/-- Analytic verification of `Eq_Kg_entry_obj_w_grad`: `∂k(x, y)/∂y_j` equals
`gaussianKernelDerivRight γ x y j`. -/
theorem gaussianKernel_hasDerivAt_right {d : ℕ} (γ x y : Fin d → ℝ) (j : Fin d) :
    HasDerivAt (fun t ↦ gaussianKernel γ x (Function.update y j t))
      (gaussianKernelDerivRight γ x y j) (y j) := by
  have hsym : (fun t ↦ gaussianKernel γ x (Function.update y j t)) =
      (fun t ↦ gaussianKernel γ (Function.update y j t) x) := by
    ext t; exact gaussianKernel_symm γ x _
  rw [hsym]
  convert gaussianKernel_hasDerivAt_left γ y x j using 1
  rw [gaussianKernelDerivRight_def, gaussianKernelDerivLeft_def, gaussianKernel_symm γ y x]
  ring

/-- Analytic verification of `Eq_Kg_entry_grad_w_grad`: `∂/∂y_j (∂k(x, y)/∂x_i)` equals
`gaussianKernelMixedDeriv γ x y i j`. -/
theorem gaussianKernelDerivLeft_hasDerivAt_right {d : ℕ} (γ x y : Fin d → ℝ) (i j : Fin d) :
    HasDerivAt (fun t ↦ gaussianKernelDerivLeft γ x (Function.update y j t) i)
      (gaussianKernelMixedDeriv γ x y i j) (y j) := by
  have hlin : HasDerivAt (fun t ↦ -(γ i) ^ 2 * (x i - Function.update y j t i))
      (if i = j then (γ i) ^ 2 else 0) (y j) := by
    by_cases hij : i = j
    · subst hij
      have h1 : HasDerivAt (fun t : ℝ ↦ x i - t) (-1) (y i) :=
        ((hasDerivAt_const (y i) (x i)).sub (hasDerivAt_id (y i))).congr_deriv (by ring)
      have h2 := h1.const_mul (-(γ i) ^ 2)
      simpa [Function.update_self] using h2
    · have hconst : (fun t ↦ -(γ i) ^ 2 * (x i - Function.update y j t i)) =
          fun _ ↦ -(γ i) ^ 2 * (x i - y i) := by
        ext t; simp [Function.update_of_ne hij]
      rw [hconst, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      exact hasDerivAt_const (y j) _
  have hprod := hlin.mul (gaussianKernel_hasDerivAt_right γ x y j)
  have hval : Function.update y j (y j) = y := Function.update_eq_self j y
  convert hprod using 1
  · ext t; rfl
  · rw [hval, gaussianKernelMixedDeriv_def, gaussianKernelDerivRight_def]
    ring

/-- **Dimensionless-coordinate chain rule (`Eq_grad_xtil`)**: differentiating `k(x, y; γ)` with
respect to the scaled coordinate `x̃_i = γ_i x_i` multiplies `∂k/∂x_i` by `γ_i⁻¹`. -/
theorem gaussianKernel_hasDerivAt_scaled {d : ℕ} {γ : Fin d → ℝ} (x y : Fin d → ℝ) (i : Fin d)
    (hγ : γ i ≠ 0) :
    HasDerivAt (fun s ↦ gaussianKernel γ (Function.update x i (s / γ i)) y)
      (gaussianKernelDerivLeft γ x y i / γ i) (γ i * x i) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s / γ i) (γ i)⁻¹ (γ i * x i) := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (γ i * x i)).mul_const (γ i)⁻¹
  have hpt : γ i * x i / γ i = x i := by field_simp [hγ]
  have hcomp := (hpt ▸ gaussianKernel_hasDerivAt_left γ x y i).comp (γ i * x i) hlin
  simpa [Function.comp_def, div_eq_mul_inv] using hcomp

end GaussianKernel

/-! ### Kernel matrices, difference matrices, and diagonal preconditioning -/

section KernelMatrices

/-- Index type for a gradient-enhanced kernel matrix with `n_x` evaluation points in `ℝ^d`:
`Sum.inl a` indexes the function value at point `a`, and `Sum.inr (j, a)` indexes the
`j`-th partial derivative at point `a`. -/
abbrev GradIdx (n_x d : ℕ) : Type := Fin n_x ⊕ (Fin d × Fin n_x)

/-- The gradient-free Gaussian kernel matrix `K(X; γ)` (`Eq_matrix_K`). -/
noncomputable def gaussianKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    Matrix (Fin n_x) (Fin n_x) ℝ :=
  Matrix.of fun a b ↦ gaussianKernel γ (X a) (X b)

/-- Definitional expansion of `gaussianKernelMatrix`. -/
theorem gaussianKernelMatrix_def {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    gaussianKernelMatrix X γ = Matrix.of fun a b ↦ gaussianKernel γ (X a) (X b) := by
  rfl

/-- Entrywise evaluation of `gaussianKernelMatrix`. -/
@[simp, grind =]
theorem gaussianKernelMatrix_apply {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (a b : Fin n_x) : gaussianKernelMatrix X γ a b = gaussianKernel γ (X a) (X b) := by
  rfl

/-- `gaussianKernelMatrix` is symmetric. -/
theorem isSymm_gaussianKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (gaussianKernelMatrix X γ).IsSymm := by
  ext a b
  exact gaussianKernel_symm γ (X b) (X a)

/-- `gaussianKernelMatrix` is standardized (all diagonal entries equal `1`). -/
theorem isStandardized_gaussianKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (gaussianKernelMatrix X γ).IsStandardized := fun a ↦ gaussianKernel_self γ (X a)

/-- Trace of `gaussianKernelMatrix`: `tr(K) = n_x`. -/
@[simp, grind =]
theorem trace_gaussianKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (gaussianKernelMatrix X γ).trace = (n_x : ℝ) := by
  simp [Matrix.trace, Matrix.diag]

/-- The skew-symmetric coordinate difference matrix `R_j(X)` with `(a, b)` entry `X a j - X b j`
(`Eq_matR`). -/
def coordDiffMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (j : Fin d) :
    Matrix (Fin n_x) (Fin n_x) ℝ :=
  Matrix.of fun a b ↦ X a j - X b j

/-- Definitional expansion of `coordDiffMatrix`. -/
theorem coordDiffMatrix_def {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (j : Fin d) :
    coordDiffMatrix X j = Matrix.of fun a b ↦ X a j - X b j := by
  rfl

/-- Entrywise evaluation of `coordDiffMatrix`. -/
@[simp, grind =]
theorem coordDiffMatrix_apply {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (j : Fin d)
    (a b : Fin n_x) : coordDiffMatrix X j a b = X a j - X b j := by
  rfl

/-- Outer-product identity for `coordDiffMatrix` (`Eq_matR`):
`R_j(X) = x_{:j} 1ᵀ - 1 x_{:j}ᵀ`. -/
theorem coordDiffMatrix_eq_vecMulVec_sub {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (j : Fin d) :
    coordDiffMatrix X j =
      Matrix.vecMulVec (fun a ↦ X a j) (fun _ ↦ 1) -
        Matrix.vecMulVec (fun _ ↦ 1) (fun b ↦ X b j) := by
  ext a b
  simp [coordDiffMatrix_apply, Matrix.vecMulVec_apply]

/-- `coordDiffMatrix` is skew-symmetric: `(R_j)ᵀ = -R_j`. -/
theorem coordDiffMatrix_transpose {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (j : Fin d) :
    (coordDiffMatrix X j)ᵀ = -coordDiffMatrix X j := by
  ext a b
  simp [coordDiffMatrix_apply]

/-- Scaled evaluation coordinates `X̃ a j = γ j * X a j`. -/
def scaledPoints {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    Fin n_x → Fin d → ℝ :=
  fun a j ↦ γ j * X a j

/-- Definitional expansion of `scaledPoints`. -/
theorem scaledPoints_def {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    scaledPoints X γ = fun a j ↦ γ j * X a j := by
  rfl

/-- Coordinatewise evaluation of `scaledPoints`. -/
@[simp, grind =]
theorem scaledPoints_apply {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (a : Fin n_x) (j : Fin d) : scaledPoints X γ a j = γ j * X a j := by
  rfl

/-- The coordinate difference matrix of scaled points satisfies `R_j(X̃) = γ_j • R_j(X)`. -/
theorem coordDiffMatrix_scaledPoints {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (j : Fin d) : coordDiffMatrix (scaledPoints X γ) j = γ j • coordDiffMatrix X j := by
  ext a b
  simp only [coordDiffMatrix_apply, scaledPoints_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The gradient-enhanced Gaussian kernel matrix `K_∇(X; γ)` (`Eq_Kg_form`, `Eq_Kg`). -/
noncomputable def gradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ :=
  Matrix.of fun u v ↦
    match u, v with
    | Sum.inl a, Sum.inl b => gaussianKernel γ (X a) (X b)
    | Sum.inl a, Sum.inr (j, b) => gaussianKernelDerivRight γ (X a) (X b) j
    | Sum.inr (i, a), Sum.inl b => gaussianKernelDerivLeft γ (X a) (X b) i
    | Sum.inr (i, a), Sum.inr (j, b) => gaussianKernelMixedDeriv γ (X a) (X b) i j

/-- Definitional expansion of `gradKernelMatrix`. -/
theorem gradKernelMatrix_def {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    gradKernelMatrix X γ = Matrix.of fun u v ↦
      match u, v with
      | Sum.inl a, Sum.inl b => gaussianKernel γ (X a) (X b)
      | Sum.inl a, Sum.inr (j, b) => gaussianKernelDerivRight γ (X a) (X b) j
      | Sum.inr (i, a), Sum.inl b => gaussianKernelDerivLeft γ (X a) (X b) i
      | Sum.inr (i, a), Sum.inr (j, b) => gaussianKernelMixedDeriv γ (X a) (X b) i j := by
  rfl

@[simp, grind =]
theorem gradKernelMatrix_inl_inl {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (a b : Fin n_x) :
    gradKernelMatrix X γ (Sum.inl a) (Sum.inl b) = gaussianKernel γ (X a) (X b) := by
  rfl

@[simp, grind =]
theorem gradKernelMatrix_inl_inr {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (a b : Fin n_x) (j : Fin d) :
    gradKernelMatrix X γ (Sum.inl a) (Sum.inr (j, b)) =
      gaussianKernelDerivRight γ (X a) (X b) j := by
  rfl

@[simp, grind =]
theorem gradKernelMatrix_inr_inl {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (i : Fin d) (a b : Fin n_x) :
    gradKernelMatrix X γ (Sum.inr (i, a)) (Sum.inl b) =
      gaussianKernelDerivLeft γ (X a) (X b) i := by
  rfl

@[simp, grind =]
theorem gradKernelMatrix_inr_inr {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (i j : Fin d) (a b : Fin n_x) :
    gradKernelMatrix X γ (Sum.inr (i, a)) (Sum.inr (j, b)) =
      gaussianKernelMixedDeriv γ (X a) (X b) i j := by
  rfl

/-- Hadamard-product block formula for `gradKernelMatrix` (`Eq_Kg`). -/
theorem gradKernelMatrix_block_hadamard {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (∀ a b, gradKernelMatrix X γ (Sum.inl a) (Sum.inl b) = gaussianKernelMatrix X γ a b) ∧
    (∀ j a b, gradKernelMatrix X γ (Sum.inl a) (Sum.inr (j, b)) =
      (((γ j) ^ 2 • coordDiffMatrix X j) ⊙ gaussianKernelMatrix X γ) a b) ∧
    (∀ i a b, gradKernelMatrix X γ (Sum.inr (i, a)) (Sum.inl b) =
      ((-((γ i) ^ 2 • coordDiffMatrix X i)) ⊙ gaussianKernelMatrix X γ) a b) ∧
    (∀ i j a b, gradKernelMatrix X γ (Sum.inr (i, a)) (Sum.inr (j, b)) =
      (((if i = j then (γ i) ^ 2 • Matrix.of (fun _ _ : Fin n_x ↦ (1 : ℝ)) else 0) -
        ((γ i) ^ 2 * (γ j) ^ 2) • (coordDiffMatrix X i ⊙ coordDiffMatrix X j)) ⊙
        gaussianKernelMatrix X γ) a b) := by
  refine ⟨fun a b ↦ rfl, fun j a b ↦ ?_, fun i a b ↦ ?_, fun i j a b ↦ ?_⟩
  · simp only [gradKernelMatrix_inl_inr, gaussianKernelDerivRight_def, Matrix.hadamard_apply,
      Matrix.smul_apply, smul_eq_mul, coordDiffMatrix_apply, gaussianKernelMatrix_apply]
  · simp only [gradKernelMatrix_inr_inl, gaussianKernelDerivLeft_def, Matrix.hadamard_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, coordDiffMatrix_apply,
      gaussianKernelMatrix_apply]
    ring
  · by_cases hij : i = j
    · simp only [hij, ↓reduceIte, gradKernelMatrix_inr_inr, gaussianKernelMixedDeriv_def,
        Matrix.hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, coordDiffMatrix_apply, gaussianKernelMatrix_apply]
      ring
    · simp only [hij, ↓reduceIte, gradKernelMatrix_inr_inr, gaussianKernelMixedDeriv_def,
        Matrix.hadamard_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.zero_apply, smul_eq_mul, coordDiffMatrix_apply, gaussianKernelMatrix_apply]
      ring

/-- `gradKernelMatrix` is symmetric. -/
theorem isSymm_gradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (gradKernelMatrix X γ).IsSymm := by
  ext u v
  rcases u with a | ⟨i, a⟩ <;> rcases v with b | ⟨j, b⟩
  · exact gaussianKernel_symm γ (X b) (X a)
  · simp only [Matrix.transpose_apply, gradKernelMatrix_inr_inl, gradKernelMatrix_inl_inr,
      gaussianKernelDerivLeft_def, gaussianKernelDerivRight_def, gaussianKernel_symm γ (X b) (X a)]
    ring
  · simp only [Matrix.transpose_apply, gradKernelMatrix_inl_inr, gradKernelMatrix_inr_inl,
      gaussianKernelDerivLeft_def, gaussianKernelDerivRight_def, gaussianKernel_symm γ (X b) (X a)]
    ring
  · simp only [Matrix.transpose_apply, gradKernelMatrix_inr_inr, gaussianKernelMixedDeriv_def,
      gaussianKernel_symm γ (X b) (X a), eq_comm (a := j) (b := i)]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; ring
    · simp only [hij, ↓reduceIte]; ring

/-- Diagonal entries of `gradKernelMatrix` (`Eq_diag_Kg`): `1` on the first `n_x` entries and
`γ_i²` on the `i`-th gradient block. -/
theorem gradKernelMatrix_diag {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (u : GradIdx n_x d) :
    gradKernelMatrix X γ u u = match u with | Sum.inl _ => 1 | Sum.inr (i, _) => (γ i) ^ 2 := by
  rcases u with a | ⟨i, a⟩
  · simp [gaussianKernel_self]
  · simp [gaussianKernelMixedDeriv_def, gaussianKernel_self]

/-- Trace of `gradKernelMatrix` (`Eq_etaKg_w_trace`): `tr(K_∇) = n_x * (∑ j, γ_j² + 1)`. -/
theorem trace_gradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (gradKernelMatrix X γ).trace = (n_x : ℝ) * ((∑ j : Fin d, (γ j) ^ 2) + 1) := by
  rw [Matrix.trace, Fintype.sum_sum_type]
  simp only [Matrix.diag_apply, gradKernelMatrix_diag]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring

/-- The diagonal preconditioner matrix `P` (`Eq_Pmat`): diagonal entries `1` on the value block
and `γ_i` on the `i`-th gradient block. -/
def precondMatrix {n_x d : ℕ} (γ : Fin d → ℝ) : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ :=
  Matrix.diagonal fun u ↦ match u with | Sum.inl _ => 1 | Sum.inr (i, _) => γ i

/-- Definitional expansion of `precondMatrix`. -/
theorem precondMatrix_def {n_x d : ℕ} (γ : Fin d → ℝ) :
    precondMatrix (n_x := n_x) γ =
      Matrix.diagonal fun u ↦ match u with | Sum.inl _ => 1 | Sum.inr (i, _) => γ i := by
  rfl

/-- Diagonal entries of `precondMatrix` match `√(diag(K_∇))` when `γ ≥ 0` (`Eq_Pmat_gen`). -/
theorem precondMatrix_eq_sqrt_diag_gradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    {γ : Fin d → ℝ} (hγ : ∀ j, 0 ≤ γ j) :
    precondMatrix (n_x := n_x) γ =
      Matrix.diagonal fun u ↦ Real.sqrt (gradKernelMatrix X γ u u) := by
  rw [precondMatrix_def]
  congr 1
  ext u
  rcases u with a | ⟨i, a⟩
  · simp [gradKernelMatrix_diag]
  · simp only [gradKernelMatrix_diag]
    exact (Real.sqrt_sq (hγ i)).symm

/-- Inverse of `precondMatrix` when `∀ j, γ j ≠ 0`. -/
theorem precondMatrix_inv {n_x d : ℕ} {γ : Fin d → ℝ} (hγ : ∀ j, γ j ≠ 0) :
    (precondMatrix (n_x := n_x) γ)⁻¹ =
      Matrix.diagonal fun u ↦ match u with | Sum.inl _ => 1 | Sum.inr (i, _) => (γ i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [precondMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := GradIdx n_x d) (α := ℝ) using 1
  congr 1
  ext u
  rcases u with a | ⟨i, a⟩
  · simp
  · simp [mul_inv_cancel₀ (hγ i)]

/-- `precondMatrix` is invertible whenever `∀ j, γ j ≠ 0`. -/
theorem isUnit_precondMatrix {n_x d : ℕ} {γ : Fin d → ℝ} (hγ : ∀ j, γ j ≠ 0) :
    IsUnit (precondMatrix (n_x := n_x) γ) := by
  rw [Matrix.isUnit_iff_isUnit_det, precondMatrix_def, Matrix.det_diagonal]
  refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun u _ ↦ ?_)
  rcases u with a | ⟨i, a⟩
  · exact one_ne_zero
  · exact hγ i

/-- The preconditioned gradient-enhanced kernel matrix `K̃_∇(X; γ)` (`Eq_Kgtil`), equivalently
the unit-hyperparameter gradient-enhanced kernel matrix evaluated at the scaled points
`X̃ a j = γ j * X a j`. -/
noncomputable def precondGradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ :=
  gradKernelMatrix (scaledPoints X γ) (fun _ ↦ 1)

/-- Definitional expansion of `precondGradKernelMatrix`. -/
theorem precondGradKernelMatrix_def {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    precondGradKernelMatrix X γ = gradKernelMatrix (scaledPoints X γ) (fun _ ↦ 1) := by
  rfl

private lemma gaussianKernel_unit_scaledPoints {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) (a b : Fin n_x) :
    gaussianKernel (fun _ ↦ 1) (scaledPoints X γ a) (scaledPoints X γ b) =
      gaussianKernel γ (X a) (X b) := by
  rw [gaussianKernel_eq_unit_scaled]
  simp only [gaussianKernel_def, scaledPoints_apply, one_pow, one_mul]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp, grind =]
theorem precondGradKernelMatrix_inl_inl {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (a b : Fin n_x) :
    precondGradKernelMatrix X γ (Sum.inl a) (Sum.inl b) = gaussianKernel γ (X a) (X b) := by
  rw [precondGradKernelMatrix_def, gradKernelMatrix_inl_inl, gaussianKernel_unit_scaledPoints]

@[simp, grind =]
theorem precondGradKernelMatrix_inl_inr {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (a b : Fin n_x) (j : Fin d) :
    precondGradKernelMatrix X γ (Sum.inl a) (Sum.inr (j, b)) =
      (scaledPoints X γ a j - scaledPoints X γ b j) * gaussianKernel γ (X a) (X b) := by
  rw [precondGradKernelMatrix_def, gradKernelMatrix_inl_inr, gaussianKernelDerivRight_def,
    one_pow, one_mul, gaussianKernel_unit_scaledPoints]

@[simp, grind =]
theorem precondGradKernelMatrix_inr_inl {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (i : Fin d) (a b : Fin n_x) :
    precondGradKernelMatrix X γ (Sum.inr (i, a)) (Sum.inl b) =
      -(scaledPoints X γ a i - scaledPoints X γ b i) * gaussianKernel γ (X a) (X b) := by
  rw [precondGradKernelMatrix_def, gradKernelMatrix_inr_inl, gaussianKernelDerivLeft_def,
    one_pow, neg_mul, one_mul, gaussianKernel_unit_scaledPoints]

@[simp, grind =]
theorem precondGradKernelMatrix_inr_inr {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (i j : Fin d) (a b : Fin n_x) :
    precondGradKernelMatrix X γ (Sum.inr (i, a)) (Sum.inr (j, b)) =
      ((if i = j then (1 : ℝ) else 0) -
        (scaledPoints X γ a i - scaledPoints X γ b i) *
        (scaledPoints X γ a j - scaledPoints X γ b j)) *
      gaussianKernel γ (X a) (X b) := by
  rw [precondGradKernelMatrix_def, gradKernelMatrix_inr_inr, gaussianKernelMixedDeriv_def,
    gaussianKernel_unit_scaledPoints]
  simp only [one_pow, mul_one, one_mul]

/-- Hadamard-product block formula for `precondGradKernelMatrix` (`Eq_Kgtil`): blocks `K`,
`R̃_j ⊙ K`, `-R̃_i ⊙ K`, and `((δ_{ij} 1̄ - R̃_i ⊙ R̃_j) ⊙ K)` where `R̃_j = R_j(X̃)`. -/
theorem precondGradKernelMatrix_block_hadamard {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) :
    let Rtil := fun j ↦ coordDiffMatrix (scaledPoints X γ) j
    let K := gaussianKernelMatrix X γ
    (∀ a b, precondGradKernelMatrix X γ (Sum.inl a) (Sum.inl b) = K a b) ∧
    (∀ j a b, precondGradKernelMatrix X γ (Sum.inl a) (Sum.inr (j, b)) = (Rtil j ⊙ K) a b) ∧
    (∀ i a b, precondGradKernelMatrix X γ (Sum.inr (i, a)) (Sum.inl b) = ((-Rtil i) ⊙ K) a b) ∧
    (∀ i j a b, precondGradKernelMatrix X γ (Sum.inr (i, a)) (Sum.inr (j, b)) =
      (((if i = j then Matrix.of (fun _ _ : Fin n_x ↦ (1 : ℝ)) else 0) -
        (Rtil i ⊙ Rtil j)) ⊙ K) a b) := by
  intro Rtil K
  refine ⟨fun a b ↦ precondGradKernelMatrix_inl_inl X γ a b, fun j a b ↦ ?_, fun i a b ↦ ?_,
    fun i j a b ↦ ?_⟩
  · simp [Rtil, K, Matrix.hadamard_apply]
  · simp [Rtil, K, Matrix.hadamard_apply]
  · by_cases hij : i = j <;> simp [hij, Rtil, K, Matrix.hadamard_apply]

/-- **Preconditioning identity (`Eq_Kgtil`)**: for any `γ` with `∀ j, γ j ≠ 0`,
`P⁻¹ * K_∇ * P⁻¹ = K̃_∇`. -/
theorem precond_conj_gradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) {γ : Fin d → ℝ}
    (hγ : ∀ j, γ j ≠ 0) :
    (precondMatrix (n_x := n_x) γ)⁻¹ * gradKernelMatrix X γ * (precondMatrix (n_x := n_x) γ)⁻¹ =
      precondGradKernelMatrix X γ := by
  rw [precondMatrix_inv hγ]
  ext u v
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rcases u with a | ⟨i, a⟩ <;> rcases v with b | ⟨j, b⟩
  · simp
  · simp only [gradKernelMatrix_inl_inr, precondGradKernelMatrix_inl_inr,
      gaussianKernelDerivRight_def, scaledPoints_apply]
    have hj := hγ j
    field_simp
  · simp only [gradKernelMatrix_inr_inl, precondGradKernelMatrix_inr_inl,
      gaussianKernelDerivLeft_def, scaledPoints_apply]
    have hi := hγ i
    field_simp
  · simp only [gradKernelMatrix_inr_inr, precondGradKernelMatrix_inr_inr,
      gaussianKernelMixedDeriv_def, scaledPoints_apply]
    have hi := hγ i
    have hj := hγ j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      field_simp
    · simp only [hij, ↓reduceIte, zero_sub]
      field_simp

/-- Inverse relation: `K_∇ = P * K̃_∇ * P` holds unconditionally for all `γ : Fin d → ℝ`. -/
theorem gradKernelMatrix_eq_precond_mul {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    gradKernelMatrix X γ =
      precondMatrix (n_x := n_x) γ * precondGradKernelMatrix X γ *
        precondMatrix (n_x := n_x) γ := by
  ext u v
  simp only [precondMatrix_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rcases u with a | ⟨i, a⟩ <;> rcases v with b | ⟨j, b⟩
  · simp
  · simp only [gradKernelMatrix_inl_inr, precondGradKernelMatrix_inl_inr,
      gaussianKernelDerivRight_def, scaledPoints_apply]
    ring
  · simp only [gradKernelMatrix_inr_inl, precondGradKernelMatrix_inr_inl,
      gaussianKernelDerivLeft_def, scaledPoints_apply]
    ring
  · simp only [gradKernelMatrix_inr_inr, precondGradKernelMatrix_inr_inr,
      gaussianKernelMixedDeriv_def, scaledPoints_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; ring
    · simp only [hij, ↓reduceIte]; ring

/-- `precondGradKernelMatrix` is symmetric. -/
theorem isSymm_precondGradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (precondGradKernelMatrix X γ).IsSymm :=
  isSymm_gradKernelMatrix (scaledPoints X γ) (fun _ ↦ 1)

/-- `precondGradKernelMatrix` is standardized (all diagonal entries equal `1`). -/
theorem isStandardized_precondGradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) : (precondGradKernelMatrix X γ).IsStandardized := by
  intro u
  rw [precondGradKernelMatrix_def, gradKernelMatrix_diag]
  rcases u with a | ⟨i, a⟩ <;> simp

/-- Trace of `precondGradKernelMatrix` (`Eq_req_etaKgtil_w_trace`):
`tr(K̃_∇) = n_x * (d + 1)`. -/
@[simp, grind =]
theorem trace_precondGradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (precondGradKernelMatrix X γ).trace = (n_x : ℝ) * ((d : ℝ) + 1) := by
  rw [precondGradKernelMatrix_def, trace_gradKernelMatrix]
  simp

/-- Regularized gradient-free covariance matrix `Σ(X; γ, η_K) = σ_K² (K + η_K I)`. -/
noncomputable def regCovMatrix {n_x d : ℕ} (σ_K : ℝ) (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (η_K : ℝ) : Matrix (Fin n_x) (Fin n_x) ℝ :=
  σ_K ^ 2 • (gaussianKernelMatrix X γ + η_K • (1 : Matrix (Fin n_x) (Fin n_x) ℝ))

/-- Definitional expansion of `regCovMatrix`. -/
theorem regCovMatrix_def {n_x d : ℕ} (σ_K : ℝ) (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (η_K : ℝ) :
    regCovMatrix σ_K X γ η_K =
      σ_K ^ 2 • (gaussianKernelMatrix X γ + η_K • (1 : Matrix (Fin n_x) (Fin n_x) ℝ)) := by
  rfl

/-- Regularized gradient-enhanced covariance matrix
`Σ_∇(X; γ, η_{K_∇}) = σ_K² (K_∇ + η_{K_∇} I)` (`Eq_grad_cov_mat`). -/
noncomputable def gradCovMatrix {n_x d : ℕ} (σ_K : ℝ) (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (η_Kg : ℝ) : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ :=
  σ_K ^ 2 • (gradKernelMatrix X γ + η_Kg • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ))

/-- Definitional expansion of `gradCovMatrix`. -/
theorem gradCovMatrix_def {n_x d : ℕ} (σ_K : ℝ) (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (η_Kg : ℝ) :
    gradCovMatrix σ_K X γ η_Kg =
      σ_K ^ 2 • (gradKernelMatrix X γ + η_Kg • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)) := by
  rfl

/-- Regularized preconditioned gradient-enhanced covariance matrix
`Σ̃_∇(X; γ, η_{K̃_∇}) = σ_K² (K̃_∇ + η_{K̃_∇} I)`. -/
noncomputable def precondGradCovMatrix {n_x d : ℕ} (σ_K : ℝ) (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) (η_Kgtil : ℝ) : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ :=
  σ_K ^ 2 •
    (precondGradKernelMatrix X γ + η_Kgtil • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ))

/-- Definitional expansion of `precondGradCovMatrix`. -/
theorem precondGradCovMatrix_def {n_x d : ℕ} (σ_K : ℝ) (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (η_Kgtil : ℝ) :
    precondGradCovMatrix σ_K X γ η_Kgtil =
      σ_K ^ 2 •
        (precondGradKernelMatrix X γ +
          η_Kgtil • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)) := by
  rfl

/-- Repaired normalization identity for the unregularized gradient-enhanced covariance matrix
(`Sections/paper_core.tex`, l. 229–231): `(σ_K • P)⁻¹ * (σ_K² • K_∇) * (σ_K • P)⁻¹ = K̃_∇`. -/
theorem gradCovMatrix_precond_identity {n_x d : ℕ} {σ_K : ℝ} (hσ : σ_K ≠ 0)
    (X : Fin n_x → Fin d → ℝ) {γ : Fin d → ℝ} (hγ : ∀ j, γ j ≠ 0) :
    (σ_K • precondMatrix (n_x := n_x) γ)⁻¹ * gradCovMatrix σ_K X γ 0 *
        (σ_K • precondMatrix (n_x := n_x) γ)⁻¹ =
      precondGradKernelMatrix X γ := by
  have hP := isUnit_precondMatrix (n_x := n_x) hγ
  have hinv : (σ_K • precondMatrix (n_x := n_x) γ)⁻¹ =
      σ_K⁻¹ • (precondMatrix (n_x := n_x) γ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hσ, one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)]
  rw [hinv, gradCovMatrix_def, zero_smul, add_zero]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsc : σ_K⁻¹ * (σ_K ^ 2 * σ_K⁻¹) = 1 := by field_simp
  rw [hsc, one_smul, precond_conj_gradKernelMatrix X hγ]

end KernelMatrices

end Papers.arxiv_2307_05855
