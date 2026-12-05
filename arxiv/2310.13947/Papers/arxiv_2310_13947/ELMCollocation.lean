module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi'an Li, Jinran Wu, Yujia Huang, Zhe Ding,
   Xin Tai, Liang Liu, You-Gan Wang, "Augmented physics informed extreme learning machine to
   solve the biharmonic equations via Fourier expansions", arXiv:2310.13947,
   https://arxiv.org/abs/2310.13947. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_13947/README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2310_13947.Activations
public import Papers.arxiv_2310_13947.Biharmonic

/-!
# Physics-Informed Extreme Learning Machine (PIELM) Collocation Systems and Solvers

This module formalizes the vector-valued ELM mapping, interior and boundary collocation residuals,
block collocation matrices for Dirichlet and Navier biharmonic boundary value problems, and the
three linear solver regimes (square invertible, full-column-rank Moore–Penrose pseudoinverse, and
Tikhonov ridge regularization) from Sections 2 and 3.1 of Xi'an Li et al.,
*Augmented physics informed extreme learning machine to solve the biharmonic equations via Fourier
expansions* (`arXiv:2310.13947`).

## Main declarations

In `Papers.arxiv_2310_13947`:

- **Vector-valued ELM mapping**: `elmMap`, `elmMap_def`, `elmMap_apply`,
  `elmMap_zero_eq_slfnEval`.
- **PIELM collocation residuals**: `interiorResidual`, `dirichletValueResidual`,
  `dirichletNormalResidual`, `navierLaplacianResidual`, and `not_dirichletValueResidual_eq_sub_h`
  (documenting the typographical `- h(x_B^p)` instead of `- g(x_B^p)` in the Dirichlet value
  residual display).
- **PIELM collocation block matrices**: `pielmDiagFourthBlock`, `pielmMixedFourthBlock`,
  `pielmInteriorBlock`, `pielmInteriorBlock_apply`,
  `pielmInteriorBlock_eq_biharmonic_ridgeAtom`,
  `pielmInteriorBlock_mulVec_eq_biharmonic_slfnEval`, `pielmBoundaryValueBlock`,
  `pielmPartialDirBlock`, `pielmBoundaryNormalBlock`,
  `pielmBoundaryNormalBlock_mulVec_eq_normalDeriv_slfnEval`, `pielmBoundaryLaplacianBlock`,
  `pielmBoundaryLaplacianBlock_mulVec_eq_laplacian_slfnEval`, `pielmDirichletMatrix`,
  `pielmDirichletRhs`, `pielmNavierMatrix`, `pielmNavierRhs`,
  `pielmDirichletMatrix_mulVec_eq_iff`, and `pielmNavierMatrix_mulVec_eq_iff`.
- **Linear solver regimes**: `pielm_square_solve_unique`, `pielmPseudoInverse`,
  `isUnit_transpose_mul_self_of_injective`, `pielmPseudoInverse_mul_self`,
  `pielmPseudoInverse_isLeastSquaresSol`, `pielmPseudoInverse_unique_leastSquares`,
  `pielmTikhonovSolve`, `pielmTikhonovSolve_isLeast_objective`,
  `pielmTikhonovSolve_unique_minimizer`, and `not_tikhonov_without_transpose` (documenting the
  missing matrix transpose on `H` in the printed Tikhonov normal-equation formula).
- **2D FPIELM collocation witness**: `fpielmWitnessWeights`, `fpielmWitnessInteriorPts`,
  `fpielmWitnessBoundaryPts`, `fpielmWitnessNormals`, `fpielmWitnessMatrix`,
  `fpielmWitness_isUnit_transpose_mul_self`, and `fpielmWitness_exact_dirichlet_collocation`.

## Source correspondence

From `FELM2Biharmonic.tex`:

- §2 (`\label{form2elm}`, eq. `(4)`): `elmMap`, `elmMap_zero_eq_slfnEval`.
- §3.1 (`\label{residual}`, eqs. `(8)`–`(9)`): `interiorResidual`, `dirichletValueResidual`,
  `dirichletNormalResidual`, `navierLaplacianResidual`, `not_dirichletValueResidual_eq_sub_h`.
- §3.1 (`\label{opt2linear_sys}`, eq. `(10)`): `pielmDiagFourthBlock`, `pielmMixedFourthBlock`,
  `pielmInteriorBlock`, `pielmBoundaryValueBlock`, `pielmPartialDirBlock`,
  `pielmBoundaryNormalBlock`, `pielmBoundaryLaplacianBlock`, `pielmDirichletMatrix`,
  `pielmNavierMatrix`, `pielmDirichletMatrix_mulVec_eq_iff`, `pielmNavierMatrix_mulVec_eq_iff`.
- §3.1 (eqs. `(11)`–`(13)`): `pielm_square_solve_unique`, `pielmPseudoInverse`,
  `pielmPseudoInverse_isLeastSquaresSol`, `pielmTikhonovSolve`,
  `pielmTikhonovSolve_isLeast_objective`, `not_tikhonov_without_transpose`.
-/

@[expose] public section

open InnerProductSpace Laplacian PaperLib.Analysis
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2310_13947

/-! ### 1. Vector-Valued Extreme Learning Machine Mapping -/

section VectorELM

/-- Vector-valued single-hidden-layer extreme learning machine (ELM) mapping
`ℓ : ℝ^d → ℝ^k` with `n` hidden units, weights `W : Fin n → ℝ^d`, biases `b : Fin n → ℝ`,
output weight matrix `β : Matrix (Fin k) (Fin n) ℝ`, and activation `σ : ℝ → ℝ`:
`(elmMap σ W b β x) m = ∑ i : Fin n, β m i * σ (⟪W i, x⟫_ℝ + b i)`. -/
noncomputable def elmMap (σ : ℝ → ℝ) {d n k : ℕ}
    (W : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (β : Matrix (Fin k) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin k → ℝ :=
  fun m ↦ ∑ i : Fin n, β m i * σ (⟪W i, x⟫_ℝ + b i)

/-- Definitional unfolding of `elmMap`. -/
theorem elmMap_def (σ : ℝ → ℝ) {d n k : ℕ}
    (W : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (β : Matrix (Fin k) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    elmMap σ W b β x = fun m ↦ ∑ i : Fin n, β m i * σ (⟪W i, x⟫_ℝ + b i) := rfl

/-- Coordinate evaluation of `elmMap`. -/
@[simp, grind =]
theorem elmMap_apply (σ : ℝ → ℝ) {d n k : ℕ}
    (W : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (β : Matrix (Fin k) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin d)) (m : Fin k) :
    elmMap σ W b β x m = ∑ i : Fin n, β m i * σ (⟪W i, x⟫_ℝ + b i) := rfl

/-- When `k = 1` with single-row output weight matrix `Matrix.of fun _ j ↦ β j`, the zeroth
output coordinate of `elmMap` coincides with the scalar SLFN evaluation `slfnEval`. -/
theorem elmMap_zero_eq_slfnEval (σ : ℝ → ℝ) {d n : ℕ}
    (W : Fin n → EuclideanSpace ℝ (Fin d)) (b β : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (elmMap σ W b (Matrix.of fun (_ : Fin 1) j ↦ β j) x) 0 = slfnEval σ W b β x := rfl

end VectorELM

/-! ### 2. PIELM Collocation Residuals -/

section CollocationResiduals

variable {d N : ℕ}

/-- Interior biharmonic collocation residual `Δ² u(x) - f(x)` for the SLFN ansatz
`u = slfnEval σ W b β`. -/
noncomputable def interiorResidual (σ : ℝ → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  PDE.biharmonic (slfnEval σ W b β) x - f x

/-- Definitional unfolding of `interiorResidual`. -/
theorem interiorResidual_def (σ : ℝ → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    interiorResidual σ W b β f x = PDE.biharmonic (slfnEval σ W b β) x - f x := rfl

/-- Pointwise evaluation of `interiorResidual`. -/
@[simp, grind =]
theorem interiorResidual_apply (σ : ℝ → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    interiorResidual σ W b β f x = PDE.biharmonic (slfnEval σ W b β) x - f x := rfl

/-- Vanishing of `interiorResidual` is equivalent to `Δ² u(x) = f(x)`. -/
theorem interiorResidual_eq_zero_iff (σ : ℝ → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    interiorResidual σ W b β f x = 0 ↔ PDE.biharmonic (slfnEval σ W b β) x = f x :=
  sub_eq_zero

/-- Dirichlet boundary value collocation residual `u(x) - g(x)` for the SLFN ansatz
`u = slfnEval σ W b β`. -/
noncomputable def dirichletValueResidual (σ : ℝ → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  slfnEval σ W b β x - g x

/-- Definitional unfolding of `dirichletValueResidual`. -/
theorem dirichletValueResidual_def (σ : ℝ → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirichletValueResidual σ W b β g x = slfnEval σ W b β x - g x := rfl

/-- Pointwise evaluation of `dirichletValueResidual`. -/
@[simp, grind =]
theorem dirichletValueResidual_apply (σ : ℝ → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirichletValueResidual σ W b β g x = slfnEval σ W b β x - g x := rfl

/-- Vanishing of `dirichletValueResidual` is equivalent to `u(x) = g(x)`. -/
theorem dirichletValueResidual_eq_zero_iff (σ : ℝ → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirichletValueResidual σ W b β g x = 0 ↔ slfnEval σ W b β x = g x :=
  sub_eq_zero

/-- Dirichlet outward normal derivative collocation residual `∂u / ∂n(x) - h(x)` for the SLFN
ansatz `u = slfnEval σ W b β`. -/
noncomputable def dirichletNormalResidual (σ : ℝ → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  normalDeriv (slfnEval σ W b β) n x - h x

/-- Definitional unfolding of `dirichletNormalResidual`. -/
theorem dirichletNormalResidual_def (σ : ℝ → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirichletNormalResidual σ W b β n h x = normalDeriv (slfnEval σ W b β) n x - h x := rfl

/-- Pointwise evaluation of `dirichletNormalResidual`. -/
@[simp, grind =]
theorem dirichletNormalResidual_apply (σ : ℝ → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirichletNormalResidual σ W b β n h x = normalDeriv (slfnEval σ W b β) n x - h x := rfl

/-- Vanishing of `dirichletNormalResidual` is equivalent to `∂u / ∂n(x) = h(x)`. -/
theorem dirichletNormalResidual_eq_zero_iff (σ : ℝ → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirichletNormalResidual σ W b β n h x = 0 ↔
      normalDeriv (slfnEval σ W b β) n x = h x :=
  sub_eq_zero

/-- Navier boundary Laplacian collocation residual `Δ u(x) - k(x)` for the SLFN ansatz
`u = slfnEval σ W b β`. -/
noncomputable def navierLaplacianResidual (σ : ℝ → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Δ (slfnEval σ W b β) x - k x

/-- Definitional unfolding of `navierLaplacianResidual`. -/
theorem navierLaplacianResidual_def (σ : ℝ → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    navierLaplacianResidual σ W b β k x = Δ (slfnEval σ W b β) x - k x := rfl

/-- Pointwise evaluation of `navierLaplacianResidual`. -/
@[simp, grind =]
theorem navierLaplacianResidual_apply (σ : ℝ → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    navierLaplacianResidual σ W b β k x = Δ (slfnEval σ W b β) x - k x := rfl

/-- Vanishing of `navierLaplacianResidual` is equivalent to `Δ u(x) = k(x)`. -/
theorem navierLaplacianResidual_eq_zero_iff (σ : ℝ → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    navierLaplacianResidual σ W b β k x = 0 ↔ Δ (slfnEval σ W b β) x = k x :=
  sub_eq_zero

/-- Whenever `g x ≠ h x`, the true Dirichlet value residual `dirichletValueResidual σ W b β g x`
differs from the misprinted expression `slfnEval σ W b β x - h x`. -/
theorem not_dirichletValueResidual_eq_sub_h (σ : ℝ → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    {g h : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hgh : g x ≠ h x) :
    dirichletValueResidual σ W b β g x ≠ slfnEval σ W b β x - h x := by
  simp only [dirichletValueResidual_apply, ne_eq, sub_right_inj]
  exact hgh

end CollocationResiduals

/-! ### 3. PIELM Collocation Block Matrices and Linear System Equivalence -/

section CollocationBlocks

/-- Pure fourth-order diagonal interior block `H_B : Matrix (Fin Q) (Fin N) ℝ` with entries
`σ''''(⟪W j, xI q⟫ + b j) * ∑ i : Fin d, (W j i) ^ 4`. -/
noncomputable def pielmDiagFourthBlock (σ : ℝ → ℝ) {d N Q : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) : Matrix (Fin Q) (Fin N) ℝ :=
  Matrix.of fun q j ↦
    iteratedDeriv 4 σ (⟪W j, xI q⟫_ℝ + b j) * ∑ i : Fin d, (W j i) ^ 4

/-- Definitional unfolding of `pielmDiagFourthBlock`. -/
theorem pielmDiagFourthBlock_def (σ : ℝ → ℝ) {d N Q : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) :
    pielmDiagFourthBlock σ W b xI =
      Matrix.of fun q j ↦
        iteratedDeriv 4 σ (⟪W j, xI q⟫_ℝ + b j) * ∑ i : Fin d, (W j i) ^ 4 := rfl

/-- Entry evaluation of `pielmDiagFourthBlock`. -/
@[simp, grind =]
theorem pielmDiagFourthBlock_apply (σ : ℝ → ℝ) {d N Q : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) (q : Fin Q) (j : Fin N) :
    pielmDiagFourthBlock σ W b xI q j =
      iteratedDeriv 4 σ (⟪W j, xI q⟫_ℝ + b j) * ∑ i : Fin d, (W j i) ^ 4 := rfl

/-- Mixed fourth-order interior block `H_{ij} : Matrix (Fin Q) (Fin N) ℝ` with entries
`σ''''(⟪W m, xI q⟫ + b m) * ((W m j) ^ 2 * (W m i) ^ 2)`. -/
noncomputable def pielmMixedFourthBlock (σ : ℝ → ℝ) {d N Q : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) (i j : Fin d) : Matrix (Fin Q) (Fin N) ℝ :=
  Matrix.of fun q m ↦
    iteratedDeriv 4 σ (⟪W m, xI q⟫_ℝ + b m) * ((W m j) ^ 2 * (W m i) ^ 2)

/-- Definitional unfolding of `pielmMixedFourthBlock`. -/
theorem pielmMixedFourthBlock_def (σ : ℝ → ℝ) {d N Q : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    pielmMixedFourthBlock σ W b xI i j =
      Matrix.of fun q m ↦
        iteratedDeriv 4 σ (⟪W m, xI q⟫_ℝ + b m) * ((W m j) ^ 2 * (W m i) ^ 2) := rfl

/-- Entry evaluation of `pielmMixedFourthBlock`. -/
@[simp, grind =]
theorem pielmMixedFourthBlock_apply (σ : ℝ → ℝ) {d N Q : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) (i j : Fin d) (q : Fin Q) (m : Fin N) :
    pielmMixedFourthBlock σ W b xI i j q m =
      iteratedDeriv 4 σ (⟪W m, xI q⟫_ℝ + b m) * ((W m j) ^ 2 * (W m i) ^ 2) := rfl

/-- Interior biharmonic collocation block
`H_f = H_B + ∑ i, ∑ j ≠ i, H_{ij} : Matrix (Fin Q) (Fin N) ℝ`. -/
noncomputable def pielmInteriorBlock (σ : ℝ → ℝ) {d N Q : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) : Matrix (Fin Q) (Fin N) ℝ :=
  pielmDiagFourthBlock σ W b xI +
    ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (· ≠ i), pielmMixedFourthBlock σ W b xI i j

/-- Definitional unfolding of `pielmInteriorBlock`. -/
theorem pielmInteriorBlock_def (σ : ℝ → ℝ) {d N Q : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) :
    pielmInteriorBlock σ W b xI =
      pielmDiagFourthBlock σ W b xI +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (· ≠ i), pielmMixedFourthBlock σ W b xI i j := rfl

/-- Closed-form entry identity for `pielmInteriorBlock`:
`pielmInteriorBlock σ W b xI q m = (∑ i, (W m i) ^ 2) ^ 2 * σ''''(⟪W m, xI q⟫ + b m)`. -/
@[simp, grind =]
theorem pielmInteriorBlock_apply (σ : ℝ → ℝ) {d N Q : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) (q : Fin Q) (m : Fin N) :
    pielmInteriorBlock σ W b xI q m =
      (∑ i : Fin d, (W m i) ^ 2) ^ 2 * iteratedDeriv 4 σ (⟪W m, xI q⟫_ℝ + b m) := by
  have hsplit : (∑ i : Fin d, (W m i) ^ 2) ^ 2 =
      (∑ i : Fin d, (W m i) ^ 4) +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (· ≠ i), (W m j) ^ 2 * (W m i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.filter_ne']
    have hdiag : (W m i) ^ 2 * (W m i) ^ 2 = (W m i) ^ 4 := by ring
    rw [hdiag]
    refine congrArg ((W m i) ^ 4 + ·) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  have hsum : pielmInteriorBlock σ W b xI q m =
      ((∑ i : Fin d, (W m i) ^ 4) +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (· ≠ i), (W m j) ^ 2 * (W m i) ^ 2) *
        iteratedDeriv 4 σ (⟪W m, xI q⟫_ℝ + b m) := by
    simp only [pielmInteriorBlock, Matrix.add_apply, Matrix.sum_apply, pielmDiagFourthBlock_apply,
      pielmMixedFourthBlock_apply, ← Finset.mul_sum, ← mul_add]
    exact mul_comm _ _
  rw [hsum, ← hsplit]

/-- Each `(q, m)` entry of `pielmInteriorBlock` equals the biharmonic operator `Δ²` applied to
the `m`-th ridge atom at `xI q`. -/
theorem pielmInteriorBlock_eq_biharmonic_ridgeAtom {σ : ℝ → ℝ} (hσ : ContDiff ℝ 4 σ)
    {d N Q : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) (q : Fin Q) (m : Fin N) :
    pielmInteriorBlock σ W b xI q m =
      PDE.biharmonic (fun y ↦ σ (⟪W m, y⟫_ℝ + b m)) (xI q) := by
  rw [pielmInteriorBlock_apply, biharmonic_ridgeAtom hσ.contDiffAt]

/-- Multiplying `pielmInteriorBlock` by the output weight vector `β` evaluates `Δ² (slfnEval)`
at every interior collocation point `xI q`. -/
theorem pielmInteriorBlock_mulVec_eq_biharmonic_slfnEval {σ : ℝ → ℝ} (hσ : ContDiff ℝ 4 σ)
    {d N Q : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) (q : Fin Q) :
    (pielmInteriorBlock σ W b xI *ᵥ β) q =
      PDE.biharmonic (slfnEval σ W b β) (xI q) := by
  simp only [Matrix.mulVec, dotProduct, pielmInteriorBlock_eq_biharmonic_ridgeAtom hσ]
  change ∑ m : Fin N, PDE.biharmonic (fun y ↦ σ (⟪W m, y⟫_ℝ + b m)) (xI q) * β m =
    PDE.biharmonic (fun y ↦ ∑ m : Fin N, β m * σ (⟪W m, y⟫_ℝ + b m)) (xI q)
  rw [biharmonic_linearComb_at Finset.univ β
    fun m _ ↦ contDiffAt_ridgeAtom hσ.contDiffAt]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- Dirichlet boundary value collocation block `H_g : Matrix (Fin P) (Fin N) ℝ` with entries
`σ (⟪W m, xB p⟫ + b m)`. -/
noncomputable def pielmBoundaryValueBlock (σ : ℝ → ℝ) {d N P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xB : Fin P → EuclideanSpace ℝ (Fin d)) : Matrix (Fin P) (Fin N) ℝ :=
  Matrix.of fun p m ↦ σ (⟪W m, xB p⟫_ℝ + b m)

/-- Definitional unfolding of `pielmBoundaryValueBlock`. -/
theorem pielmBoundaryValueBlock_def (σ : ℝ → ℝ) {d N P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xB : Fin P → EuclideanSpace ℝ (Fin d)) :
    pielmBoundaryValueBlock σ W b xB =
      Matrix.of fun p m ↦ σ (⟪W m, xB p⟫_ℝ + b m) := rfl

/-- Entry evaluation of `pielmBoundaryValueBlock`. -/
@[simp, grind =]
theorem pielmBoundaryValueBlock_apply (σ : ℝ → ℝ) {d N P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xB : Fin P → EuclideanSpace ℝ (Fin d)) (p : Fin P) (m : Fin N) :
    pielmBoundaryValueBlock σ W b xB p m = σ (⟪W m, xB p⟫_ℝ + b m) := rfl

/-- Multiplying `pielmBoundaryValueBlock` by `β` evaluates `slfnEval σ W b β` at every boundary
collocation point `xB p`. -/
theorem pielmBoundaryValueBlock_mulVec_eq_slfnEval (σ : ℝ → ℝ) {d N P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (xB : Fin P → EuclideanSpace ℝ (Fin d)) (p : Fin P) :
    (pielmBoundaryValueBlock σ W b xB *ᵥ β) p = slfnEval σ W b β (xB p) := by
  simp only [Matrix.mulVec, dotProduct, pielmBoundaryValueBlock_apply, slfnEval_apply]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- Coordinate partial derivative boundary block `H_i : Matrix (Fin P) (Fin N) ℝ` with entries
`σ'(⟪W m, xB p⟫ + b m) * W m i`. -/
noncomputable def pielmPartialDirBlock (σ : ℝ → ℝ) {d N P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xB : Fin P → EuclideanSpace ℝ (Fin d)) (i : Fin d) : Matrix (Fin P) (Fin N) ℝ :=
  Matrix.of fun p m ↦ deriv σ (⟪W m, xB p⟫_ℝ + b m) * W m i

/-- Definitional unfolding of `pielmPartialDirBlock`. -/
theorem pielmPartialDirBlock_def (σ : ℝ → ℝ) {d N P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xB : Fin P → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    pielmPartialDirBlock σ W b xB i =
      Matrix.of fun p m ↦ deriv σ (⟪W m, xB p⟫_ℝ + b m) * W m i := rfl

/-- Entry evaluation of `pielmPartialDirBlock`. -/
@[simp, grind =]
theorem pielmPartialDirBlock_apply (σ : ℝ → ℝ) {d N P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xB : Fin P → EuclideanSpace ℝ (Fin d)) (i : Fin d) (p : Fin P) (m : Fin N) :
    pielmPartialDirBlock σ W b xB i p m = deriv σ (⟪W m, xB p⟫_ℝ + b m) * W m i := rfl

/-- Outward normal derivative boundary block `H_h = ∑ i, H_i * n_i : Matrix (Fin P) (Fin N) ℝ`. -/
noncomputable def pielmBoundaryNormalBlock (σ : ℝ → ℝ) {d N P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xB : Fin P → EuclideanSpace ℝ (Fin d))
    (nB : Fin P → EuclideanSpace ℝ (Fin d)) : Matrix (Fin P) (Fin N) ℝ :=
  Matrix.of fun p m ↦ ∑ i : Fin d, pielmPartialDirBlock σ W b xB i p m * nB p i

/-- Definitional unfolding of `pielmBoundaryNormalBlock`. -/
theorem pielmBoundaryNormalBlock_def (σ : ℝ → ℝ) {d N P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xB : Fin P → EuclideanSpace ℝ (Fin d))
    (nB : Fin P → EuclideanSpace ℝ (Fin d)) :
    pielmBoundaryNormalBlock σ W b xB nB =
      Matrix.of fun p m ↦ ∑ i : Fin d, pielmPartialDirBlock σ W b xB i p m * nB p i := rfl

/-- Entry evaluation of `pielmBoundaryNormalBlock`. -/
@[simp, grind =]
theorem pielmBoundaryNormalBlock_apply (σ : ℝ → ℝ) {d N P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xB : Fin P → EuclideanSpace ℝ (Fin d))
    (nB : Fin P → EuclideanSpace ℝ (Fin d)) (p : Fin P) (m : Fin N) :
    pielmBoundaryNormalBlock σ W b xB nB p m =
      ∑ i : Fin d, pielmPartialDirBlock σ W b xB i p m * nB p i := rfl

/-- Each `(p, m)` entry of `pielmBoundaryNormalBlock` equals the outward normal derivative of the
`m`-th ridge atom at `xB p` along `nB p`. -/
theorem pielmBoundaryNormalBlock_eq_normalDeriv_ridgeAtom {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) {d N P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xB : Fin P → EuclideanSpace ℝ (Fin d))
    (nB : Fin P → EuclideanSpace ℝ (Fin d)) (p : Fin P) (m : Fin N) :
    pielmBoundaryNormalBlock σ W b xB nB p m =
      normalDeriv (fun y ↦ σ (⟪W m, y⟫_ℝ + b m)) (fun _ ↦ nB p) (xB p) := by
  rw [pielmBoundaryNormalBlock_apply,
    normalDeriv_ridgeAtom (fun _ ↦ nB p) (hσ (⟪W m, xB p⟫_ℝ + b m))]
  simp only [pielmPartialDirBlock_apply, Finset.mul_sum, mul_assoc]

/-- Multiplying `pielmBoundaryNormalBlock` by `β` evaluates the normal derivative of
`slfnEval σ W b β` along `nB p` at every boundary collocation point `xB p`. -/
theorem pielmBoundaryNormalBlock_mulVec_eq_normalDeriv_slfnEval {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) {d N P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (xB : Fin P → EuclideanSpace ℝ (Fin d))
    (nB : Fin P → EuclideanSpace ℝ (Fin d)) (p : Fin P) :
    (pielmBoundaryNormalBlock σ W b xB nB *ᵥ β) p =
      normalDeriv (slfnEval σ W b β) (fun _ ↦ nB p) (xB p) := by
  simp only [Matrix.mulVec, dotProduct, pielmBoundaryNormalBlock_eq_normalDeriv_ridgeAtom hσ]
  change ∑ m : Fin N,
    normalDeriv (fun y ↦ σ (⟪W m, y⟫_ℝ + b m)) (fun _ ↦ nB p) (xB p) * β m =
    normalDeriv (fun y ↦ ∑ m : Fin N, β m * σ (⟪W m, y⟫_ℝ + b m)) (fun _ ↦ nB p) (xB p)
  rw [normalDeriv_linearComb Finset.univ β (fun _ ↦ nB p)
    fun m _ ↦ differentiableAt_ridgeAtom (hσ (⟪W m, xB p⟫_ℝ + b m))]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- Navier boundary Laplacian collocation block `H_k : Matrix (Fin P) (Fin N) ℝ` with entries
`σ''(⟪W m, xB p⟫ + b m) * ∑ i : Fin d, (W m i) ^ 2`. -/
noncomputable def pielmBoundaryLaplacianBlock (σ : ℝ → ℝ) {d N P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xB : Fin P → EuclideanSpace ℝ (Fin d)) : Matrix (Fin P) (Fin N) ℝ :=
  Matrix.of fun p m ↦
    iteratedDeriv 2 σ (⟪W m, xB p⟫_ℝ + b m) * ∑ i : Fin d, (W m i) ^ 2

/-- Definitional unfolding of `pielmBoundaryLaplacianBlock`. -/
theorem pielmBoundaryLaplacianBlock_def (σ : ℝ → ℝ) {d N P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xB : Fin P → EuclideanSpace ℝ (Fin d)) :
    pielmBoundaryLaplacianBlock σ W b xB =
      Matrix.of fun p m ↦
        iteratedDeriv 2 σ (⟪W m, xB p⟫_ℝ + b m) * ∑ i : Fin d, (W m i) ^ 2 := rfl

/-- Entry evaluation of `pielmBoundaryLaplacianBlock`. -/
@[simp, grind =]
theorem pielmBoundaryLaplacianBlock_apply (σ : ℝ → ℝ) {d N P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xB : Fin P → EuclideanSpace ℝ (Fin d)) (p : Fin P) (m : Fin N) :
    pielmBoundaryLaplacianBlock σ W b xB p m =
      iteratedDeriv 2 σ (⟪W m, xB p⟫_ℝ + b m) * ∑ i : Fin d, (W m i) ^ 2 := rfl

/-- Each `(p, m)` entry of `pielmBoundaryLaplacianBlock` equals the Laplacian `Δ` applied to the
`m`-th ridge atom at `xB p`. -/
theorem pielmBoundaryLaplacianBlock_eq_laplacian_ridgeAtom {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ)
    {d N P : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xB : Fin P → EuclideanSpace ℝ (Fin d)) (p : Fin P) (m : Fin N) :
    pielmBoundaryLaplacianBlock σ W b xB p m =
      Δ (fun y ↦ σ (⟪W m, y⟫_ℝ + b m)) (xB p) := by
  rw [pielmBoundaryLaplacianBlock_apply, laplacian_ridgeAtom hσ.contDiffAt, mul_comm]

/-- Multiplying `pielmBoundaryLaplacianBlock` by `β` evaluates `Δ (slfnEval σ W b β)` at every
boundary collocation point `xB p`. -/
theorem pielmBoundaryLaplacianBlock_mulVec_eq_laplacian_slfnEval {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 2 σ) {d N P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (xB : Fin P → EuclideanSpace ℝ (Fin d)) (p : Fin P) :
    (pielmBoundaryLaplacianBlock σ W b xB *ᵥ β) p = Δ (slfnEval σ W b β) (xB p) := by
  simp only [Matrix.mulVec, dotProduct, pielmBoundaryLaplacianBlock_eq_laplacian_ridgeAtom hσ]
  change ∑ m : Fin N, Δ (fun y ↦ σ (⟪W m, y⟫_ℝ + b m)) (xB p) * β m =
    Δ (fun y ↦ ∑ m : Fin N, β m * σ (⟪W m, y⟫_ℝ + b m)) (xB p)
  rw [laplacian_linearComb_at Finset.univ β
    fun m _ ↦ contDiffAt_ridgeAtom hσ.contDiffAt]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

private lemma matrix_of_sum_elim_mulVec {M₁ M₂ N : Type*} [Fintype N]
    (A : Matrix M₁ N ℝ) (B : Matrix M₂ N ℝ) (v : N → ℝ) :
    Matrix.of (Sum.elim A B) *ᵥ v = Sum.elim (A *ᵥ v) (B *ᵥ v) := by
  ext (i | i) <;> rfl

private lemma sum_elim_eq_iff {α β γ : Type*} {f₁ f₂ : α → γ} {g₁ g₂ : β → γ} :
    Sum.elim f₁ g₁ = Sum.elim f₂ g₂ ↔ f₁ = f₂ ∧ g₁ = g₂ :=
  ⟨fun h ↦ ⟨funext fun a ↦ congrFun h (Sum.inl a), funext fun b ↦ congrFun h (Sum.inr b)⟩,
   fun ⟨hf, hg⟩ ↦ by rw [hf, hg]⟩

/-- Stacked PIELM collocation matrix `[H_f; H_g; H_h] : Matrix (Fin Q ⊕ Fin P ⊕ Fin P) (Fin N) ℝ`
for the biharmonic Dirichlet boundary value problem. -/
noncomputable def pielmDirichletMatrix (σ : ℝ → ℝ) {d N Q P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) (xB : Fin P → EuclideanSpace ℝ (Fin d))
    (nB : Fin P → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin Q ⊕ Fin P ⊕ Fin P) (Fin N) ℝ :=
  Matrix.of (Sum.elim (pielmInteriorBlock σ W b xI)
    (Matrix.of (Sum.elim (pielmBoundaryValueBlock σ W b xB)
      (pielmBoundaryNormalBlock σ W b xB nB))))

/-- Definitional unfolding of `pielmDirichletMatrix`. -/
theorem pielmDirichletMatrix_def (σ : ℝ → ℝ) {d N Q P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) (xB : Fin P → EuclideanSpace ℝ (Fin d))
    (nB : Fin P → EuclideanSpace ℝ (Fin d)) :
    pielmDirichletMatrix σ W b xI xB nB =
      Matrix.of (Sum.elim (pielmInteriorBlock σ W b xI)
        (Matrix.of (Sum.elim (pielmBoundaryValueBlock σ W b xB)
          (pielmBoundaryNormalBlock σ W b xB nB)))) := rfl

/-- Stacked right-hand side vector `[S_f; S_g; S_h] : Fin Q ⊕ Fin P ⊕ Fin P → ℝ` for the
biharmonic Dirichlet collocation system. -/
def pielmDirichletRhs {d Q P : ℕ}
    (f g h : EuclideanSpace ℝ (Fin d) → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) (xB : Fin P → EuclideanSpace ℝ (Fin d)) :
    Fin Q ⊕ Fin P ⊕ Fin P → ℝ :=
  Sum.elim (fun q ↦ f (xI q)) (Sum.elim (fun p ↦ g (xB p)) (fun p ↦ h (xB p)))

/-- Definitional unfolding of `pielmDirichletRhs`. -/
theorem pielmDirichletRhs_def {d Q P : ℕ}
    (f g h : EuclideanSpace ℝ (Fin d) → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) (xB : Fin P → EuclideanSpace ℝ (Fin d)) :
    pielmDirichletRhs f g h xI xB =
      Sum.elim (fun q ↦ f (xI q)) (Sum.elim (fun p ↦ g (xB p)) (fun p ↦ h (xB p))) := rfl

/-- Stacked PIELM collocation matrix `[H_f; H_g; H_k] : Matrix (Fin Q ⊕ Fin P ⊕ Fin P) (Fin N) ℝ`
for the biharmonic Navier boundary value problem. -/
noncomputable def pielmNavierMatrix (σ : ℝ → ℝ) {d N Q P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) (xB : Fin P → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin Q ⊕ Fin P ⊕ Fin P) (Fin N) ℝ :=
  Matrix.of (Sum.elim (pielmInteriorBlock σ W b xI)
    (Matrix.of (Sum.elim (pielmBoundaryValueBlock σ W b xB)
      (pielmBoundaryLaplacianBlock σ W b xB))))

/-- Definitional unfolding of `pielmNavierMatrix`. -/
theorem pielmNavierMatrix_def (σ : ℝ → ℝ) {d N Q P : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) (xB : Fin P → EuclideanSpace ℝ (Fin d)) :
    pielmNavierMatrix σ W b xI xB =
      Matrix.of (Sum.elim (pielmInteriorBlock σ W b xI)
        (Matrix.of (Sum.elim (pielmBoundaryValueBlock σ W b xB)
          (pielmBoundaryLaplacianBlock σ W b xB)))) := rfl

/-- Stacked right-hand side vector `[S_f; S_g; S_k] : Fin Q ⊕ Fin P ⊕ Fin P → ℝ` for the
biharmonic Navier collocation system. -/
def pielmNavierRhs {d Q P : ℕ}
    (f g k : EuclideanSpace ℝ (Fin d) → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) (xB : Fin P → EuclideanSpace ℝ (Fin d)) :
    Fin Q ⊕ Fin P ⊕ Fin P → ℝ :=
  Sum.elim (fun q ↦ f (xI q)) (Sum.elim (fun p ↦ g (xB p)) (fun p ↦ k (xB p)))

/-- Definitional unfolding of `pielmNavierRhs`. -/
theorem pielmNavierRhs_def {d Q P : ℕ}
    (f g k : EuclideanSpace ℝ (Fin d) → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) (xB : Fin P → EuclideanSpace ℝ (Fin d)) :
    pielmNavierRhs f g k xI xB =
      Sum.elim (fun q ↦ f (xI q)) (Sum.elim (fun p ↦ g (xB p)) (fun p ↦ k (xB p))) := rfl

/-- Exact equivalence between the Dirichlet PIELM linear system `H *ᵥ β = S` and satisfaction of
the biharmonic PDE at all interior collocation points `xI q` together with Dirichlet value and
normal-derivative conditions at all boundary collocation points `xB p`. -/
theorem pielmDirichletMatrix_mulVec_eq_iff {σ : ℝ → ℝ} (hσ : ContDiff ℝ 4 σ)
    {d N Q P : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) (xB : Fin P → EuclideanSpace ℝ (Fin d))
    (nB : Fin P → EuclideanSpace ℝ (Fin d))
    (f g h : EuclideanSpace ℝ (Fin d) → ℝ) :
    pielmDirichletMatrix σ W b xI xB nB *ᵥ β = pielmDirichletRhs f g h xI xB ↔
      (∀ q : Fin Q, PDE.biharmonic (slfnEval σ W b β) (xI q) = f (xI q)) ∧
      (∀ p : Fin P, slfnEval σ W b β (xB p) = g (xB p)) ∧
      (∀ p : Fin P,
        normalDeriv (slfnEval σ W b β) (fun _ ↦ nB p) (xB p) = h (xB p)) := by
  have hσ1 : Differentiable ℝ σ := hσ.differentiable (by norm_num)
  rw [pielmDirichletMatrix, pielmDirichletRhs, matrix_of_sum_elim_mulVec,
    matrix_of_sum_elim_mulVec, sum_elim_eq_iff, sum_elim_eq_iff,
    funext_iff, funext_iff, funext_iff]
  simp only [pielmInteriorBlock_mulVec_eq_biharmonic_slfnEval hσ,
    pielmBoundaryValueBlock_mulVec_eq_slfnEval,
    pielmBoundaryNormalBlock_mulVec_eq_normalDeriv_slfnEval hσ1]

/-- Exact equivalence between the Navier PIELM linear system `H *ᵥ β = S` and satisfaction of the
biharmonic PDE at all interior collocation points `xI q` together with Navier value and Laplacian
conditions at all boundary collocation points `xB p`. -/
theorem pielmNavierMatrix_mulVec_eq_iff {σ : ℝ → ℝ} (hσ : ContDiff ℝ 4 σ)
    {d N Q P : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ)
    (xI : Fin Q → EuclideanSpace ℝ (Fin d)) (xB : Fin P → EuclideanSpace ℝ (Fin d))
    (f g k : EuclideanSpace ℝ (Fin d) → ℝ) :
    pielmNavierMatrix σ W b xI xB *ᵥ β = pielmNavierRhs f g k xI xB ↔
      (∀ q : Fin Q, PDE.biharmonic (slfnEval σ W b β) (xI q) = f (xI q)) ∧
      (∀ p : Fin P, slfnEval σ W b β (xB p) = g (xB p)) ∧
      (∀ p : Fin P, Δ (slfnEval σ W b β) (xB p) = k (xB p)) := by
  have hσ2 : ContDiff ℝ 2 σ := hσ.of_le (by norm_num)
  rw [pielmNavierMatrix, pielmNavierRhs, matrix_of_sum_elim_mulVec,
    matrix_of_sum_elim_mulVec, sum_elim_eq_iff, sum_elim_eq_iff,
    funext_iff, funext_iff, funext_iff]
  simp only [pielmInteriorBlock_mulVec_eq_biharmonic_slfnEval hσ,
    pielmBoundaryValueBlock_mulVec_eq_slfnEval,
    pielmBoundaryLaplacianBlock_mulVec_eq_laplacian_slfnEval hσ2]

end CollocationBlocks

/-! ### 4. Three Linear Solver Regimes -/

section LinearSolvers

/-- **Square invertible regime**: when `H : Matrix N N ℝ` is invertible (`IsUnit H`),
`H *ᵥ β = S` holds if and only if `β = H⁻¹ *ᵥ S`. -/
theorem pielm_square_solve_unique {N : Type*} [Fintype N] [DecidableEq N]
    {H : Matrix N N ℝ} (hH : IsUnit H) (β S : N → ℝ) :
    H *ᵥ β = S ↔ β = H⁻¹ *ᵥ S := by
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc β = (1 : Matrix N N ℝ) *ᵥ β := (Matrix.one_mulVec β).symm
      _ = (H⁻¹ * H) *ᵥ β := by rw [Matrix.nonsing_inv_mul H hdet]
      _ = H⁻¹ *ᵥ (H *ᵥ β) := (Matrix.mulVec_mulVec β H⁻¹ H).symm
      _ = H⁻¹ *ᵥ S := by rw [h]
  · calc H *ᵥ β = H *ᵥ (H⁻¹ *ᵥ S) := by rw [h]
      _ = (H * H⁻¹) *ᵥ S := Matrix.mulVec_mulVec S H H⁻¹
      _ = (1 : Matrix N N ℝ) *ᵥ S := by rw [Matrix.mul_nonsing_inv H hdet]
      _ = S := Matrix.one_mulVec S

/-- Left Moore–Penrose pseudoinverse formula `H† = (Hᵀ * H)⁻¹ * Hᵀ` for a rectangular
collocation matrix `H : Matrix M N ℝ`. -/
noncomputable def pielmPseudoInverse {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (H : Matrix M N ℝ) : Matrix N M ℝ :=
  (Hᵀ * H)⁻¹ * Hᵀ

/-- Definitional unfolding of `pielmPseudoInverse`. -/
theorem pielmPseudoInverse_def {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (H : Matrix M N ℝ) :
    pielmPseudoInverse H = (Hᵀ * H)⁻¹ * Hᵀ := rfl

/-- When `H.mulVec` is injective (full column rank), the Gram matrix `Hᵀ * H` is positive
definite and invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_self_of_injective {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] {H : Matrix M N ℝ} (hH : Function.Injective H.mulVec) :
    (Hᵀ * H).PosDef ∧ IsUnit (Hᵀ * H) := by
  have hherm : (Hᵀ * H).IsHermitian := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  have hpos : (Hᵀ * H).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm ?_
    intro x hx
    have hHx : H *ᵥ x ≠ 0 := by
      intro h0
      exact hx (hH (h0.trans (Matrix.mulVec_zero H).symm))
    have hdot : star x ⬝ᵥ ((Hᵀ * H) *ᵥ x) = ∑ i : M, (H *ᵥ x) i ^ 2 := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ (sq ((H *ᵥ x) i)).symm
    rw [hdot]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hHx
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  exact ⟨hpos, hpos.isUnit⟩

/-- For full-column-rank `H` (`Function.Injective H.mulVec`), `pielmPseudoInverse H` is a left
inverse of `H`: `pielmPseudoInverse H * H = 1`. -/
theorem pielmPseudoInverse_mul_self {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {H : Matrix M N ℝ} (hH : Function.Injective H.mulVec) :
    pielmPseudoInverse H * H = 1 := by
  have hdet : IsUnit (Hᵀ * H).det :=
    (Matrix.isUnit_iff_isUnit_det (Hᵀ * H)).mp (isUnit_transpose_mul_self_of_injective hH).2
  calc pielmPseudoInverse H * H = ((Hᵀ * H)⁻¹ * Hᵀ) * H := rfl
    _ = (Hᵀ * H)⁻¹ * (Hᵀ * H) := Matrix.mul_assoc (Hᵀ * H)⁻¹ Hᵀ H
    _ = 1 := Matrix.nonsing_inv_mul (Hᵀ * H) hdet

/-- For full-column-rank `H`, `pielmPseudoInverse H` coincides with `H.pinv`. -/
theorem pielmPseudoInverse_eq_pinv {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {H : Matrix M N ℝ} (hH : Function.Injective H.mulVec) :
    pielmPseudoInverse H = H.pinv :=
  (Matrix.pinv_eq_of_mulVec_injective hH).symm

/-- **Overdetermined full-column-rank regime**: when `H.mulVec` is injective,
`β = pielmPseudoInverse H *ᵥ S` is a Euclidean least-squares minimizer of `H *ᵥ β ≈ S`. -/
theorem pielmPseudoInverse_isLeastSquaresSol {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] {H : Matrix M N ℝ} (hH : Function.Injective H.mulVec) (S : M → ℝ) :
    H.IsLeastSquaresSol (WithLp.toLp 2 S)
      (WithLp.toLp 2 (pielmPseudoInverse H *ᵥ S)) := by
  classical
  rw [pielmPseudoInverse_eq_pinv hH]
  exact H.isLeastSquaresSol_pinv (WithLp.toLp 2 S)

/-- **Uniqueness of the least-squares minimizer under full column rank**: when `H.mulVec` is
injective, a vector `β : N → ℝ` minimizes `‖H *ᵥ β - S‖₂` if and only if
`β = pielmPseudoInverse H *ᵥ S`. -/
theorem pielmPseudoInverse_unique_leastSquares {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] {H : Matrix M N ℝ} (hH : Function.Injective H.mulVec) (S : M → ℝ)
    (β : N → ℝ) :
    H.IsLeastSquaresSol (WithLp.toLp 2 S) (WithLp.toLp 2 β) ↔
      β = pielmPseudoInverse H *ᵥ S := by
  classical
  rw [H.isLeastSquaresSol_iff_normal_mulVec]
  change (Hᵀ * H) *ᵥ β = Hᵀ *ᵥ S ↔ β = ((Hᵀ * H)⁻¹ * Hᵀ) *ᵥ S
  rw [pielm_square_solve_unique (isUnit_transpose_mul_self_of_injective hH).2,
    Matrix.mulVec_mulVec]

/-- Tikhonov ridge-regularized solver `(Hᵀ * H + lam • 1)⁻¹ * Hᵀ *ᵥ S` (`H.tikhonovMatrix lam *ᵥ S`)
for singular or ill-conditioned PIELM collocation matrices. -/
noncomputable def pielmTikhonovSolve {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (H : Matrix M N ℝ) (lam : ℝ) (S : M → ℝ) : N → ℝ :=
  (H.tikhonovMatrix lam) *ᵥ S

/-- Definitional unfolding of `pielmTikhonovSolve`. -/
theorem pielmTikhonovSolve_def {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (H : Matrix M N ℝ) (lam : ℝ) (S : M → ℝ) :
    pielmTikhonovSolve H lam S = (H.tikhonovMatrix lam) *ᵥ S := rfl

/-- Explicit transpose formula `pielmTikhonovSolve H lam S = ((Hᵀ * H + lam • 1)⁻¹ * Hᵀ) *ᵥ S`. -/
theorem pielmTikhonovSolve_eq_transpose {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (H : Matrix M N ℝ) (lam : ℝ) (S : M → ℝ) :
    pielmTikhonovSolve H lam S = ((Hᵀ * H + lam • 1)⁻¹ * Hᵀ) *ᵥ S := rfl

/-- **Tikhonov regularization optimality**: for every `0 < lam`, `pielmTikhonovSolve H lam S`
attains the global minimum of the Tikhonov objective `‖H *ᵥ β - S‖₂² + lam * ‖β‖₂²`. -/
theorem pielmTikhonovSolve_isLeast_objective {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] (H : Matrix M N ℝ) (S : M → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (H.tikhonovObjective (WithLp.toLp 2 S) lam))
      (H.tikhonovObjective (WithLp.toLp 2 S) lam
        (WithLp.toLp 2 (pielmTikhonovSolve H lam S))) := by
  classical
  exact H.isLeast_tikhonovObjective (WithLp.toLp 2 S) hlam

/-- **Tikhonov regularization uniqueness**: for every `0 < lam`, `β` attains the minimum value of
`H.tikhonovObjective (WithLp.toLp 2 S) lam` if and only if `β = pielmTikhonovSolve H lam S`. -/
theorem pielmTikhonovSolve_unique_minimizer {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] (H : Matrix M N ℝ) (S : M → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (β : N → ℝ) :
    H.tikhonovObjective (WithLp.toLp 2 S) lam (WithLp.toLp 2 β) =
      H.tikhonovObjective (WithLp.toLp 2 S) lam
        (WithLp.toLp 2 (pielmTikhonovSolve H lam S)) ↔
      β = pielmTikhonovSolve H lam S := by
  classical
  exact (H.tikhonovObjective_eq_iff (WithLp.toLp 2 S) hlam (WithLp.toLp 2 β)).trans
    (WithLp.toLp_injective 2).eq_iff

/-- Concrete `Fin 2 × Fin 2` counterexample showing that the misprinted formula
`((Hᵀ * H + lam • 1)⁻¹ * H) *ᵥ S` (omitting the transpose on the rightmost `H`) fails to
minimize the Tikhonov objective `H.tikhonovObjective (WithLp.toLp 2 S) lam` for a singular matrix
`H` and `lam = 1 > 0`. -/
theorem not_tikhonov_without_transpose :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (S : Fin 2 → ℝ) (lam : ℝ),
      0 < lam ∧ ¬ IsUnit H ∧
        let β_no_transpose := ((Hᵀ * H + lam • 1)⁻¹ * H) *ᵥ S
        ¬ IsLeast (Set.range (H.tikhonovObjective (WithLp.toLp 2 S) lam))
          (H.tikhonovObjective (WithLp.toLp 2 S) lam (WithLp.toLp 2 β_no_transpose)) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let S : Fin 2 → ℝ := ![1, 0]
  refine ⟨H, S, 1, zero_lt_one, ?_, ?_⟩
  · intro hU
    have h0 := (Matrix.isUnit_iff_isUnit_det H).mp hU
    simp [H, Matrix.det_fin_two] at h0
  · dsimp only
    intro hleast
    have heq := (pielmTikhonovSolve_unique_minimizer H S zero_lt_one
      (((Hᵀ * H + (1 : ℝ) • 1)⁻¹ * H) *ᵥ S)).mp
      (le_antisymm (hleast.2 ⟨WithLp.toLp 2 (pielmTikhonovSolve H 1 S), rfl⟩)
        ((pielmTikhonovSolve_isLeast_objective H S zero_lt_one).2
          ⟨WithLp.toLp 2 (((Hᵀ * H + (1 : ℝ) • 1)⁻¹ * H) *ᵥ S), rfl⟩))
    have hgram : Hᵀ * H + (1 : ℝ) • 1 = Matrix.of ![![1, 0], ![0, 2]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hinv : (Hᵀ * H + (1 : ℝ) • 1)⁻¹ = Matrix.diagonal ![1, (2 : ℝ)⁻¹] := by
      rw [hgram]
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [pielmTikhonovSolve_eq_transpose, hinv] at heq
    have h1 := congrFun heq 1
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, H, S] at h1

end LinearSolvers

/-! ### 5. Intended-Domain 2D FPIELM (`Real.sin`) Collocation Witness -/

section FPIELMWitness

/-- Orthogonal 2D Fourier hidden weights `W 0 = (π/2, 0)` and `W 1 = (0, π/2)` for the FPIELM
collocation witness. -/
noncomputable def fpielmWitnessWeights : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![Real.pi / 2, 0]
  | 1 => WithLp.toLp 2 ![0, Real.pi / 2]

/-- Single interior collocation point `xI 0 = (1, 0) ∈ ℝ²` for the FPIELM witness. -/
noncomputable def fpielmWitnessInteriorPts : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![1, 0]

/-- Single boundary collocation point `xB 0 = (0, 1) ∈ ℝ²` for the FPIELM witness. -/
noncomputable def fpielmWitnessBoundaryPts : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![0, 1]

/-- Outward unit normal `nB 0 = (0, 1) ∈ ℝ²` at `xB 0 = (0, 1)`. -/
noncomputable def fpielmWitnessNormals : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![0, 1]

/-- Stacked `3 × 2` Dirichlet collocation matrix for the 2D `Real.sin` FPIELM witness with
`N = 2` hidden units, `Q = 1` interior point, and `P = 1` boundary point. -/
noncomputable def fpielmWitnessMatrix :
    Matrix (Fin 1 ⊕ Fin 1 ⊕ Fin 1) (Fin 2) ℝ :=
  pielmDirichletMatrix Real.sin fpielmWitnessWeights 0
    fpielmWitnessInteriorPts fpielmWitnessBoundaryPts fpielmWitnessNormals

private lemma fpielmWitness_inner_I0 :
    ⟪fpielmWitnessWeights 0, fpielmWitnessInteriorPts 0⟫_ℝ = Real.pi / 2 := by
  simp [fpielmWitnessWeights, fpielmWitnessInteriorPts, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]

private lemma fpielmWitness_inner_I1 :
    ⟪fpielmWitnessWeights 1, fpielmWitnessInteriorPts 0⟫_ℝ = 0 := by
  simp [fpielmWitnessWeights, fpielmWitnessInteriorPts, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]

private lemma fpielmWitness_inner_B0 :
    ⟪fpielmWitnessWeights 0, fpielmWitnessBoundaryPts 0⟫_ℝ = 0 := by
  simp [fpielmWitnessWeights, fpielmWitnessBoundaryPts, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]

private lemma fpielmWitness_inner_B1 :
    ⟪fpielmWitnessWeights 1, fpielmWitnessBoundaryPts 0⟫_ℝ = Real.pi / 2 := by
  simp [fpielmWitnessWeights, fpielmWitnessBoundaryPts, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]

private lemma fpielmWitnessMatrix_entries :
    fpielmWitnessMatrix (Sum.inl 0) 0 = (Real.pi / 2) ^ 4 ∧
    fpielmWitnessMatrix (Sum.inl 0) 1 = 0 ∧
    fpielmWitnessMatrix (Sum.inr (Sum.inl 0)) 0 = 0 ∧
    fpielmWitnessMatrix (Sum.inr (Sum.inl 0)) 1 = 1 ∧
    fpielmWitnessMatrix (Sum.inr (Sum.inr 0)) 0 = 0 ∧
    fpielmWitnessMatrix (Sum.inr (Sum.inr 0)) 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change pielmInteriorBlock Real.sin fpielmWitnessWeights 0 fpielmWitnessInteriorPts 0 0 =
      (Real.pi / 2) ^ 4
    simp only [pielmInteriorBlock_apply, Pi.zero_apply, add_zero, fpielmWitness_inner_I0,
      iteratedDeriv_four_sin, Real.sin_pi_div_two, mul_one]
    simp only [Fin.sum_univ_two, fpielmWitnessWeights, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · change pielmInteriorBlock Real.sin fpielmWitnessWeights 0 fpielmWitnessInteriorPts 0 1 = 0
    simp only [pielmInteriorBlock_apply, Pi.zero_apply, add_zero, fpielmWitness_inner_I1,
      iteratedDeriv_four_sin, Real.sin_zero, mul_zero]
  · change pielmBoundaryValueBlock Real.sin fpielmWitnessWeights 0 fpielmWitnessBoundaryPts 0 0 = 0
    simp only [pielmBoundaryValueBlock_apply, Pi.zero_apply, add_zero, fpielmWitness_inner_B0,
      Real.sin_zero]
  · change pielmBoundaryValueBlock Real.sin fpielmWitnessWeights 0 fpielmWitnessBoundaryPts 0 1 = 1
    simp only [pielmBoundaryValueBlock_apply, Pi.zero_apply, add_zero, fpielmWitness_inner_B1,
      Real.sin_pi_div_two]
  · change pielmBoundaryNormalBlock Real.sin fpielmWitnessWeights 0
      fpielmWitnessBoundaryPts fpielmWitnessNormals 0 0 = 0
    simp [Fin.sum_univ_two, fpielmWitnessWeights, fpielmWitnessNormals]
  · change pielmBoundaryNormalBlock Real.sin fpielmWitnessWeights 0
      fpielmWitnessBoundaryPts fpielmWitnessNormals 0 1 = 0
    simp only [pielmBoundaryNormalBlock_apply, pielmPartialDirBlock_apply, Pi.zero_apply,
      add_zero, fpielmWitness_inner_B1, ← iteratedDeriv_one, iteratedDeriv_one_sin,
      Real.cos_pi_div_two, zero_mul, Finset.sum_const_zero]

/-- The `3 × 2` FPIELM collocation matrix `fpielmWitnessMatrix` has injective `mulVec` and
invertible Gram matrix `fpielmWitnessMatrixᵀ * fpielmWitnessMatrix`. -/
theorem fpielmWitness_isUnit_transpose_mul_self :
    Function.Injective fpielmWitnessMatrix.mulVec ∧
      IsUnit (fpielmWitnessMatrixᵀ * fpielmWitnessMatrix) := by
  have hinj : Function.Injective fpielmWitnessMatrix.mulVec := by
    intro β₁ β₂ hβ
    have h0 : (fpielmWitnessMatrix *ᵥ β₁) = (fpielmWitnessMatrix *ᵥ β₂) := hβ
    obtain ⟨h00, h01, h10, h11, _, _⟩ := fpielmWitnessMatrix_entries
    have hr0 := congrFun h0 (Sum.inl 0)
    have hr1 := congrFun h0 (Sum.inr (Sum.inl 0))
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11] at hr0 hr1
    have hr0' : (Real.pi / 2) ^ 4 * β₁ 0 = (Real.pi / 2) ^ 4 * β₂ 0 := by linarith
    have hr1' : β₁ 1 = β₂ 1 := by linarith
    have hpi : (Real.pi / 2) ^ 4 ≠ 0 :=
      pow_ne_zero 4 (div_ne_zero Real.pi_ne_zero two_ne_zero)
    ext j
    fin_cases j
    · exact mul_left_cancel₀ hpi hr0'
    · exact hr1'
  exact ⟨hinj, (isUnit_transpose_mul_self_of_injective hinj).2⟩

/-- Exact Dirichlet collocation solution via `pielmPseudoInverse` on the 2D `Real.sin` FPIELM
witness: for interior source `f(x) = (π/2)^4`, Dirichlet boundary data `g(x) = 1`, and zero
normal flux `h(x) = 0`, `β = pielmPseudoInverse fpielmWitnessMatrix *ᵥ S` equals `![1, 1]` and
makes all interior and boundary collocation residuals vanish identically. -/
theorem fpielmWitness_exact_dirichlet_collocation :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ (Real.pi / 2) ^ 4
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := 0
    let S := pielmDirichletRhs f g h fpielmWitnessInteriorPts fpielmWitnessBoundaryPts
    let β := pielmPseudoInverse fpielmWitnessMatrix *ᵥ S
    β = ![1, 1] ∧
      (∀ q : Fin 1,
        interiorResidual Real.sin fpielmWitnessWeights 0 β f (fpielmWitnessInteriorPts q) = 0) ∧
      (∀ p : Fin 1,
        dirichletValueResidual Real.sin fpielmWitnessWeights 0 β g
          (fpielmWitnessBoundaryPts p) = 0) ∧
      (∀ p : Fin 1,
        dirichletNormalResidual Real.sin fpielmWitnessWeights 0 β
          (fun _ ↦ fpielmWitnessNormals p) h (fpielmWitnessBoundaryPts p) = 0) := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ (Real.pi / 2) ^ 4
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  set h : EuclideanSpace ℝ (Fin 2) → ℝ := 0
  set S := pielmDirichletRhs f g h fpielmWitnessInteriorPts fpielmWitnessBoundaryPts
  set β := pielmPseudoInverse fpielmWitnessMatrix *ᵥ S
  obtain ⟨h00, h01, h10, h11, h20, h21⟩ := fpielmWitnessMatrix_entries
  have hexact : fpielmWitnessMatrix *ᵥ ![1, 1] = S := by
    ext r
    rcases r with q | (p | p)
    · fin_cases q
      simp [S, pielmDirichletRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, f]
    · fin_cases p
      simp [S, pielmDirichletRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11, g]
    · fin_cases p
      simp [S, pielmDirichletRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h20, h21, h]
  have hβ : β = ![1, 1] := by
    symm
    refine (pielmPseudoInverse_unique_leastSquares fpielmWitness_isUnit_transpose_mul_self.1
      S ![1, 1]).mp ?_
    exact Matrix.isLeastSquaresSol_of_toEuclideanLin_eq
      (congrArg (WithLp.toLp 2) hexact)
  have hsys : fpielmWitnessMatrix *ᵥ β = S := by rw [hβ, hexact]
  obtain ⟨hI, hV, hN⟩ :=
    (pielmDirichletMatrix_mulVec_eq_iff contDiff_sin fpielmWitnessWeights 0 β
      fpielmWitnessInteriorPts fpielmWitnessBoundaryPts fpielmWitnessNormals f g h).mp hsys
  refine ⟨hβ, ?_, ?_, ?_⟩
  · intro q
    rw [interiorResidual_eq_zero_iff]
    exact hI q
  · intro p
    rw [dirichletValueResidual_eq_zero_iff]
    exact hV p
  · intro p
    rw [dirichletNormalResidual_eq_zero_iff]
    exact hN p

end FPIELMWitness

end Papers.arxiv_2310_13947
