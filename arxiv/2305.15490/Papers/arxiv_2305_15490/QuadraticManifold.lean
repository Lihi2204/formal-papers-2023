module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Sharma, Hongliang Mu, Patrick
   Buchfink, Rudy Geelen, Silke Glas, Boris Kramer, "Symplectic model reduction of Hamiltonian
   systems using data-driven quadratic manifolds", arXiv:2305.15490 (arXiv:2305.15490v2),
   https://arxiv.org/abs/2305.15490. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2305_15490.Defs
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Data-Driven Quadratic Manifolds and Conventional Galerkin Quadratic ROMs

This module formalizes the data-driven quadratic manifold state approximation, its exact
regularized linear least-squares representation learning theory, and the motivating conventional
Galerkin quadratic reduced-order model from Sections 2.3 and 3.1 of Sharma, Mu, Buchfink, Geelen,
Glas, and Kramer (`arXiv:2305.15490`, `arXiv:2305.15490v2`), verified under standard Lean axioms:

1. **Non-redundant Kronecker product and its Jacobian**: the quadratic lifting map
   `nonRedundantKron` (`x ↦ x ⊗ x`) indexed by `TauCeti.upperTriangle m` of dimension
   `m * (m + 1) / 2`, its explicit linear Jacobian matrix `kronDerivMatrix` (`B(x)`), and
   `C^∞` smoothness together with the Fréchet derivative and Jacobian identities.
2. **Quadratic state approximation**: the affine-quadratic embedding `quadApproxMap` (`Γ_Q`),
   smoothness, explicit Jacobian `V + Vbar * kronDerivMatrix z`, left-invertibility of the
   Jacobian, and global injectivity under orthonormal columns `Vᵀ * V = 1` and orthogonality
   `Vᵀ * Vbar = 0`.
3. **Regularized quadratic manifold learning**: the quadratic snapshot matrix `quadDataMatrix`
   (`W`), unregularized and Tikhonov-regularized Frobenius objectives `quadLearningObj` and
   `regQuadLearningObj`, positive definiteness and invertibility of `W * Wᵀ + γ • 1` for `γ > 0`,
   the closed-form ridge solution `quadLearningSol`, column-space orthogonality
   `Vᵀ * quadLearningSol Y V W γ = 0`, and global optimality and uniqueness via exact completion
   of the Frobenius square.
4. **Motivating Galerkin quadratic ROM and energy violation**: derivation of `galerkinQuadRomVec`
   from Galerkin residual orthogonality `Vᵀ (d/dt Γ_Q(z) - A Γ_Q(z)) = 0`, and a concrete 4D
   canonical harmonic oscillator witness demonstrating that conventional Galerkin projection on a
   quadratic manifold fails to conserve the full-order Hamiltonian energy.

## Main declarations

- `Papers.«arxiv-2305.15490».nonRedundantKron`, `Papers.«arxiv-2305.15490».kronDerivMatrix`,
  `Papers.«arxiv-2305.15490».hasFDerivAt_nonRedundantKron`,
  `Papers.«arxiv-2305.15490».jacobianMatrix_nonRedundantKron`,
  `Papers.«arxiv-2305.15490».contDiff_kronDerivMatrix`
- `Papers.«arxiv-2305.15490».quadApproxMap`,
  `Papers.«arxiv-2305.15490».jacobianMatrix_quadApproxMap`,
  `Papers.«arxiv-2305.15490».quadApproxMap_injective`
- `Papers.«arxiv-2305.15490».matrixCol`, `Papers.«arxiv-2305.15490».quadDataMatrix`,
  `Papers.«arxiv-2305.15490».quadLearningObj`, `Papers.«arxiv-2305.15490».regQuadLearningObj`,
  `Papers.«arxiv-2305.15490».quadLearningSol`
- `Papers.«arxiv-2305.15490».posDef_quadNormalMatrix`,
  `Papers.«arxiv-2305.15490».transpose_mul_quadLearningSol_eq_zero`,
  `Papers.«arxiv-2305.15490».regQuadLearningObj_eq_add_sq`,
  `Papers.«arxiv-2305.15490».quadLearningSol_isUniqueMinimizer`
- `Papers.«arxiv-2305.15490».galerkinQuadRomVec`,
  `Papers.«arxiv-2305.15490».galerkinQuadRom_iff_galerkin_orthog`,
  `Papers.«arxiv-2305.15490».exists_galerkinQuadRom_not_conserving_energy`

## Source correspondence

- `main.tex` (`arXiv:2305.15490v2`):
  - Section 2.3 (`\label{sec:quadratic}`), footnote 3, `\label{eq:quadratic_approximation}`,
    `\label{eq:regularized}`, `\label{eq:optim_problem2}`, `\label{eq:regularized2}`,
    `\label{eq:def_Vbar}`, `\label{eq:quadratic_data}`:
    `nonRedundantKron`, `quadApproxMap`, `quadDataMatrix`, `quadLearningObj`,
    `regQuadLearningObj`, `posDef_quadNormalMatrix`, `isUnit_quadNormalMatrix`,
    `quadLearningSol`, `transpose_mul_quadLearningSol_eq_zero`,
    `regQuadLearningObj_eq_add_sq`, `quadLearningSol_isUniqueMinimizer`.
  - Section 3.1 (`\label{sec:motivation}`), `\label{eq:motivation-rom}`:
    `galerkinQuadRomVec`, `galerkinQuadRom_iff_galerkin_orthog`,
    `exists_galerkinQuadRom_not_conserving_energy`.
  - Section 3.3 (`\label{sec:symp_quad_jacobian}`), derivative `B(q̃)` of `q̃ ↦ q̃ ⊗ q̃`:
    `kronDerivMatrix`, `hasFDerivAt_nonRedundantKron`, `jacobianMatrix_nonRedundantKron`,
    `contDiff_kronDerivMatrix`, `jacobianMatrix_quadApproxMap`.

-/

@[expose] public section

namespace Papers.arxiv_2305_15490

open Matrix
open scoped InnerProductSpace Matrix Gradient Matrix.Norms.Frobenius ContDiff

/-! ### 1. Non-redundant Kronecker product and its Jacobian -/

section NonRedundantKronecker

/-- Dimension `m * (m + 1) / 2` of the Euclidean space indexed by `TauCeti.upperTriangle m`. -/
theorem finrank_upperTriangle_euclideanSpace (m : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (TauCeti.upperTriangle m)) = m * (m + 1) / 2 := by
  rw [finrank_euclideanSpace, TauCeti.card_upperTriangle]

/-- Non-redundant column-wise quadratic Kronecker product `x ⊗ x` mapping `x ∈ ℝ^m` to the vector
of upper-triangular monomials `x_i * x_j` (`i ≤ j`) in
`EuclideanSpace ℝ (TauCeti.upperTriangle m)`. -/
noncomputable def nonRedundantKron {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (TauCeti.upperTriangle m) :=
  WithLp.toLp 2 fun idx ↦ x.ofLp idx.1.1 * x.ofLp idx.1.2

theorem nonRedundantKron_def {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    nonRedundantKron x = WithLp.toLp 2 fun idx ↦ x.ofLp idx.1.1 * x.ofLp idx.1.2 := rfl

@[simp, grind =]
theorem nonRedundantKron_ofLp {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (idx : TauCeti.upperTriangle m) :
    (nonRedundantKron x).ofLp idx = x.ofLp idx.1.1 * x.ofLp idx.1.2 := rfl

@[simp]
theorem nonRedundantKron_zero (m : ℕ) :
    nonRedundantKron (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  ext idx
  simp

/-- Quadratic homogeneity `(c • x) ⊗ (c • x) = c^2 • (x ⊗ x)` of `nonRedundantKron`. -/
theorem nonRedundantKron_smul {m : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    nonRedundantKron (c • x) = c ^ 2 • nonRedundantKron x := by
  ext idx
  simp only [nonRedundantKron_ofLp, PiLp.smul_apply, smul_eq_mul]
  ring

@[simp]
theorem nonRedundantKron_neg {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    nonRedundantKron (-x) = nonRedundantKron x := by
  ext idx
  simp

/-- Explicit `(m(m+1)/2) × m` Jacobian matrix `B(x)` of the non-redundant Kronecker product `x ⊗ x`
at `x ∈ ℝ^m`. -/
def kronDerivMatrix {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    Matrix (TauCeti.upperTriangle m) (Fin m) ℝ :=
  Matrix.of fun idx k ↦
    (if idx.1.1 = k then x.ofLp idx.1.2 else 0) +
      (if idx.1.2 = k then x.ofLp idx.1.1 else 0)

theorem kronDerivMatrix_def {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    kronDerivMatrix x = Matrix.of fun idx k ↦
      (if idx.1.1 = k then x.ofLp idx.1.2 else 0) +
        (if idx.1.2 = k then x.ofLp idx.1.1 else 0) := rfl

@[simp, grind =]
theorem kronDerivMatrix_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (idx : TauCeti.upperTriangle m) (k : Fin m) :
    kronDerivMatrix x idx k =
      (if idx.1.1 = k then x.ofLp idx.1.2 else 0) +
        (if idx.1.2 = k then x.ofLp idx.1.1 else 0) := rfl

@[simp]
theorem kronDerivMatrix_zero (m : ℕ) :
    kronDerivMatrix (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  ext idx k
  simp

/-- Additivity `B(x + y) = B(x) + B(y)` of `kronDerivMatrix`. -/
theorem kronDerivMatrix_add {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    kronDerivMatrix (x + y) = kronDerivMatrix x + kronDerivMatrix y := by
  ext idx k
  simp only [kronDerivMatrix_apply, Matrix.add_apply, PiLp.add_apply]
  split_ifs <;> ring

/-- Subtractivity `B(x - y) = B(x) - B(y)` of `kronDerivMatrix`. -/
theorem kronDerivMatrix_sub {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    kronDerivMatrix (x - y) = kronDerivMatrix x - kronDerivMatrix y := by
  ext idx k
  simp only [kronDerivMatrix_apply, Matrix.sub_apply, PiLp.sub_apply]
  split_ifs <;> ring

/-- Homogeneity `B(c • x) = c • B(x)` of `kronDerivMatrix`. -/
theorem kronDerivMatrix_smul {m : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    kronDerivMatrix (c • x) = c • kronDerivMatrix x := by
  ext idx k
  simp only [kronDerivMatrix_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Entrywise action of `matCLM (kronDerivMatrix x)` on a direction `v ∈ ℝ^m`:
`(B(x) v)_{(i,j)} = x_j v_i + x_i v_j`. -/
theorem matCLM_kronDerivMatrix_apply {m : ℕ} (x v : EuclideanSpace ℝ (Fin m))
    (idx : TauCeti.upperTriangle m) :
    (matCLM (kronDerivMatrix x) v).ofLp idx =
      x.ofLp idx.1.2 * v.ofLp idx.1.1 + x.ofLp idx.1.1 * v.ofLp idx.1.2 := by
  simp only [matCLM_apply, mulVec, dotProduct, kronDerivMatrix_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Symmetry `B(x) v = B(v) x` of the polarized Kronecker derivative action. -/
theorem matCLM_kronDerivMatrix_comm {m : ℕ} (x v : EuclideanSpace ℝ (Fin m)) :
    matCLM (kronDerivMatrix x) v = matCLM (kronDerivMatrix v) x := by
  ext idx
  rw [matCLM_kronDerivMatrix_apply, matCLM_kronDerivMatrix_apply]
  ring

/-- Euler homogeneity identity `B(x) x = 2 • (x ⊗ x)` for `kronDerivMatrix`. -/
theorem matCLM_kronDerivMatrix_self {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    matCLM (kronDerivMatrix x) x = (2 : ℝ) • nonRedundantKron x := by
  ext idx
  rw [matCLM_kronDerivMatrix_apply, PiLp.smul_apply, nonRedundantKron_ofLp, smul_eq_mul]
  ring

/-- Exact second-order algebraic expansion `(x + y) ⊗ (x + y) = x ⊗ x + B(x) y + y ⊗ y`. -/
theorem nonRedundantKron_add {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    nonRedundantKron (x + y) =
      nonRedundantKron x + matCLM (kronDerivMatrix x) y + nonRedundantKron y := by
  ext idx
  simp only [PiLp.add_apply, nonRedundantKron_ofLp, matCLM_kronDerivMatrix_apply]
  ring

private noncomputable def coordCLM {m : ℕ} (k : Fin m) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin m ↦ ℝ) k

/-- Smoothness (`C^∞`) of the non-redundant Kronecker product `nonRedundantKron`. -/
theorem contDiff_nonRedundantKron {m : ℕ} :
    ContDiff ℝ ⊤ (nonRedundantKron (m := m)) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : TauCeti.upperTriangle m ↦ ℝ)).symm
  have hEq : nonRedundantKron (m := m) =
      fun x ↦ e (fun idx ↦ coordCLM idx.1.1 x * coordCLM idx.1.2 x) := rfl
  rw [hEq]
  refine e.contDiff.comp (contDiff_pi.mpr fun idx ↦ ?_)
  exact (coordCLM idx.1.1).contDiff.mul (coordCLM idx.1.2).contDiff

/-- Fréchet derivative of `nonRedundantKron` at `x` equals `matCLM (kronDerivMatrix x)`. -/
theorem hasFDerivAt_nonRedundantKron {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt nonRedundantKron (matCLM (kronDerivMatrix x)) x := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : TauCeti.upperTriangle m ↦ ℝ)).symm
  have hpi : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin m) ↦ fun idx : TauCeti.upperTriangle m ↦
        coordCLM idx.1.1 z * coordCLM idx.1.2 z)
      (ContinuousLinearMap.pi fun idx : TauCeti.upperTriangle m ↦
        x.ofLp idx.1.1 • coordCLM idx.1.2 + x.ofLp idx.1.2 • coordCLM idx.1.1) x := by
    refine hasFDerivAt_pi.mpr fun idx ↦ ?_
    have hmul := ((coordCLM idx.1.1).hasFDerivAt (x := x)).mul
      ((coordCLM idx.1.2).hasFDerivAt (x := x))
    exact hmul.congr_fderiv (by ext v; simp [coordCLM])
  have hcomp : HasFDerivAt nonRedundantKron _ x := e.hasFDerivAt.comp x hpi
  refine hcomp.congr_fderiv ?_
  ext v idx
  rw [matCLM_kronDerivMatrix_apply]
  change x.ofLp idx.1.1 * v.ofLp idx.1.2 + x.ofLp idx.1.2 * v.ofLp idx.1.1 = _
  ring

/-- The Jacobian matrix of `nonRedundantKron` at `x` is `kronDerivMatrix x`. -/
@[simp]
theorem jacobianMatrix_nonRedundantKron {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    jacobianMatrix nonRedundantKron x = kronDerivMatrix x :=
  jacobianMatrix_eq_of_hasFDerivAt (hasFDerivAt_nonRedundantKron x)

/-- Smoothness (`C^∞`) of each matrix entry `x ↦ kronDerivMatrix x idx k`. -/
theorem contDiff_kronDerivMatrix_entry {m : ℕ} (idx : TauCeti.upperTriangle m) (k : Fin m) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin m) ↦ kronDerivMatrix x idx k) := by
  have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin m) ↦
      if idx.1.1 = k then x.ofLp idx.1.2 else 0) := by
    split_ifs
    · exact (coordCLM idx.1.2).contDiff
    · exact contDiff_const
  have h2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin m) ↦
      if idx.1.2 = k then x.ofLp idx.1.1 else 0) := by
    split_ifs
    · exact (coordCLM idx.1.1).contDiff
    · exact contDiff_const
  exact h1.add h2

/-- Smoothness (`C^∞`) of the matrix-valued map `kronDerivMatrix` with respect to the Frobenius
norm structure on `Matrix (TauCeti.upperTriangle m) (Fin m) ℝ`. -/
theorem contDiff_kronDerivMatrix {m : ℕ} :
    ContDiff ℝ ⊤ (kronDerivMatrix (m := m)) := by
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] Matrix (TauCeti.upperTriangle m) (Fin m) ℝ :=
    { toFun := kronDerivMatrix
      map_add' := kronDerivMatrix_add
      map_smul' := kronDerivMatrix_smul }
  exact L.toContinuousLinearMap.contDiff

end NonRedundantKronecker

/-! ### 2. Quadratic state approximation `Γ_Q` -/

section QuadraticStateApproximation

/-- Affine-quadratic state approximation mapping
`Γ_Q(z) := yRef + V z + Vbar (z ⊗ z)` from `ℝ^m` into `ℝ^N`. -/
noncomputable def quadApproxMap {N m : ℕ} (yRef : EuclideanSpace ℝ (Fin N))
    (V : Matrix (Fin N) (Fin m) ℝ) (Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin N) :=
  yRef + matCLM V z + matCLM Vbar (nonRedundantKron z)

theorem quadApproxMap_def {N m : ℕ} (yRef : EuclideanSpace ℝ (Fin N))
    (V : Matrix (Fin N) (Fin m) ℝ) (Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    quadApproxMap yRef V Vbar z = yRef + matCLM V z + matCLM Vbar (nonRedundantKron z) := rfl

@[simp]
theorem quadApproxMap_zero {N m : ℕ} (yRef : EuclideanSpace ℝ (Fin N))
    (V : Matrix (Fin N) (Fin m) ℝ) (Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ) :
    quadApproxMap yRef V Vbar 0 = yRef := by
  simp [quadApproxMap_def]

/-- Smoothness (`C^∞`) of the quadratic state approximation `quadApproxMap yRef V Vbar`. -/
theorem contDiff_quadApproxMap {N m : ℕ} (yRef : EuclideanSpace ℝ (Fin N))
    (V : Matrix (Fin N) (Fin m) ℝ) (Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ) :
    ContDiff ℝ ⊤ (quadApproxMap yRef V Vbar) :=
  (contDiff_const.add (matCLM V).contDiff).add
    ((matCLM Vbar).contDiff.comp contDiff_nonRedundantKron)

/-- Fréchet derivative of `quadApproxMap yRef V Vbar` at `z` equals
`matCLM (V + Vbar * kronDerivMatrix z)`. -/
theorem hasFDerivAt_quadApproxMap {N m : ℕ} (yRef : EuclideanSpace ℝ (Fin N))
    (V : Matrix (Fin N) (Fin m) ℝ) (Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (quadApproxMap yRef V Vbar) (matCLM (V + Vbar * kronDerivMatrix z)) z := by
  have h1 : HasFDerivAt (fun w ↦ yRef + matCLM V w) (matCLM V) z :=
    (matCLM V).hasFDerivAt.const_add yRef
  have h2 : HasFDerivAt (fun w ↦ matCLM Vbar (nonRedundantKron w))
      (matCLM (Vbar * kronDerivMatrix z)) z := by
    rw [matCLM_mul]
    exact (matCLM Vbar).hasFDerivAt.comp z (hasFDerivAt_nonRedundantKron z)
  rw [matCLM_add]
  exact h1.add h2

/-- Jacobian matrix `D Γ_Q|_z = V + Vbar * kronDerivMatrix z` of `quadApproxMap`. -/
@[simp]
theorem jacobianMatrix_quadApproxMap {N m : ℕ} (yRef : EuclideanSpace ℝ (Fin N))
    (V : Matrix (Fin N) (Fin m) ℝ) (Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    jacobianMatrix (quadApproxMap yRef V Vbar) z = V + Vbar * kronDerivMatrix z :=
  jacobianMatrix_eq_of_hasFDerivAt (hasFDerivAt_quadApproxMap yRef V Vbar z)

/-- When `V` has orthonormal columns (`Vᵀ * V = 1`) and `Vbar` is orthogonal to `V`
(`Vᵀ * Vbar = 0`), `Vᵀ` is a constant left inverse of the Jacobian of `quadApproxMap`. -/
theorem transpose_mul_jacobianMatrix_quadApproxMap {N m : ℕ}
    (yRef : EuclideanSpace ℝ (Fin N)) {V : Matrix (Fin N) (Fin m) ℝ}
    {Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ}
    (hV : Vᵀ * V = 1) (hOrth : Vᵀ * Vbar = 0) (z : EuclideanSpace ℝ (Fin m)) :
    Vᵀ * jacobianMatrix (quadApproxMap yRef V Vbar) z = 1 := by
  rw [jacobianMatrix_quadApproxMap, Matrix.mul_add, ← Matrix.mul_assoc, hV, hOrth,
    Matrix.zero_mul, add_zero]

/-- Linear projection recovery `Vᵀ (Γ_Q(z) - yRef) = z` under `Vᵀ * V = 1` and `Vᵀ * Vbar = 0`. -/
theorem matCLM_transpose_quadApproxMap_sub {N m : ℕ}
    (yRef : EuclideanSpace ℝ (Fin N)) {V : Matrix (Fin N) (Fin m) ℝ}
    {Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ}
    (hV : Vᵀ * V = 1) (hOrth : Vᵀ * Vbar = 0) (z : EuclideanSpace ℝ (Fin m)) :
    matCLM Vᵀ (quadApproxMap yRef V Vbar z - yRef) = z := by
  have hSub : quadApproxMap yRef V Vbar z - yRef =
      matCLM V z + matCLM Vbar (nonRedundantKron z) := by
    rw [quadApproxMap_def, add_assoc, add_sub_cancel_left]
  rw [hSub, map_add, ← matCLM_mul_apply, ← matCLM_mul_apply, hV, hOrth]
  simp

/-- Global injectivity of `quadApproxMap yRef V Vbar` when `Vᵀ * V = 1` and `Vᵀ * Vbar = 0`. -/
theorem quadApproxMap_injective {N m : ℕ}
    (yRef : EuclideanSpace ℝ (Fin N)) {V : Matrix (Fin N) (Fin m) ℝ}
    {Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ}
    (hV : Vᵀ * V = 1) (hOrth : Vᵀ * Vbar = 0) :
    Function.Injective (quadApproxMap yRef V Vbar) := by
  intro z₁ z₂ hEq
  calc
    z₁ = matCLM Vᵀ (quadApproxMap yRef V Vbar z₁ - yRef) :=
      (matCLM_transpose_quadApproxMap_sub yRef hV hOrth z₁).symm
    _ = matCLM Vᵀ (quadApproxMap yRef V Vbar z₂ - yRef) := by rw [hEq]
    _ = z₂ := matCLM_transpose_quadApproxMap_sub yRef hV hOrth z₂

end QuadraticStateApproximation

/-! ### 3. Regularized data-driven quadratic manifold learning -/

section RegularizedQuadraticLearning

/-- The `j`-th column of a snapshot matrix `Y ∈ ℝ^{N × ns}` viewed as a vector in
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def matrixCol {N ns : ℕ} (Y : Matrix (Fin N) (Fin ns) ℝ) (j : Fin ns) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ Y i j

theorem matrixCol_def {N ns : ℕ} (Y : Matrix (Fin N) (Fin ns) ℝ) (j : Fin ns) :
    matrixCol Y j = WithLp.toLp 2 fun i ↦ Y i j := rfl

@[simp, grind =]
theorem matrixCol_ofLp {N ns : ℕ} (Y : Matrix (Fin N) (Fin ns) ℝ) (j : Fin ns) (i : Fin N) :
    (matrixCol Y j).ofLp i = Y i j := rfl

/-- Column `j` of a matrix product `A * B` equals `matCLM A (matrixCol B j)`. -/
theorem matrixCol_mul {N M ns : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (B : Matrix (Fin M) (Fin ns) ℝ) (j : Fin ns) :
    matrixCol (A * B) j = matCLM A (matrixCol B j) := by
  ext i
  simp [Matrix.mul_apply, mulVec, dotProduct]

/-- Squared Frobenius norm of `M ∈ ℝ^{N × ns}` equals the sum of squared Euclidean norms of its
columns. -/
theorem frobenius_norm_sq_eq_sum_norm_matrixCol {N ns : ℕ} (M : Matrix (Fin N) (Fin ns) ℝ) :
    ‖M‖ ^ 2 = ∑ j : Fin ns, ‖matrixCol M j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (sq (M i j)).symm

/-- Quadratic data matrix `W ∈ ℝ^{(m(m+1)/2) × ns}` stacking `Z_j ⊗ Z_j` as its columns. -/
noncomputable def quadDataMatrix {m ns : ℕ} (Z : Fin ns → EuclideanSpace ℝ (Fin m)) :
    Matrix (TauCeti.upperTriangle m) (Fin ns) ℝ :=
  Matrix.of fun idx j ↦ (nonRedundantKron (Z j)).ofLp idx

theorem quadDataMatrix_def {m ns : ℕ} (Z : Fin ns → EuclideanSpace ℝ (Fin m)) :
    quadDataMatrix Z = Matrix.of fun idx j ↦ (nonRedundantKron (Z j)).ofLp idx := rfl

@[simp, grind =]
theorem quadDataMatrix_apply {m ns : ℕ} (Z : Fin ns → EuclideanSpace ℝ (Fin m))
    (idx : TauCeti.upperTriangle m) (j : Fin ns) :
    quadDataMatrix Z idx j = (nonRedundantKron (Z j)).ofLp idx := rfl

/-- Column `j` of `Vbar * quadDataMatrix Z` equals `matCLM Vbar (nonRedundantKron (Z j))`. -/
theorem matrixCol_mul_quadDataMatrix {N m ns : ℕ}
    (Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ)
    (Z : Fin ns → EuclideanSpace ℝ (Fin m)) (j : Fin ns) :
    matrixCol (Vbar * quadDataMatrix Z) j = matCLM Vbar (nonRedundantKron (Z j)) := by
  ext i
  simp [Matrix.mul_apply, mulVec, dotProduct]

/-- Unregularized quadratic manifold data-fit objective
`J(V, Vbar, Z) := ∑_j ‖y_j - V z_j - Vbar (z_j ⊗ z_j)‖_2^2`. -/
noncomputable def quadLearningObj {N m ns : ℕ} (Y : Matrix (Fin N) (Fin ns) ℝ)
    (V : Matrix (Fin N) (Fin m) ℝ) (Z : Fin ns → EuclideanSpace ℝ (Fin m))
    (Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ) : ℝ :=
  ∑ j : Fin ns, ‖matrixCol Y j - matCLM V (Z j) - matCLM Vbar (nonRedundantKron (Z j))‖ ^ 2

theorem quadLearningObj_def {N m ns : ℕ} (Y : Matrix (Fin N) (Fin ns) ℝ)
    (V : Matrix (Fin N) (Fin m) ℝ) (Z : Fin ns → EuclideanSpace ℝ (Fin m))
    (Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ) :
    quadLearningObj Y V Z Vbar =
      ∑ j : Fin ns,
        ‖matrixCol Y j - matCLM V (Z j) - matCLM Vbar (nonRedundantKron (Z j))‖ ^ 2 := rfl

/-- Tikhonov-regularized quadratic manifold learning objective
`J(V, Vbar, Z) + γ * ‖Vbar‖_F^2`. -/
noncomputable def regQuadLearningObj {N m ns : ℕ} (Y : Matrix (Fin N) (Fin ns) ℝ)
    (V : Matrix (Fin N) (Fin m) ℝ) (Z : Fin ns → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ) : ℝ :=
  quadLearningObj Y V Z Vbar + γ * ‖Vbar‖ ^ 2

theorem regQuadLearningObj_def {N m ns : ℕ} (Y : Matrix (Fin N) (Fin ns) ℝ)
    (V : Matrix (Fin N) (Fin m) ℝ) (Z : Fin ns → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ) :
    regQuadLearningObj Y V Z γ Vbar = quadLearningObj Y V Z Vbar + γ * ‖Vbar‖ ^ 2 := rfl

/-- Frobenius-norm reformulation of `quadLearningObj`: when reduced coordinates are given by linear
projection `Z j = Vᵀ y_j`, the sum of squared snapshot errors equals
`‖(1 - V * Vᵀ) * Y - Vbar * quadDataMatrix Z‖_F^2`. -/
theorem quadLearningObj_eq_frobenius_sq {N m ns : ℕ} (Y : Matrix (Fin N) (Fin ns) ℝ)
    (V : Matrix (Fin N) (Fin m) ℝ) {Z : Fin ns → EuclideanSpace ℝ (Fin m)}
    (hZ : ∀ j, Z j = matCLM Vᵀ (matrixCol Y j))
    (Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ) :
    quadLearningObj Y V Z Vbar = ‖(1 - V * Vᵀ) * Y - Vbar * quadDataMatrix Z‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_norm_matrixCol, quadLearningObj_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  have hSubCol : matrixCol ((1 - V * Vᵀ) * Y - Vbar * quadDataMatrix Z) j =
      matrixCol ((1 - V * Vᵀ) * Y) j - matrixCol (Vbar * quadDataMatrix Z) j := by
    ext i
    rfl
  rw [hSubCol, matrixCol_mul, matrixCol_mul_quadDataMatrix, matCLM_sub, matCLM_one,
    sub_apply, ContinuousLinearMap.id_apply, matCLM_mul_apply, ← hZ j]

/-- For strictly positive regularization `γ > 0`, the normal matrix `W * Wᵀ + γ • 1` is symmetric
positive definite. -/
theorem posDef_quadNormalMatrix {m ns : ℕ}
    (W : Matrix (TauCeti.upperTriangle m) (Fin ns) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (W * Wᵀ + γ • (1 : Matrix (TauCeti.upperTriangle m) (TauCeti.upperTriangle m) ℝ)).PosDef := by
  have hHerm : (W * Wᵀ + γ • 1).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (by simp [Matrix.IsSymm])
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hSplit : star x ⬝ᵥ ((W * Wᵀ + γ • 1) *ᵥ x) =
      (Wᵀ *ᵥ x) ⬝ᵥ (Wᵀ *ᵥ x) + γ * (x ⬝ᵥ x) := by
    rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose]
  rw [hSplit]
  have hGramNonneg : 0 ≤ (Wᵀ *ᵥ x) ⬝ᵥ (Wᵀ *ᵥ x) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hx
  have hNormPos : 0 < x ⬝ᵥ x :=
    Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨idx, Finset.mem_univ idx, mul_self_pos.mpr hidx⟩
  exact add_pos_of_nonneg_of_pos hGramNonneg (mul_pos hγ hNormPos)

/-- Invertibility (`IsUnit`) of the regularized normal matrix `W * Wᵀ + γ • 1` for `γ > 0`. -/
theorem isUnit_quadNormalMatrix {m ns : ℕ}
    (W : Matrix (TauCeti.upperTriangle m) (Fin ns) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    IsUnit (W * Wᵀ + γ • (1 : Matrix (TauCeti.upperTriangle m) (TauCeti.upperTriangle m) ℝ)) :=
  (posDef_quadNormalMatrix W hγ).isUnit

/-- Right inverse identity `(W * Wᵀ + γ • 1) * (W * Wᵀ + γ • 1)⁻¹ = 1` for `γ > 0`. -/
theorem quadNormalMatrix_mul_inv {m ns : ℕ}
    (W : Matrix (TauCeti.upperTriangle m) (Fin ns) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (W * Wᵀ + γ • 1) * (W * Wᵀ + γ • 1)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((isUnit_quadNormalMatrix W hγ).map Matrix.detMonoidHom)

/-- Left inverse identity `(W * Wᵀ + γ • 1)⁻¹ * (W * Wᵀ + γ • 1) = 1` for `γ > 0`. -/
theorem inv_mul_quadNormalMatrix {m ns : ℕ}
    (W : Matrix (TauCeti.upperTriangle m) (Fin ns) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (W * Wᵀ + γ • 1)⁻¹ * (W * Wᵀ + γ • 1) = 1 :=
  Matrix.nonsing_inv_mul _ ((isUnit_quadNormalMatrix W hγ).map Matrix.detMonoidHom)

/-- Explicit ridge-regression solution
`Vbar* := (1 - V * Vᵀ) * Y * Wᵀ * (W * Wᵀ + γ • 1)⁻¹` for the quadratic manifold matrix. -/
noncomputable def quadLearningSol {N m ns : ℕ} (Y : Matrix (Fin N) (Fin ns) ℝ)
    (V : Matrix (Fin N) (Fin m) ℝ) (W : Matrix (TauCeti.upperTriangle m) (Fin ns) ℝ)
    (γ : ℝ) : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ :=
  (1 - V * Vᵀ) * Y * Wᵀ * (W * Wᵀ + γ • 1)⁻¹

theorem quadLearningSol_def {N m ns : ℕ} (Y : Matrix (Fin N) (Fin ns) ℝ)
    (V : Matrix (Fin N) (Fin m) ℝ) (W : Matrix (TauCeti.upperTriangle m) (Fin ns) ℝ)
    (γ : ℝ) :
    quadLearningSol Y V W γ = (1 - V * Vᵀ) * Y * Wᵀ * (W * Wᵀ + γ • 1)⁻¹ := rfl

/-- **Orthogonality property**: when `V` has orthonormal columns (`Vᵀ * V = 1`), every column of
`quadLearningSol Y V W γ` lies in the orthogonal complement of `colspan(V)`, so
`Vᵀ * quadLearningSol Y V W γ = 0`. -/
theorem transpose_mul_quadLearningSol_eq_zero {N m ns : ℕ}
    (Y : Matrix (Fin N) (Fin ns) ℝ) {V : Matrix (Fin N) (Fin m) ℝ} (hV : Vᵀ * V = 1)
    (W : Matrix (TauCeti.upperTriangle m) (Fin ns) ℝ) (γ : ℝ) :
    Vᵀ * quadLearningSol Y V W γ = 0 := by
  have hProj : Vᵀ * (1 - V * Vᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hV, Matrix.one_mul, sub_self]
  calc
    Vᵀ * quadLearningSol Y V W γ
      = (Vᵀ * (1 - V * Vᵀ)) * (Y * Wᵀ * (W * Wᵀ + γ • 1)⁻¹) := by
          simp only [quadLearningSol_def, Matrix.mul_assoc]
    _ = 0 := by rw [hProj, Matrix.zero_mul]

/-- First-order normal equation `((1 - V * Vᵀ) * Y - Vbar* * W) * Wᵀ = γ • Vbar*` satisfied by
`Vbar* = quadLearningSol Y V W γ` whenever `γ > 0`. -/
theorem quadLearningSol_normal_eq {N m ns : ℕ} (Y : Matrix (Fin N) (Fin ns) ℝ)
    (V : Matrix (Fin N) (Fin m) ℝ) (W : Matrix (TauCeti.upperTriangle m) (Fin ns) ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    ((1 - V * Vᵀ) * Y - quadLearningSol Y V W γ * W) * Wᵀ =
      γ • quadLearningSol Y V W γ := by
  let Vstar := quadLearningSol Y V W γ
  have hMul : Vstar * (W * Wᵀ + γ • 1) = (1 - V * Vᵀ) * Y * Wᵀ := by
    calc
      Vstar * (W * Wᵀ + γ • 1)
        = (1 - V * Vᵀ) * Y * Wᵀ * ((W * Wᵀ + γ • 1)⁻¹ * (W * Wᵀ + γ • 1)) := by
            simp only [Vstar, quadLearningSol_def, Matrix.mul_assoc]
      _ = (1 - V * Vᵀ) * Y * Wᵀ := by
            rw [inv_mul_quadNormalMatrix W hγ, Matrix.mul_one]
  have hExpand : Vstar * (W * Wᵀ + γ • 1) = Vstar * W * Wᵀ + γ • Vstar := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_one]
  rw [Matrix.sub_mul, ← hMul, hExpand, add_sub_cancel_left]

private lemma frobenius_inner_mul_right {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι μ ℝ) (B : Matrix ι κ ℝ) (W : Matrix κ μ ℝ) :
    ⟪A, B * W⟫_ℝ = ⟪A * Wᵀ, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Exact quadratic decomposition of the regularized learning objective**: for `γ > 0`,
`Z j = Vᵀ y_j`, and `W = quadDataMatrix Z`, the regularized objective at any matrix `Vbar` splits
into its minimum value at `Vbar* = quadLearningSol Y V W γ` plus the strictly convex quadratic
excess `‖(Vbar - Vbar*) * W‖_F^2 + γ * ‖Vbar - Vbar*‖_F^2`. -/
theorem regQuadLearningObj_eq_add_sq {N m ns : ℕ} (Y : Matrix (Fin N) (Fin ns) ℝ)
    (V : Matrix (Fin N) (Fin m) ℝ) {Z : Fin ns → EuclideanSpace ℝ (Fin m)}
    (hZ : ∀ j, Z j = matCLM Vᵀ (matrixCol Y j)) {γ : ℝ} (hγ : 0 < γ)
    (Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ) :
    let W := quadDataMatrix Z
    let Vstar := quadLearningSol Y V W γ
    regQuadLearningObj Y V Z γ Vbar =
      regQuadLearningObj Y V Z γ Vstar + ‖(Vbar - Vstar) * W‖ ^ 2 + γ * ‖Vbar - Vstar‖ ^ 2 := by
  intro W Vstar
  let R := (1 - V * Vᵀ) * Y
  let Δ := Vbar - Vstar
  rw [regQuadLearningObj_def, regQuadLearningObj_def,
    quadLearningObj_eq_frobenius_sq Y V hZ Vbar,
    quadLearningObj_eq_frobenius_sq Y V hZ Vstar]
  have hDiff : R - Vbar * W = (R - Vstar * W) - Δ * W := by
    simp only [R, Δ, Matrix.sub_mul]
    abel
  have hSum : Vbar = Vstar + Δ := by
    simp only [Δ]
    abel
  have hFit : ‖(R - Vstar * W) - Δ * W‖ ^ 2 =
      ‖R - Vstar * W‖ ^ 2 - 2 * ⟪R - Vstar * W, Δ * W⟫_ℝ + ‖Δ * W‖ ^ 2 :=
    norm_sub_sq_real (R - Vstar * W) (Δ * W)
  have hReg : ‖Vstar + Δ‖ ^ 2 = ‖Vstar‖ ^ 2 + 2 * ⟪Vstar, Δ⟫_ℝ + ‖Δ‖ ^ 2 :=
    norm_add_sq_real Vstar Δ
  have hOrth : ⟪R - Vstar * W, Δ * W⟫_ℝ = γ * ⟪Vstar, Δ⟫_ℝ := by
    rw [frobenius_inner_mul_right,
      show (R - Vstar * W) * Wᵀ = γ • Vstar from quadLearningSol_normal_eq Y V W hγ,
      Matrix.frobenius_inner_smul_left, conj_trivial]
  change ‖R - Vbar * W‖ ^ 2 + γ * ‖Vbar‖ ^ 2 =
    (‖R - Vstar * W‖ ^ 2 + γ * ‖Vstar‖ ^ 2) + ‖Δ * W‖ ^ 2 + γ * ‖Δ‖ ^ 2
  rw [hDiff, hFit]
  conv_lhs => enter [2, 2, 1]; rw [hSum]
  rw [hReg, hOrth]
  ring

/-- **Global optimality and uniqueness of `quadLearningSol`**: for `γ > 0` and
`Z j = Vᵀ y_j`, `quadLearningSol Y V (quadDataMatrix Z) γ` is the unique global minimizer of
`regQuadLearningObj Y V Z γ`. -/
theorem quadLearningSol_isUniqueMinimizer {N m ns : ℕ} (Y : Matrix (Fin N) (Fin ns) ℝ)
    (V : Matrix (Fin N) (Fin m) ℝ) {Z : Fin ns → EuclideanSpace ℝ (Fin m)}
    (hZ : ∀ j, Z j = matCLM Vᵀ (matrixCol Y j)) {γ : ℝ} (hγ : 0 < γ)
    (Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ) :
    let W := quadDataMatrix Z
    let Vstar := quadLearningSol Y V W γ
    regQuadLearningObj Y V Z γ Vstar ≤ regQuadLearningObj Y V Z γ Vbar ∧
      (regQuadLearningObj Y V Z γ Vbar = regQuadLearningObj Y V Z γ Vstar ↔ Vbar = Vstar) := by
  intro W Vstar
  have hDecomp := regQuadLearningObj_eq_add_sq Y V hZ hγ Vbar
  dsimp only at hDecomp
  have hNonneg1 : 0 ≤ ‖(Vbar - Vstar) * W‖ ^ 2 := sq_nonneg _
  have hNonneg2 : 0 ≤ γ * ‖Vbar - Vstar‖ ^ 2 := mul_nonneg hγ.le (sq_nonneg _)
  refine ⟨by linarith, ⟨fun hEq ↦ ?_, fun hEq ↦ by rw [hEq]⟩⟩
  have hZeroReg : γ * ‖Vbar - Vstar‖ ^ 2 = 0 := by linarith
  have hNormSq : ‖Vbar - Vstar‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hZeroReg).resolve_left hγ.ne'
  have hNorm : ‖Vbar - Vstar‖ = 0 := sq_eq_zero_iff.mp hNormSq
  exact sub_eq_zero.mp (norm_eq_zero.mp hNorm)

/-- Combined orthogonality and unique-global-minimizer guarantee for the POD-projected quadratic
manifold learning pipeline (`Vᵀ * V = 1`, `Z j = Vᵀ y_j`, `γ > 0`). -/
theorem quadLearningSol_orthog_and_isUniqueMinimizer {N m ns : ℕ}
    (Y : Matrix (Fin N) (Fin ns) ℝ) {V : Matrix (Fin N) (Fin m) ℝ} (hV : Vᵀ * V = 1)
    {Z : Fin ns → EuclideanSpace ℝ (Fin m)}
    (hZ : ∀ j, Z j = matCLM Vᵀ (matrixCol Y j)) {γ : ℝ} (hγ : 0 < γ) :
    let W := quadDataMatrix Z
    let Vstar := quadLearningSol Y V W γ
    Vᵀ * Vstar = 0 ∧
      ∀ Vbar, regQuadLearningObj Y V Z γ Vstar ≤ regQuadLearningObj Y V Z γ Vbar ∧
        (regQuadLearningObj Y V Z γ Vbar = regQuadLearningObj Y V Z γ Vstar ↔ Vbar = Vstar) :=
  ⟨transpose_mul_quadLearningSol_eq_zero Y hV (quadDataMatrix Z) γ,
    fun Vbar ↦ quadLearningSol_isUniqueMinimizer Y V hZ hγ Vbar⟩

end RegularizedQuadraticLearning

/-! ### 4. Motivating example: conventional Galerkin quadratic ROM and energy violation -/

section MotivatingGalerkinROM

/-- Right-hand side vector field
`Vᵀ A yRef + Vᵀ A V z + Vᵀ A Vbar (z ⊗ z)` of the conventional Galerkin quadratic reduced-order
model for a linear full-order system `ẏ = A y`. -/
noncomputable def galerkinQuadRomVec {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (yRef : EuclideanSpace ℝ (Fin N)) (V : Matrix (Fin N) (Fin m) ℝ)
    (Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  matCLM (Vᵀ * A) yRef + matCLM (Vᵀ * A * V) z + matCLM (Vᵀ * A * Vbar) (nonRedundantKron z)

theorem galerkinQuadRomVec_def {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (yRef : EuclideanSpace ℝ (Fin N)) (V : Matrix (Fin N) (Fin m) ℝ)
    (Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    galerkinQuadRomVec A yRef V Vbar z =
      matCLM (Vᵀ * A) yRef + matCLM (Vᵀ * A * V) z +
        matCLM (Vᵀ * A * Vbar) (nonRedundantKron z) := rfl

/-- Expansion `Vᵀ A Γ_Q(z) = galerkinQuadRomVec A yRef V Vbar z`. -/
theorem matCLM_transpose_mul_quadApproxMap {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (yRef : EuclideanSpace ℝ (Fin N)) (V : Matrix (Fin N) (Fin m) ℝ)
    (Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    matCLM Vᵀ (matCLM A (quadApproxMap yRef V Vbar z)) =
      galerkinQuadRomVec A yRef V Vbar z := by
  simp only [quadApproxMap_def, galerkinQuadRomVec_def, map_add, matCLM_mul_apply]

/-- **Derivation of the conventional Galerkin quadratic ROM**: when `Vᵀ * V = 1` and
`Vᵀ * Vbar = 0`, Galerkin orthogonality `Vᵀ (d/dt Γ_Q(z(t)) - A Γ_Q(z(t))) = 0` for a
differentiable reduced trajectory `z` is equivalent to the reduced ODE
`deriv z t = galerkinQuadRomVec A yRef V Vbar (z t)`. -/
theorem galerkinQuadRom_iff_galerkin_orthog {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (yRef : EuclideanSpace ℝ (Fin N)) {V : Matrix (Fin N) (Fin m) ℝ}
    {Vbar : Matrix (Fin N) (TauCeti.upperTriangle m) ℝ}
    (hV : Vᵀ * V = 1) (hOrth : Vᵀ * Vbar = 0)
    {z : ℝ → EuclideanSpace ℝ (Fin m)} (hz : Differentiable ℝ z) :
    (∀ t, matCLM Vᵀ (deriv (quadApproxMap yRef V Vbar ∘ z) t -
        matCLM A (quadApproxMap yRef V Vbar (z t))) = 0) ↔
      ∀ t, deriv z t = galerkinQuadRomVec A yRef V Vbar (z t) := by
  refine forall_congr' fun t ↦ ?_
  have hDiffQ : DifferentiableAt ℝ (quadApproxMap yRef V Vbar) (z t) :=
    (contDiff_quadApproxMap yRef V Vbar).differentiable (by simp) (z t)
  have hDeriv : deriv (quadApproxMap yRef V Vbar ∘ z) t =
      matCLM (jacobianMatrix (quadApproxMap yRef V Vbar) (z t)) (deriv z t) :=
    (hasDerivAt_comp_matCLM_jacobian hDiffQ (hz t).hasDerivAt).deriv
  rw [hDeriv, map_sub, ← matCLM_mul_apply,
    transpose_mul_jacobianMatrix_quadApproxMap yRef hV hOrth (z t),
    matCLM_one, ContinuousLinearMap.id_apply, matCLM_transpose_mul_quadApproxMap, sub_eq_zero]

/-- Canonical index equivalence `Fin 2 ⊕ Fin 2 ≃ Fin 4` identifying block phase-space coordinates
`(q₁, q₂, p₁, p₂)` with `Fin 4`. -/
def phaseEquiv4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := @finSumFinEquiv 2 2

/-- Canonical 4D Poisson structure matrix `J_4 ∈ ℝ^{4 × 4}` obtained from `canonicalJ 2` via
`phaseEquiv4 : Fin 2 ⊕ Fin 2 ≃ Fin 4`. -/
def harmonicOscJ4 : Matrix (Fin 4) (Fin 4) ℝ :=
  (canonicalJ 2).submatrix phaseEquiv4.symm phaseEquiv4.symm

/-- Canonical 4D harmonic oscillator Hamiltonian `H(q, p) = ½ (‖q‖^2 + ‖p‖^2) = ½ ‖y‖^2` on
`EuclideanSpace ℝ (Fin 4)`, transported from `sepQuadHamiltonian 1 1`. -/
noncomputable def harmonicOscHam4 (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  sepQuadHamiltonian 1 1 (WithLp.toLp 2 (y.ofLp ∘ phaseEquiv4))

private lemma phaseEquiv4_inl_zero : phaseEquiv4 (Sum.inl 0) = 0 := by decide
private lemma phaseEquiv4_inl_one : phaseEquiv4 (Sum.inl 1) = 1 := by decide
private lemma phaseEquiv4_inr_zero : phaseEquiv4 (Sum.inr 0) = 2 := by decide
private lemma phaseEquiv4_inr_one : phaseEquiv4 (Sum.inr 1) = 3 := by decide
private lemma phaseEquiv4_symm_zero : phaseEquiv4.symm 0 = Sum.inl 0 := by decide
private lemma phaseEquiv4_symm_one : phaseEquiv4.symm 1 = Sum.inl 1 := by decide
private lemma phaseEquiv4_symm_two : phaseEquiv4.symm 2 = Sum.inr 0 := by decide
private lemma phaseEquiv4_symm_three : phaseEquiv4.symm 3 = Sum.inr 1 := by decide

/-- Explicit norm formula `harmonicOscHam4 y = (1 / 2) * ‖y‖ ^ 2`. -/
theorem harmonicOscHam4_eq_half_norm_sq (y : EuclideanSpace ℝ (Fin 4)) :
    harmonicOscHam4 y = (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  let yQP : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 (y.ofLp ∘ phaseEquiv4)
  have hPair : yQP = pairQP (fstQ 2 yQP) (sndP 2 yQP) := (pairQP_fstQ_sndP yQP).symm
  rw [harmonicOscHam4, show WithLp.toLp 2 (y.ofLp ∘ phaseEquiv4) = yQP from rfl]
  conv_lhs => rw [hPair]
  rw [sepQuadHamiltonian_pairQP, matCLM_one, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two, Fin.sum_univ_four, fstQ_ofLp, sndP_ofLp, yQP,
    Function.comp_apply, phaseEquiv4_inl_zero, phaseEquiv4_inl_one,
    phaseEquiv4_inr_zero, phaseEquiv4_inr_one]
  ring

/-- Skew-symmetry `harmonicOscJ4ᵀ = -harmonicOscJ4` of the 4D Poisson matrix. -/
theorem harmonicOscJ4_transpose : harmonicOscJ4ᵀ = -harmonicOscJ4 := by
  ext i j
  have h := congrArg (fun M : Matrix _ _ ℝ ↦ M (phaseEquiv4.symm i) (phaseEquiv4.symm j))
    (canonicalJ_transpose 2)
  simpa [harmonicOscJ4] using h

/-- Exact gradient `∇ harmonicOscHam4 y = y`, so `matCLM harmonicOscJ4 y` is the canonical
Hamiltonian vector field `J_4 ∇H(y)` of the 4D harmonic oscillator. -/
theorem hasGradientAt_harmonicOscHam4 (y : EuclideanSpace ℝ (Fin 4)) :
    HasGradientAt harmonicOscHam4 y y := by
  have hEq : harmonicOscHam4 = fun w : EuclideanSpace ℝ (Fin 4) ↦ (1 / 2 : ℝ) * ⟪w, w⟫_ℝ := by
    funext w
    rw [harmonicOscHam4_eq_half_norm_sq, real_inner_self_eq_norm_sq]
  rw [hEq, hasGradientAt_iff_hasFDerivAt]
  have hInner := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
  refine (hInner.const_smul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, id_eq, smul_eq_mul, real_inner_comm v y]
  ring

/-- **Energy non-conservation of the conventional Galerkin quadratic ROM**: for the 4D canonical
harmonic oscillator (`A = harmonicOscJ4`, `H = harmonicOscHam4`, whose FOM `ẏ = J_4 ∇H(y)`
conserves `H` identically), there exist an explicit orthonormal basis matrix
`V : Matrix (Fin 4) (Fin 2) ℝ` (`Vᵀ * V = 1`), a nonzero quadratic manifold matrix `Vbar ≠ 0`
in its orthogonal complement (`Vᵀ * Vbar = 0`), and a reduced state `z ∈ ℝ^2` such that the
directional derivative of `H ∘ Γ_Q` along `galerkinQuadRomVec A 0 V Vbar z` equals `3 ≠ 0`;
consequently, no trajectory of the Galerkin quadratic ROM starting at `z` conserves the FOM
Hamiltonian energy `H ∘ Γ_Q`. -/
theorem exists_galerkinQuadRom_not_conserving_energy :
    ∃ (V : Matrix (Fin 4) (Fin 2) ℝ)
      (Vbar : Matrix (Fin 4) (TauCeti.upperTriangle 2) ℝ)
      (z : EuclideanSpace ℝ (Fin 2)),
      Vᵀ * V = 1 ∧
      Vbar ≠ 0 ∧
      Vᵀ * Vbar = 0 ∧
      fderiv ℝ (harmonicOscHam4 ∘ quadApproxMap 0 V Vbar) z
        (galerkinQuadRomVec harmonicOscJ4 0 V Vbar z) ≠ 0 ∧
      ∀ zTraj : ℝ → EuclideanSpace ℝ (Fin 2),
        zTraj 0 = z →
        (∀ t, HasDerivAt zTraj (galerkinQuadRomVec harmonicOscJ4 0 V Vbar (zTraj t)) t) →
        ∃ t, harmonicOscHam4 (quadApproxMap 0 V Vbar (zTraj t)) ≠
          harmonicOscHam4 (quadApproxMap 0 V Vbar (zTraj 0)) := by
  let V : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun (i : Fin 4) (j : Fin 2) ↦ if i.val = j.val then 1 else 0
  let idx00 : TauCeti.upperTriangle 2 := ⟨(0, 0), le_rfl⟩
  let Vbar : Matrix (Fin 4) (TauCeti.upperTriangle 2) ℝ :=
    Matrix.of fun (i : Fin 4) (idx : TauCeti.upperTriangle 2) ↦
      if i = 2 then (if idx = idx00 then 1 else 0) else 0
  let z : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then 1 else 0
  have hV : Vᵀ * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_four]
  have hVbarNe : Vbar ≠ 0 := by
    intro hZero
    have hEntry := congrArg (fun M : Matrix _ _ ℝ ↦ M 2 idx00) hZero
    simp [Vbar] at hEntry
  have hOrth : Vᵀ * Vbar = 0 := by
    ext j idx
    fin_cases j <;>
      simp [V, Vbar, Matrix.mul_apply]
  have hVbarMul : ∀ (u : EuclideanSpace ℝ (TauCeti.upperTriangle 2)) (i : Fin 4),
      (matCLM Vbar u).ofLp i = if i = 2 then u.ofLp idx00 else 0 := by
    intro u i
    fin_cases i <;>
      simp [Vbar, mulVec, dotProduct]
  let Γ := quadApproxMap 0 V Vbar
  let w := galerkinQuadRomVec harmonicOscJ4 0 V Vbar z
  have hGammaZ : Γ z = WithLp.toLp 2 (fun i : Fin 4 ↦ if i = 0 ∨ i = 2 then 1 else 0) := by
    ext i
    simp only [Γ, quadApproxMap_def, zero_add, PiLp.add_apply, hVbarMul]
    fin_cases i <;>
      simp [V, z, idx00, mulVec, dotProduct]
  have hw : w = z := by
    have hJ4 : ∀ i : Fin 4,
        (matCLM harmonicOscJ4 (Γ z)).ofLp i = if i = 0 then 1 else if i = 2 then -1 else 0 := by
      intro i
      rw [hGammaZ]
      fin_cases i <;>
        simp [harmonicOscJ4, canonicalJ_def, mulVec, dotProduct, Fin.sum_univ_four,
          phaseEquiv4_symm_zero, phaseEquiv4_symm_one,
          phaseEquiv4_symm_two, phaseEquiv4_symm_three]
    have hWexp : w = matCLM Vᵀ (matCLM harmonicOscJ4 (Γ z)) :=
      (matCLM_transpose_mul_quadApproxMap harmonicOscJ4 0 V Vbar z).symm
    rw [hWexp]
    ext j
    fin_cases j <;>
      simp [V, z, mulVec, dotProduct, Fin.sum_univ_four, hJ4, Function.swap]
  have hJacW : matCLM (jacobianMatrix Γ z) w =
      WithLp.toLp 2 (fun i : Fin 4 ↦ if i = 0 then 1 else if i = 2 then 2 else 0) := by
    rw [jacobianMatrix_quadApproxMap, hw, matCLM_add, add_apply,
      matCLM_mul_apply, matCLM_kronDerivMatrix_self]
    ext i
    simp only [PiLp.add_apply, hVbarMul]
    fin_cases i <;>
      simp [V, z, idx00, mulVec, dotProduct]
  have hFDerivGamma : HasFDerivAt Γ (matCLM (jacobianMatrix Γ z)) z := by
    rw [jacobianMatrix_quadApproxMap]
    exact hasFDerivAt_quadApproxMap 0 V Vbar z
  have hComp : HasFDerivAt (harmonicOscHam4 ∘ Γ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4)) (Γ z)).comp
        (matCLM (jacobianMatrix Γ z))) z :=
    (hasGradientAt_harmonicOscHam4 (Γ z)).hasFDerivAt.comp z hFDerivGamma
  have hVal : fderiv ℝ (harmonicOscHam4 ∘ Γ) z w = 3 := by
    rw [hComp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    rw [hGammaZ, hJacW]
    simp [PiLp.inner_apply, Fin.sum_univ_four]
    norm_num
  have hNeZero : fderiv ℝ (harmonicOscHam4 ∘ Γ) z w ≠ 0 := by
    rw [hVal]
    norm_num
  refine ⟨V, Vbar, z, hV, hVbarNe, hOrth, hNeZero, ?_⟩
  intro zTraj hz0 hzDeriv
  by_contra hConst
  push Not at hConst
  have hTrajDeriv : HasDerivAt ((harmonicOscHam4 ∘ Γ) ∘ zTraj)
      (fderiv ℝ (harmonicOscHam4 ∘ Γ) z w) 0 := by
    have hzAt0 : HasDerivAt zTraj w 0 := by simpa [hz0, w] using hzDeriv 0
    have hCompAt0 : DifferentiableAt ℝ (harmonicOscHam4 ∘ Γ) (zTraj 0) := by
      rw [hz0]
      exact hComp.differentiableAt
    simpa [hz0] using hCompAt0.hasFDerivAt.comp_hasDerivAt 0 hzAt0
  have hZeroDeriv : HasDerivAt ((harmonicOscHam4 ∘ Γ) ∘ zTraj) 0 0 := by
    have hEqConst : (harmonicOscHam4 ∘ Γ) ∘ zTraj =
        fun _ : ℝ ↦ harmonicOscHam4 (Γ (zTraj 0)) := by
      funext t
      exact hConst t
    rw [hEqConst]
    exact hasDerivAt_const 0 (harmonicOscHam4 (Γ (zTraj 0)))
  exact hNeZero (hTrajDeriv.unique hZeroDeriv)

end MotivatingGalerkinROM

end Papers.arxiv_2305_15490
