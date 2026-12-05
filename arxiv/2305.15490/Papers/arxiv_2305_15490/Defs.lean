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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Canonical Hamiltonian Systems and Linear Symplectic Model Reduction

This module formalizes the phase-space geometry, full-order Hamiltonian dynamical systems, and
linear symplectic subspace model reduction from Sections 2.1, 2.2, and 3.2 of Sharma, Mu,
Buchfink, Geelen, Glas, and Kramer (`arXiv:2305.15490`, `arXiv:2305.15490v2`), verified
under standard Lean axioms:

1. **Euclidean phase-space splitting and Jacobian calculus**: canonical orthogonal projections
   `fstQ`, `sndP` and block pairing `pairQP` between `EuclideanSpace ℝ (Fin n)` and
   `EuclideanSpace ℝ (Fin n ⊕ Fin n)`, continuous linear matrix operators `matCLM`, and the
   Jacobian matrix `jacobianMatrix` with Fréchet and `gradient` chain rules.
2. **Noncanonical and canonical Hamiltonian FOMs** (`\label{eq:noncan}`, `\label{eq:HFOM}`,
   `\label{eq:FOM_general}`, `\label{eq:quad_sep_Ham}`, `\label{eq:lin_sep_Ham_sys}`):
   the canonical Poisson matrix `canonicalJ n = Matrix.fromBlocks 0 1 (-1) 0` (bridged to
   `-Matrix.J (Fin n) ℝ`), exact energy conservation, symplecticity of smooth Hamiltonian flows,
   Darboux congruence reduction of noncanonical systems with invertible skew-symmetric structure
   matrix `S` (Section 3.2, Remark 1), separable quadratic Hamiltonians, and the model-reduction
   residual `morResidual` (`\label{eq:mor_residual}`).
3. **Linear symplectic lift, proper symplectic decomposition, and cotangent lift**
   (`\label{eq:linear_approximation}`, `\label{eq:sympl_inv}`, `\label{eq:Hr_linear_subs}`,
   `\label{eq:Hr_linear}`, `\label{eq:PSD}`, `\label{alg:cotangent_lift}`,
   `\label{eq:basis_cotan_lift}`): the symplectic Stiefel manifold `symplecticStiefel`, the
   symplectic inverse `symplecticInv`, derivation of the canonical Hamiltonian LSL-ROM, the
   Frobenius proper symplectic decomposition objective, and the block-diagonal cotangent lift
   basis `cotangentLiftBasis` together with rectangular sorted orthogonal SVD snapshot
   factorizations across arbitrary dimensions `n` and `n_s`.

## Main declarations

- `Papers.«arxiv-2305.15490».fstQ`, `Papers.«arxiv-2305.15490».sndP`,
  `Papers.«arxiv-2305.15490».pairQP`, `Papers.«arxiv-2305.15490».matCLM`,
  `Papers.«arxiv-2305.15490».jacobianMatrix`
- `Papers.«arxiv-2305.15490».canonicalJ`, `Papers.«arxiv-2305.15490».noncanonicalHamVec`,
  `Papers.«arxiv-2305.15490».canonicalHamVec`, `Papers.«arxiv-2305.15490».sepQuadHamiltonian`,
  `Papers.«arxiv-2305.15490».morResidual`
- `Papers.«arxiv-2305.15490».hamiltonian_conserved_of_noncanonical`,
  `Papers.«arxiv-2305.15490».hamiltonian_conserved_of_canonical`,
  `Papers.«arxiv-2305.15490».isSymplecticMatrix_flow_jacobian`,
  `Papers.«arxiv-2305.15490».exists_congruence_canonicalJ_of_skewSymm_isUnit`
- `Papers.«arxiv-2305.15490».IsSymplecticMatrix`, `Papers.«arxiv-2305.15490».symplecticStiefel`,
  `Papers.«arxiv-2305.15490».symplecticInv`, `Papers.«arxiv-2305.15490».lslMap`,
  `Papers.«arxiv-2305.15490».lslReducedHamiltonian`, `Papers.«arxiv-2305.15490».psdObjective`,
  `Papers.«arxiv-2305.15490».cotangentLiftBasis`, `Papers.«arxiv-2305.15490».extendedSnapshotMatrix`

## Source correspondence

- `main.tex` (`arXiv:2305.15490v2`):
  - Section 2.1 (`\label{sec:hamiltonian}`), `\label{eq:noncan}`, `\label{eq:HFOM}`:
    `canonicalJ`, `noncanonicalHamVec`, `canonicalHamVec`,
    `hamiltonian_conserved_of_noncanonical`, `hamiltonian_conserved_of_canonical`,
    `isSymplecticMatrix_flow_jacobian`.
  - Section 2.2 (`\label{sec:sympl_mor_lin_subspace}`), `\label{eq:linear_approximation}`,
    `\label{eq:sympl_inv}`, `\label{eq:Hr_linear_subs}`, `\label{eq:Hr_linear}`,
    `\label{eq:PSD}`, `\label{alg:cotangent_lift}`, `\label{eq:basis_cotan_lift}`:
    `IsSymplecticMatrix`, `symplecticStiefel`, `symplecticInv`, `symplecticInv_mul_self`,
    `symplecticInv_mul_canonicalJ`, `lslMap`, `lslReducedHamiltonian`, `lsl_rom_chain`,
    `lsl_galerkin_iff_rom`, `psdObjective`, `cotangentLiftBasis`,
    `isSymplecticMatrix_cotangentLiftBasis`, `symplecticInv_cotangentLiftBasis`,
    `extendedSnapshotMatrix`, `exists_svd_extendedSnapshotMatrix`.
  - Section 3.2 (`\label{subsec:problem_formulation}`), `\label{eq:FOM_general}`,
    `\label{eq:quad_sep_Ham}`, `\label{eq:lin_sep_Ham_sys}`, `\label{eq:mor_residual}`, Remark 1:
    `sepQuadHamiltonian`, `gradient_sepQuadHamiltonian`, `canonicalHamVec_sepQuadHamiltonian`,
    `morResidual`, `exists_congruence_canonicalJ_of_skewSymm_isUnit`,
    `hasDerivAt_canonical_of_congruence`.

-/

@[expose] public section

namespace Papers.arxiv_2305_15490

open Matrix
open scoped InnerProductSpace Matrix Gradient

/-! ### 1. Euclidean phase-space coordinates, matrix operators, and Jacobian calculus -/

section PhaseSpaceAndCalculus

/-- Continuous linear map induced on `EuclideanSpace ℝ` by a rectangular real matrix `A`. -/
noncomputable def matCLM {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix κ ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

theorem matCLM_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix κ ι ℝ) :
    matCLM A = (Matrix.toEuclideanLin A).toContinuousLinearMap := rfl

@[simp, grind =]
theorem matCLM_ofLp {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    (matCLM A x).ofLp = A *ᵥ x.ofLp := rfl

@[simp, grind =]
theorem matCLM_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (i : κ) :
    (matCLM A x).ofLp i = (A *ᵥ x.ofLp) i := rfl

@[simp]
theorem matCLM_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] :
    matCLM (0 : Matrix κ ι ℝ) = 0 := by
  ext x i
  simp [matCLM_def]

@[simp]
theorem matCLM_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matCLM (1 : Matrix ι ι ℝ) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by
  ext x i
  simp [matCLM_def]

@[simp]
theorem matCLM_neg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix κ ι ℝ) : matCLM (-A) = -matCLM A := by
  ext x i
  simp [matCLM_def]

theorem matCLM_add {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A B : Matrix κ ι ℝ) : matCLM (A + B) = matCLM A + matCLM B := by
  ext x i
  simp [matCLM_def]

theorem matCLM_sub {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A B : Matrix κ ι ℝ) : matCLM (A - B) = matCLM A - matCLM B := by
  ext x i
  simp [matCLM_def]

theorem matCLM_smul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (c : ℝ) (A : Matrix κ ι ℝ) : matCLM (c • A) = c • matCLM A := by
  ext x i
  simp [matCLM_def]

theorem matCLM_mul {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] (A : Matrix μ κ ℝ) (B : Matrix κ ι ℝ) :
    matCLM (A * B) = (matCLM A).comp (matCLM B) := by
  ext x i
  simp [matCLM_def, mulVec_mulVec]

@[simp]
theorem matCLM_mul_apply {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] (A : Matrix μ κ ℝ) (B : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    matCLM (A * B) x = matCLM A (matCLM B x) := by
  rw [matCLM_mul, ContinuousLinearMap.comp_apply]

theorem inner_matCLM_left {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ⟪matCLM A x, y⟫_ℝ = ⟪x, matCLM Aᵀ y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matCLM_apply, mulVec, dotProduct,
    transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem inner_matCLM_right {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ ι) :
    ⟪x, matCLM A y⟫_ℝ = ⟪matCLM Aᵀ x, y⟫_ℝ := by
  rw [real_inner_comm, inner_matCLM_left, real_inner_comm]

/-- Generalized position projection `y = (q, p) ↦ q` from `ℝ^{2n}` to `ℝ^n`. -/
noncomputable def fstQ (n : ℕ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  matCLM (Matrix.of fun (i : Fin n) (j : Fin n ⊕ Fin n) ↦ if j = Sum.inl i then 1 else 0)

/-- Generalized momentum projection `y = (q, p) ↦ p` from `ℝ^{2n}` to `ℝ^n`. -/
noncomputable def sndP (n : ℕ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  matCLM (Matrix.of fun (i : Fin n) (j : Fin n ⊕ Fin n) ↦ if j = Sum.inr i then 1 else 0)

/-- Canonical phase-space pairing `(q, p) ↦ (qᵀ, pᵀ)ᵀ` in `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def pairQP {n : ℕ} (q p : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim q.ofLp p.ofLp)

/-- Continuous linear map `(q, p) ↦ pairQP q p` on the product space. -/
noncomputable def pairQPCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun qp ↦ pairQP qp.1 qp.2
      map_add' := fun a b ↦ by
        ext k
        cases k <;> rfl
      map_smul' := fun c a ↦ by
        ext k
        cases k <;> rfl }

@[simp, grind =]
theorem pairQP_ofLp_inl {n : ℕ} (q p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (pairQP q p).ofLp (Sum.inl i) = q.ofLp i := rfl

@[simp, grind =]
theorem pairQP_ofLp_inr {n : ℕ} (q p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (pairQP q p).ofLp (Sum.inr i) = p.ofLp i := rfl

@[simp, grind =]
theorem fstQ_ofLp {n : ℕ} (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    (fstQ n y).ofLp i = y.ofLp (Sum.inl i) := by
  simp [fstQ, matCLM_def, Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem sndP_ofLp {n : ℕ} (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    (sndP n y).ofLp i = y.ofLp (Sum.inr i) := by
  simp [sndP, matCLM_def, Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem fstQ_pairQP {n : ℕ} (q p : EuclideanSpace ℝ (Fin n)) :
    fstQ n (pairQP q p) = q := by
  ext i
  exact fstQ_ofLp (pairQP q p) i

@[simp, grind =]
theorem sndP_pairQP {n : ℕ} (q p : EuclideanSpace ℝ (Fin n)) :
    sndP n (pairQP q p) = p := by
  ext i
  exact sndP_ofLp (pairQP q p) i

@[simp, grind =]
theorem pairQP_fstQ_sndP {n : ℕ} (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    pairQP (fstQ n y) (sndP n y) = y := by
  ext k
  cases k with
  | inl i => exact fstQ_ofLp y i
  | inr i => exact sndP_ofLp y i

@[simp]
theorem pairQP_zero (n : ℕ) : pairQP (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  ext k
  cases k <;> rfl

theorem pairQP_add {n : ℕ} (q₁ p₁ q₂ p₂ : EuclideanSpace ℝ (Fin n)) :
    pairQP (q₁ + q₂) (p₁ + p₂) = pairQP q₁ p₁ + pairQP q₂ p₂ :=
  (pairQPCLM n).map_add (q₁, p₁) (q₂, p₂)

theorem pairQP_sub {n : ℕ} (q₁ p₁ q₂ p₂ : EuclideanSpace ℝ (Fin n)) :
    pairQP (q₁ - q₂) (p₁ - p₂) = pairQP q₁ p₁ - pairQP q₂ p₂ :=
  (pairQPCLM n).map_sub (q₁, p₁) (q₂, p₂)

theorem pairQP_smul {n : ℕ} (c : ℝ) (q p : EuclideanSpace ℝ (Fin n)) :
    pairQP (c • q) (c • p) = c • pairQP q p :=
  (pairQPCLM n).map_smul c (q, p)

theorem pairQP_neg {n : ℕ} (q p : EuclideanSpace ℝ (Fin n)) :
    pairQP (-q) (-p) = -pairQP q p :=
  (pairQPCLM n).map_neg (q, p)

theorem pairQP_inj {n : ℕ} {q₁ p₁ q₂ p₂ : EuclideanSpace ℝ (Fin n)} :
    pairQP q₁ p₁ = pairQP q₂ p₂ ↔ q₁ = q₂ ∧ p₁ = p₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fstQ n) h, by simpa using congrArg (sndP n) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem inner_pairQP {n : ℕ} (q₁ p₁ q₂ p₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪pairQP q₁ p₁, pairQP q₂ p₂⟫_ℝ = ⟪q₁, q₂⟫_ℝ + ⟪p₁, p₂⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, pairQP_ofLp_inl, pairQP_ofLp_inr]

theorem norm_sq_pairQP {n : ℕ} (q p : EuclideanSpace ℝ (Fin n)) :
    ‖pairQP q p‖ ^ 2 = ‖q‖ ^ 2 + ‖p‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_pairQP]

theorem matCLM_fromBlocks_pairQP {n r : ℕ}
    (A B C D : Matrix (Fin n) (Fin r) ℝ) (q p : EuclideanSpace ℝ (Fin r)) :
    matCLM (Matrix.fromBlocks A B C D) (pairQP q p) =
      pairQP (matCLM A q + matCLM B p) (matCLM C q + matCLM D p) := by
  ext k
  cases k with
  | inl i => simp [matCLM_def, pairQP, Matrix.fromBlocks_mulVec]
  | inr i => simp [matCLM_def, pairQP, Matrix.fromBlocks_mulVec]

/-- Jacobian matrix `D f|_x ∈ ℝ^{κ × ι}` of a map between finite-dimensional Euclidean spaces,
defined canonically via `Matrix.toEuclideanLin.symm` applied to the Fréchet derivative `fderiv`. -/
noncomputable def jacobianMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    Matrix κ ι ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ f x).toLinearMap

theorem jacobianMatrix_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    jacobianMatrix f x = Matrix.toEuclideanLin.symm (fderiv ℝ f x).toLinearMap := rfl

@[simp]
theorem matCLM_jacobianMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    matCLM (jacobianMatrix f x) = fderiv ℝ f x := by
  ext v i
  have h := LinearEquiv.apply_symm_apply Matrix.toEuclideanLin (fderiv ℝ f x).toLinearMap
  exact congrArg (fun g : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ ↦ (g v).ofLp i) h

theorem jacobianMatrix_eq_of_hasFDerivAt {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {A : Matrix κ ι ℝ}
    {x : EuclideanSpace ℝ ι} (hf : HasFDerivAt f (matCLM A) x) :
    jacobianMatrix f x = A := by
  rw [jacobianMatrix_def, hf.fderiv]
  exact Matrix.toEuclideanLin.symm_apply_apply A

@[simp]
theorem jacobianMatrix_matCLM {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    jacobianMatrix (matCLM A) x = A :=
  jacobianMatrix_eq_of_hasFDerivAt (matCLM A).hasFDerivAt

theorem jacobianMatrix_comp {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Finite μ]
    {g : EuclideanSpace ℝ κ → EuclideanSpace ℝ μ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {x : EuclideanSpace ℝ ι}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    jacobianMatrix (g ∘ f) x = jacobianMatrix g (f x) * jacobianMatrix f x := by
  cases nonempty_fintype μ
  apply jacobianMatrix_eq_of_hasFDerivAt
  rw [matCLM_mul, matCLM_jacobianMatrix, matCLM_jacobianMatrix]
  exact hg.hasFDerivAt.comp x hf.hasFDerivAt

theorem jacobianMatrix_add {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    {f g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {x : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    jacobianMatrix (fun z ↦ f z + g z) x = jacobianMatrix f x + jacobianMatrix g x := by
  cases nonempty_fintype κ
  apply jacobianMatrix_eq_of_hasFDerivAt
  rw [matCLM_add, matCLM_jacobianMatrix, matCLM_jacobianMatrix]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

theorem jacobianMatrix_const_add {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    (c : EuclideanSpace ℝ κ) (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) :
    jacobianMatrix (fun z ↦ c + f z) x = jacobianMatrix f x := by
  cases nonempty_fintype κ
  rw [jacobianMatrix_def, jacobianMatrix_def, fderiv_const_add]

/-- Chain rule for Euclidean gradients via the transpose of `jacobianMatrix`:
`∇ (H ∘ Γ) z = (D Γ|_z)ᵀ ∇ H(Γ z)`. -/
theorem gradient_comp_eq_matCLM_transpose_jacobian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {H : EuclideanSpace ℝ κ → ℝ}
    {Γ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {z : EuclideanSpace ℝ ι}
    (hH : DifferentiableAt ℝ H (Γ z)) (hΓ : DifferentiableAt ℝ Γ z) :
    gradient (H ∘ Γ) z = matCLM (jacobianMatrix Γ z)ᵀ (gradient H (Γ z)) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, fderiv_comp z hH hΓ, ContinuousLinearMap.comp_apply,
    ← inner_gradient_left, ← matCLM_jacobianMatrix, inner_matCLM_right]

/-- Chain rule along a curve `z : ℝ → EuclideanSpace ℝ ι` expressed through `jacobianMatrix`. -/
theorem hasDerivAt_comp_matCLM_jacobian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {Γ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    {z : ℝ → EuclideanSpace ℝ ι} {z' : EuclideanSpace ℝ ι} {t : ℝ}
    (hΓ : DifferentiableAt ℝ Γ (z t)) (hz : HasDerivAt z z' t) :
    HasDerivAt (Γ ∘ z) (matCLM (jacobianMatrix Γ (z t)) z') t := by
  rw [matCLM_jacobianMatrix]
  exact hΓ.hasFDerivAt.comp_hasDerivAt t hz

end PhaseSpaceAndCalculus

/-! ### 2. Canonical Poisson matrix, Hamiltonian FOMs, and Darboux congruence -/

section HamiltonianFOM

/-- Canonical `2n × 2n` skew-symmetric Poisson matrix `J_{2n} = [[0, I_n], [-I_n, 0]]`. -/
def canonicalJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

theorem canonicalJ_def (n : ℕ) :
    canonicalJ n = Matrix.fromBlocks 0 1 (-1) 0 := rfl

/-- Identification of `canonicalJ n` with `-Matrix.J (Fin n) ℝ` (and `(Matrix.J (Fin n) ℝ)ᵀ`). -/
theorem canonicalJ_eq_neg_J (n : ℕ) : canonicalJ n = -Matrix.J (Fin n) ℝ := by
  simp [canonicalJ, Matrix.J, Matrix.fromBlocks_neg]

theorem canonicalJ_eq_transpose_J (n : ℕ) : canonicalJ n = (Matrix.J (Fin n) ℝ)ᵀ := by
  rw [Matrix.J_transpose, canonicalJ_eq_neg_J]

@[simp]
theorem canonicalJ_transpose (n : ℕ) : (canonicalJ n)ᵀ = -canonicalJ n := by
  rw [canonicalJ_eq_neg_J, transpose_neg, Matrix.J_transpose, neg_neg]

@[simp]
theorem canonicalJ_mul_self (n : ℕ) : canonicalJ n * canonicalJ n = -1 := by
  rw [canonicalJ_eq_neg_J, neg_mul_neg, Matrix.J_squared]

theorem transpose_canonicalJ_mul_self (n : ℕ) : (canonicalJ n)ᵀ * canonicalJ n = 1 := by
  rw [canonicalJ_transpose, neg_mul, canonicalJ_mul_self, neg_neg]

theorem canonicalJ_mul_transpose_self (n : ℕ) : canonicalJ n * (canonicalJ n)ᵀ = 1 := by
  rw [canonicalJ_transpose, mul_neg, canonicalJ_mul_self, neg_neg]

theorem isUnit_canonicalJ (n : ℕ) : IsUnit (canonicalJ n) :=
  isUnit_iff_exists_inv.mpr ⟨(canonicalJ n)ᵀ, canonicalJ_mul_transpose_self n⟩

@[simp]
theorem matCLM_canonicalJ_pairQP {n : ℕ} (q p : EuclideanSpace ℝ (Fin n)) :
    matCLM (canonicalJ n) (pairQP q p) = pairQP p (-q) := by
  rw [canonicalJ_def, matCLM_fromBlocks_pairQP]
  simp [matCLM_neg]

/-- Noncanonical Hamiltonian vector field `S ∇_y H(y)`. -/
noncomputable def noncanonicalHamVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (H : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  matCLM S (gradient H y)

/-- Canonical `2n`-dimensional Hamiltonian vector field `J_{2n} ∇_y H(y)`. -/
noncomputable def canonicalHamVec {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  noncanonicalHamVec (canonicalJ n) H y

theorem canonicalHamVec_def {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    canonicalHamVec H y = matCLM (canonicalJ n) (gradient H y) := rfl

/-- Skew-symmetric bilinear form `⟪v, matCLM S v⟫` vanishes identically when `Sᵀ = -S`. -/
theorem inner_matCLM_self_eq_zero_of_skewSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : Sᵀ = -S) (v : EuclideanSpace ℝ ι) :
    ⟪v, matCLM S v⟫_ℝ = 0 := by
  have h : ⟪v, matCLM S v⟫_ℝ = -⟪v, matCLM S v⟫_ℝ := by
    calc
      ⟪v, matCLM S v⟫_ℝ = ⟪matCLM Sᵀ v, v⟫_ℝ := inner_matCLM_right S v v
      _ = ⟪matCLM (-S) v, v⟫_ℝ := by rw [hS]
      _ = -⟪v, matCLM S v⟫_ℝ := by rw [matCLM_neg, neg_apply, inner_neg_left, real_inner_comm]
  linarith

/-- Instantaneous conservation of `H` along any trajectory of `noncanonicalHamVec S H` when
`Sᵀ = -S`. -/
theorem hasDerivAt_hamiltonian_along_noncanonical {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : Sᵀ = -S) {H : EuclideanSpace ℝ ι → ℝ}
    {y : ℝ → EuclideanSpace ℝ ι} {t : ℝ} (hH : DifferentiableAt ℝ H (y t))
    (hy : HasDerivAt y (noncanonicalHamVec S H (y t)) t) :
    HasDerivAt (H ∘ y) 0 t := by
  have hchain := hH.hasFDerivAt.comp_hasDerivAt t hy
  have hzero : fderiv ℝ H (y t) (noncanonicalHamVec S H (y t)) = 0 := by
    rw [← inner_gradient_left]
    exact inner_matCLM_self_eq_zero_of_skewSymm hS (gradient H (y t))
  rwa [hzero] at hchain

/-- Global energy conservation `H(y(t)) = H(y(0))` along trajectories of a skew-symmetric
noncanonical Hamiltonian system. -/
theorem hamiltonian_conserved_of_noncanonical {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : Sᵀ = -S) {H : EuclideanSpace ℝ ι → ℝ}
    {y : ℝ → EuclideanSpace ℝ ι} (hH : Differentiable ℝ H)
    (hy : ∀ t, HasDerivAt y (noncanonicalHamVec S H (y t)) t) (t : ℝ) :
    H (y t) = H (y 0) := by
  have hdf : Differentiable ℝ (H ∘ y) := fun s ↦
    (hasDerivAt_hamiltonian_along_noncanonical hS (hH (y s)) (hy s)).differentiableAt
  exact is_const_of_deriv_eq_zero hdf
    (fun s ↦ (hasDerivAt_hamiltonian_along_noncanonical hS (hH (y s)) (hy s)).deriv) t 0

/-- Exact conservation `H(y(t)) = H(y(0))` of the Hamiltonian function along canonical Hamiltonian
FOM trajectories. -/
theorem hamiltonian_conserved_of_canonical {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hH : Differentiable ℝ H)
    (hy : ∀ t, HasDerivAt y (canonicalHamVec H (y t)) t) (t : ℝ) :
    H (y t) = H (y 0) :=
  hamiltonian_conserved_of_noncanonical (canonicalJ_transpose n) hH hy t

private lemma quad_matrix_apply {ι : Type*} [Fintype ι]
    (A B C : Matrix ι ι ℝ) (i j : ι) :
    (Aᵀ * B * C) i j = ∑ k, ∑ l, A k i * B k l * C l j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Symplecticity of the linearized flow matrix `Φ(t)` of a canonical Hamiltonian system solving
the variational equation `d/dt Φ(t) = J_{2n} H_hess(t) Φ(t)` with symmetric Hessian `H_hess(t)`
and `Φ(0) = I_{2n}`. -/
theorem isSymplecticMatrix_flow_jacobian {n : ℕ}
    {Φ Hhess : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hSymm : ∀ t, (Hhess t).IsSymm) (hInit : Φ 0 = 1)
    (hVar : ∀ t i j, HasDerivAt (fun s ↦ Φ s i j) ((canonicalJ n * Hhess t * Φ t) i j) t)
    (t : ℝ) :
    (Φ t)ᵀ * canonicalJ n * Φ t = canonicalJ n := by
  ext i j
  let g : ℝ → ℝ := fun s ↦ ((Φ s)ᵀ * canonicalJ n * Φ s) i j
  suffices hg : ∀ s, HasDerivAt g 0 s by
    have hdf : Differentiable ℝ g := fun s ↦ (hg s).differentiableAt
    have hconst := is_const_of_deriv_eq_zero hdf (fun s ↦ (hg s).deriv) t 0
    simpa [g, hInit] using hconst
  intro s
  have hsum : g = fun τ ↦ ∑ k, ∑ l, Φ τ k i * canonicalJ n k l * Φ τ l j := by
    funext τ
    exact quad_matrix_apply (Φ τ) (canonicalJ n) (Φ τ) i j
  rw [hsum]
  have hd : HasDerivAt (fun τ ↦ ∑ k, ∑ l, Φ τ k i * canonicalJ n k l * Φ τ l j)
      (∑ k, ∑ l, (((canonicalJ n * Hhess s * Φ s) k i * canonicalJ n k l) * Φ s l j +
        (Φ s k i * canonicalJ n k l) * (canonicalJ n * Hhess s * Φ s) l j)) s := by
    refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_
    exact ((hVar s k i).mul_const (canonicalJ n k l)).mul (hVar s l j)
  have hMat : ((canonicalJ n * Hhess s * Φ s)ᵀ * canonicalJ n * Φ s +
      (Φ s)ᵀ * canonicalJ n * (canonicalJ n * Hhess s * Φ s)) = 0 := by
    have hH : (Hhess s)ᵀ = Hhess s := hSymm s
    calc
      (canonicalJ n * Hhess s * Φ s)ᵀ * canonicalJ n * Φ s +
          (Φ s)ᵀ * canonicalJ n * (canonicalJ n * Hhess s * Φ s)
        = (Φ s)ᵀ * (Hhess s)ᵀ * (canonicalJ n)ᵀ * canonicalJ n * Φ s +
            (Φ s)ᵀ * (canonicalJ n * canonicalJ n) * Hhess s * Φ s := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Φ s)ᵀ * Hhess s * Φ s - (Φ s)ᵀ * Hhess s * Φ s := by
          rw [hH, Matrix.mul_assoc ((Φ s)ᵀ * Hhess s), transpose_canonicalJ_mul_self,
            Matrix.mul_one, canonicalJ_mul_self]
          simp
      _ = 0 := sub_self _
  have hEntry := congrArg (fun M : Matrix _ _ ℝ ↦ M i j) hMat
  rw [Matrix.add_apply, Matrix.zero_apply,
    quad_matrix_apply (canonicalJ n * Hhess s * Φ s) (canonicalJ n) (Φ s) i j,
    quad_matrix_apply (Φ s) (canonicalJ n) (canonicalJ n * Hhess s * Φ s) i j] at hEntry
  have hSumZero : (∑ k, ∑ l, (((canonicalJ n * Hhess s * Φ s) k i * canonicalJ n k l) * Φ s l j +
        (Φ s k i * canonicalJ n k l) * (canonicalJ n * Hhess s * Φ s) l j)) = 0 := by
    rw [← hEntry, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
  rwa [hSumZero] at hd

/-- **Darboux congruence for noncanonical skew-symmetric structure matrices**: every constant
nondegenerate skew-symmetric `2n × 2n` real matrix `S` is congruent to `canonicalJ n` via an
invertible matrix `P` satisfying `P⁻¹ * S * (P⁻¹)ᵀ = canonicalJ n`. -/
theorem exists_congruence_canonicalJ_of_skewSymm_isUnit {n : ℕ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hSkew : Sᵀ = -S) (hUnit : IsUnit S) :
    ∃ P : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ˣ,
      P.inv * S * P.invᵀ = canonicalJ n := by
  let B : LinearMap.BilinForm ℝ ((Fin n ⊕ Fin n) → ℝ) := (-S).toBilin'
  have hAlt : B.IsAlt := by
    intro v
    simp only [B, Matrix.toBilin'_apply', dotProduct, mulVec, Matrix.neg_apply, Finset.mul_sum]
    have hsum : (∑ i, ∑ j, v i * (-S i j * v j)) = -(∑ i, ∑ j, v i * (-S i j * v j)) := by
      calc
        (∑ i, ∑ j, v i * (-S i j * v j))
          = ∑ j, ∑ i, v i * (-S i j * v j) := Finset.sum_comm
        _ = ∑ i, ∑ j, v j * (-S j i * v i) := rfl
        _ = ∑ i, ∑ j, -(v i * (-S i j * v j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hji : S j i = -S i j := by
              have h := congrArg (fun M : Matrix _ _ ℝ ↦ M i j) hSkew
              simpa [Matrix.transpose_apply] using h
            rw [hji]
            ring
        _ = -(∑ i, ∑ j, v i * (-S i j * v j)) := by simp only [Finset.sum_neg_distrib]
    linarith
  have hNondegen : B.Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero]
    have hNegUnit : IsUnit (-S) := hUnit.neg
    exact (hNegUnit.map Matrix.detMonoidHom).ne_zero
  obtain ⟨m, b, hb⟩ := hAlt.exists_basis_toMatrix_eq_J hNondegen
  have hcard : 2 * m = 2 * n := by
    have hfin := Module.finrank_eq_card_basis b
    simp only [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at hfin
    omega
  have hmn : m = n := by omega
  subst m
  let std := Pi.basisFun ℝ (Fin n ⊕ Fin n)
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := std.toMatrix b
  let Minv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := b.toMatrix std
  have hMmul : M * Minv = 1 := std.toMatrix_mul_toMatrix_flip b
  have hMinvmul : Minv * M = 1 := b.toMatrix_mul_toMatrix_flip std
  have hM_apply : ∀ k i, M k i = b i k := fun k i ↦ by
    simp [M, std, Module.Basis.toMatrix_apply]
  have hCong : Mᵀ * (-S) * M = Matrix.J (Fin n) ℝ := by
    rw [← hb]
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, B, Matrix.toBilin'_apply',
      Matrix.mul_apply, Matrix.transpose_apply, hM_apply, dotProduct, mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hCongPos : Mᵀ * S * M = canonicalJ n := by
    rw [canonicalJ_eq_neg_J, ← hCong]
    simp
  let U : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ˣ :=
    ⟨Minvᵀ, Mᵀ, by rw [← Matrix.transpose_mul, hMmul, transpose_one],
      by rw [← Matrix.transpose_mul, hMinvmul, transpose_one]⟩
  refine ⟨U, ?_⟩
  change Mᵀ * S * Mᵀᵀ = canonicalJ n
  rw [transpose_transpose]
  exact hCongPos

/-- Congruence transformation of trajectories from a noncanonical Hamiltonian system with
`P⁻¹ * S * (P⁻¹)ᵀ = canonicalJ n` to a canonical Hamiltonian system driven by `H ∘ matCLM P`. -/
theorem hasDerivAt_canonical_of_congruence {n : ℕ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {P : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ˣ}
    (hCong : P.inv * S * P.invᵀ = canonicalJ n)
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)} {t : ℝ}
    (hH : DifferentiableAt ℝ H (matCLM P.val (z t)))
    (hz : HasDerivAt (fun s ↦ matCLM P.val (z s))
      (noncanonicalHamVec S H (matCLM P.val (z t))) t) :
    HasDerivAt z (canonicalHamVec (H ∘ matCLM P.val) (z t)) t := by
  let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := P.inv
  have hQP : Q * P.val = 1 := P.inv_val
  have hPQ : P.val * Q = 1 := P.val_inv
  have hd : HasDerivAt (fun s ↦ matCLM Q (matCLM P.val (z s)))
      (matCLM Q (noncanonicalHamVec S H (matCLM P.val (z t)))) t :=
    (matCLM Q).hasFDerivAt.comp_hasDerivAt t hz
  have hInv : (fun s ↦ matCLM Q (matCLM P.val (z s))) = z := by
    funext s
    rw [← matCLM_mul_apply, hQP, matCLM_one, ContinuousLinearMap.id_apply]
  rw [hInv] at hd
  have hGrad : gradient (H ∘ ⇑(matCLM P.val)) (z t) =
      matCLM P.valᵀ (gradient H (matCLM P.val (z t))) := by
    have h0 := gradient_comp_eq_matCLM_transpose_jacobian (H := H) (Γ := ⇑(matCLM P.val))
      (z := z t) hH (matCLM P.val).differentiableAt
    rwa [jacobianMatrix_matCLM] at h0
  have hMat : Q * S * Qᵀ * P.valᵀ = Q * S := by
    rw [Matrix.mul_assoc (Q * S), ← Matrix.transpose_mul, hPQ, transpose_one, Matrix.mul_one]
  have hDerivEq : matCLM Q (noncanonicalHamVec S H (matCLM P.val (z t))) =
      canonicalHamVec (H ∘ ⇑(matCLM P.val)) (z t) := by
    rw [canonicalHamVec_def, hGrad, ← hCong, noncanonicalHamVec, ← matCLM_mul_apply,
      ← matCLM_mul_apply]
    change matCLM (Q * S) (gradient H (matCLM P.val (z t))) =
      matCLM (Q * S * Qᵀ * P.valᵀ) (gradient H (matCLM P.val (z t)))
    rw [hMat]
  rwa [hDerivEq] at hd

/-- Separable quadratic FOM Hamiltonian `H(q, p) = ½ pᵀ H_p p + ½ qᵀ H_q q`. -/
noncomputable def sepQuadHamiltonian {n : ℕ} (Hq Hp : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪sndP n y, matCLM Hp (sndP n y)⟫_ℝ +
    (1 / 2 : ℝ) * ⟪fstQ n y, matCLM Hq (fstQ n y)⟫_ℝ

theorem sepQuadHamiltonian_pairQP {n : ℕ} (Hq Hp : Matrix (Fin n) (Fin n) ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) :
    sepQuadHamiltonian Hq Hp (pairQP q p) =
      (1 / 2 : ℝ) * ⟪p, matCLM Hp p⟫_ℝ + (1 / 2 : ℝ) * ⟪q, matCLM Hq q⟫_ℝ := by
  simp [sepQuadHamiltonian]

private lemma hasGradientAt_half_quad {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ⟪z, matCLM M z⟫_ℝ) (matCLM M x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hInner := (hasFDerivAt_id x).inner ℝ (matCLM M).hasFDerivAt
  have hScale : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ⟪z, matCLM M z⟫_ℝ) _ x :=
    hInner.const_smul (1 / 2 : ℝ)
  refine hScale.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    id_eq, smul_eq_mul]
  have hSym : ⟪x, matCLM M v⟫_ℝ = ⟪matCLM M x, v⟫_ℝ := by
    rw [inner_matCLM_right, show Mᵀ = M from hM]
  have hComm : ⟪v, matCLM M x⟫_ℝ = ⟪matCLM M x, v⟫_ℝ := real_inner_comm (matCLM M x) v
  linarith

/-- Smoothness (`ContDiff ℝ ⊤`) of `sepQuadHamiltonian Hq Hp`. -/
theorem contDiff_sepQuadHamiltonian {n : ℕ} (Hq Hp : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ⊤ (sepQuadHamiltonian Hq Hp) := by
  unfold sepQuadHamiltonian
  have hp : ContDiff ℝ ⊤ (fun y ↦ ⟪sndP n y, matCLM Hp (sndP n y)⟫_ℝ) :=
    contDiff_inner.comp ((sndP n).contDiff.prodMk ((matCLM Hp).contDiff.comp (sndP n).contDiff))
  have hq : ContDiff ℝ ⊤ (fun y ↦ ⟪fstQ n y, matCLM Hq (fstQ n y)⟫_ℝ) :=
    contDiff_inner.comp ((fstQ n).contDiff.prodMk ((matCLM Hq).contDiff.comp (fstQ n).contDiff))
  exact (contDiff_const.mul hp).add (contDiff_const.mul hq)

/-- Exact gradient `∇_y H(y) = diag(H_q, H_p) y` of the separable quadratic Hamiltonian for
symmetric `H_q, H_p`. -/
theorem gradient_sepQuadHamiltonian {n : ℕ} {Hq Hp : Matrix (Fin n) (Fin n) ℝ}
    (hHq : Hq.IsSymm) (hHp : Hp.IsSymm) (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    gradient (sepQuadHamiltonian Hq Hp) y =
      matCLM (Matrix.fromBlocks Hq 0 0 Hp) y := by
  have hGrad : HasGradientAt (sepQuadHamiltonian Hq Hp)
      (matCLM (Matrix.fromBlocks Hq 0 0 Hp) y) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hp := (hasGradientAt_half_quad hHp (sndP n y)).hasFDerivAt.comp y (sndP n).hasFDerivAt
    have hq := (hasGradientAt_half_quad hHq (fstQ n y)).hasFDerivAt.comp y (fstQ n).hasFDerivAt
    have hsum : HasFDerivAt (sepQuadHamiltonian Hq Hp) _ y := hp.add hq
    refine hsum.congr_fderiv ?_
    ext v
    simp only [add_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    have hy : y = pairQP (fstQ n y) (sndP n y) := (pairQP_fstQ_sndP y).symm
    have hv : v = pairQP (fstQ n v) (sndP n v) := (pairQP_fstQ_sndP v).symm
    have hblock : matCLM (Matrix.fromBlocks Hq 0 0 Hp) y =
        pairQP (matCLM Hq (fstQ n y)) (matCLM Hp (sndP n y)) := by
      conv_lhs => rw [hy]
      rw [matCLM_fromBlocks_pairQP]
      simp
    rw [hblock]
    conv_rhs => rw [hv]
    rw [inner_pairQP, add_comm]
  exact hGrad.gradient

/-- Canonical linear separable Hamiltonian FOM vector field `J_{2n} diag(H_q, H_p) (q, p)`. -/
theorem canonicalHamVec_sepQuadHamiltonian {n : ℕ} {Hq Hp : Matrix (Fin n) (Fin n) ℝ}
    (hHq : Hq.IsSymm) (hHp : Hp.IsSymm) (q p : EuclideanSpace ℝ (Fin n)) :
    canonicalHamVec (sepQuadHamiltonian Hq Hp) (pairQP q p) =
      matCLM (canonicalJ n * Matrix.fromBlocks Hq 0 0 Hp) (pairQP q p) := by
  rw [canonicalHamVec_def, gradient_sepQuadHamiltonian hHq hHp, matCLM_mul_apply]

theorem canonicalHamVec_sepQuadHamiltonian_pairQP {n : ℕ} {Hq Hp : Matrix (Fin n) (Fin n) ℝ}
    (hHq : Hq.IsSymm) (hHp : Hp.IsSymm) (q p : EuclideanSpace ℝ (Fin n)) :
    canonicalHamVec (sepQuadHamiltonian Hq Hp) (pairQP q p) =
      pairQP (matCLM Hp p) (-matCLM Hq q) := by
  rw [canonicalHamVec_def, gradient_sepQuadHamiltonian hHq hHp, matCLM_fromBlocks_pairQP]
  simp

/-- Model-reduction residual `r(t) = d/dt (Γ(yRed(t))) - J_{2n} ∇_y H(Γ(yRed(t)))`. -/
noncomputable def morResidual {n r : ℕ}
    (Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  deriv (Γ ∘ yRed) t - canonicalHamVec H (Γ (yRed t))

theorem morResidual_eq_jacobian_sub {n r : ℕ}
    {Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    {yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)} {t : ℝ}
    (hΓ : DifferentiableAt ℝ Γ (yRed t)) (hy : DifferentiableAt ℝ yRed t) :
    morResidual Γ H yRed t =
      matCLM (jacobianMatrix Γ (yRed t)) (deriv yRed t) - canonicalHamVec H (Γ (yRed t)) := by
  rw [morResidual, (hasDerivAt_comp_matCLM_jacobian hΓ hy.hasDerivAt).deriv]

end HamiltonianFOM

/-! ### 3. Linear symplectic lift, proper symplectic decomposition, and cotangent lift -/

section LinearSymplecticMOR

/-- Rectangular symplectic matrix condition `Vᵀ J_{2n} V = J_{2r}`. -/
def IsSymplecticMatrix {n r : ℕ}
    (V : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ) : Prop :=
  Vᵀ * canonicalJ n * V = canonicalJ r

@[simp, grind =]
theorem isSymplecticMatrix_iff {n r : ℕ}
    {V : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ} :
    IsSymplecticMatrix V ↔ Vᵀ * canonicalJ n * V = canonicalJ r := Iff.rfl

/-- Symplectic Stiefel manifold `Sp(2r, ℝ^{2n})` of `2n × 2r` symplectic matrices. -/
def symplecticStiefel (r n : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ) :=
  {V | IsSymplecticMatrix V}

@[simp]
theorem mem_symplecticStiefel_iff {n r : ℕ}
    {V : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ} :
    V ∈ symplecticStiefel r n ↔ IsSymplecticMatrix V := Iff.rfl

/-- Bridge to Mathlib's `Matrix.symplecticGroup` in the square case `r = n`. -/
theorem isSymplecticMatrix_iff_transpose_mem_symplecticGroup {n : ℕ}
    {V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    IsSymplecticMatrix V ↔ Vᵀ ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [isSymplecticMatrix_iff, SymplecticGroup.mem_iff, transpose_transpose, canonicalJ_eq_neg_J]
  simp

/-- Symplectic inverse `V⁺ := J_{2r}ᵀ Vᵀ J_{2n} ∈ ℝ^{2r × 2n}`. -/
def symplecticInv {n r : ℕ}
    (V : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ) :
    Matrix (Fin r ⊕ Fin r) (Fin n ⊕ Fin n) ℝ :=
  (canonicalJ r)ᵀ * Vᵀ * canonicalJ n

theorem symplecticInv_def {n r : ℕ}
    (V : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ) :
    symplecticInv V = (canonicalJ r)ᵀ * Vᵀ * canonicalJ n := rfl

/-- Left-inverse identity `V⁺ V = I_{2r}` for every `V ∈ Sp(2r, ℝ^{2n})`. -/
theorem symplecticInv_mul_self {n r : ℕ}
    {V : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ} (hV : IsSymplecticMatrix V) :
    symplecticInv V * V = 1 := by
  have hAssoc : symplecticInv V * V = (canonicalJ r)ᵀ * (Vᵀ * canonicalJ n * V) := by
    simp only [symplecticInv_def, Matrix.mul_assoc]
  rw [hAssoc, hV, transpose_canonicalJ_mul_self]

/-- Intertwining identity `V⁺ J_{2n} = J_{2r} Vᵀ` used in the symplectic Galerkin ROM derivation. -/
theorem symplecticInv_mul_canonicalJ {n r : ℕ}
    (V : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ) :
    symplecticInv V * canonicalJ n = canonicalJ r * Vᵀ := by
  rw [symplecticInv_def, Matrix.mul_assoc, canonicalJ_mul_self, canonicalJ_transpose]
  simp

/-- Linear symplectic lift (LSL) approximation mapping `Γ_LSL(yRed) := y_ref + V yRed`. -/
noncomputable def lslMap {n r : ℕ}
    (yRef : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (V : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  yRef + matCLM V yRed

@[simp]
theorem jacobianMatrix_lslMap {n r : ℕ}
    (yRef : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (V : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    jacobianMatrix (lslMap yRef V) yRed = V := by
  unfold lslMap
  rw [jacobianMatrix_const_add, jacobianMatrix_matCLM]

theorem contDiff_lslMap {n r : ℕ}
    (yRef : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (V : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ) :
    ContDiff ℝ ⊤ (lslMap yRef V) :=
  contDiff_const.add (matCLM V).contDiff

/-- Reduced Hamiltonian `H̃(yRed) := H(Γ_LSL(yRed))` for the linear symplectic lift. -/
noncomputable def lslReducedHamiltonian {n r : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (yRef : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (V : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) : ℝ :=
  H (lslMap yRef V yRed)

theorem lslReducedHamiltonian_def {n r : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (yRef : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (V : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ) :
    lslReducedHamiltonian H yRef V = H ∘ lslMap yRef V := rfl

@[simp, grind =]
theorem lslReducedHamiltonian_apply {n r : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (yRef : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (V : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    lslReducedHamiltonian H yRef V yRed = H (lslMap yRef V yRed) := rfl

/-- Three-step derivation of the canonical Hamiltonian LSL-ROM:
`V⁺ J_{2n} ∇_y H(Γ_LSL(yRed)) = J_{2r} Vᵀ ∇_y H(Γ_LSL(yRed)) = J_{2r} ∇_{yRed} H̃(yRed)`. -/
theorem lsl_rom_chain {n r : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (yRef : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (V : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ)
    {yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hH : DifferentiableAt ℝ H (lslMap yRef V yRed)) :
    matCLM (symplecticInv V) (canonicalHamVec H (lslMap yRef V yRed)) =
        matCLM (canonicalJ r * Vᵀ) (gradient H (lslMap yRef V yRed)) ∧
      matCLM (canonicalJ r * Vᵀ) (gradient H (lslMap yRef V yRed)) =
        canonicalHamVec (lslReducedHamiltonian H yRef V) yRed := by
  refine ⟨?_, ?_⟩
  · rw [canonicalHamVec_def, ← matCLM_mul_apply, symplecticInv_mul_canonicalJ]
  · have hGrad := gradient_comp_eq_matCLM_transpose_jacobian hH
      ((contDiff_lslMap yRef V).differentiable (by simp) yRed)
    rw [jacobianMatrix_lslMap] at hGrad
    rw [canonicalHamVec_def, lslReducedHamiltonian_def, hGrad, matCLM_mul_apply]

/-- Equivalence between the symplectic Galerkin projection `V⁺ r(t) = 0` and the canonical
Hamiltonian LSL-ROM `ẏRed(t) = J_{2r} ∇_{yRed} H̃(yRed(t))`. -/
theorem lsl_galerkin_iff_rom {n r : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {yRef : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {V : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ} (hV : IsSymplecticMatrix V)
    {yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hH : Differentiable ℝ H) (hy : Differentiable ℝ yRed) :
    (∀ t, matCLM (symplecticInv V) (morResidual (lslMap yRef V) H yRed t) = 0) ↔
      ∀ t, deriv yRed t = canonicalHamVec (lslReducedHamiltonian H yRef V) (yRed t) := by
  refine forall_congr' fun t ↦ ?_
  have hDiffLsl : DifferentiableAt ℝ (lslMap yRef V) (yRed t) :=
    (contDiff_lslMap yRef V).differentiable (by simp) (yRed t)
  rw [morResidual_eq_jacobian_sub H hDiffLsl (hy t), jacobianMatrix_lslMap, map_sub,
    ← matCLM_mul_apply, symplecticInv_mul_self hV, matCLM_one, ContinuousLinearMap.id_apply]
  obtain ⟨h1, h2⟩ := lsl_rom_chain yRef V (hH (lslMap yRef V (yRed t)))
  rw [h1, h2, sub_eq_zero]

section FrobeniusPSD

open scoped Matrix.Norms.Frobenius

/-- Proper symplectic decomposition (PSD) Frobenius-norm projection error `‖Y - V V⁺ Y‖_F`. -/
noncomputable def psdObjective {n r ns : ℕ}
    (Y : Matrix (Fin n ⊕ Fin n) (Fin ns) ℝ)
    (V : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ) : ℝ :=
  ‖Y - V * symplecticInv V * Y‖

end FrobeniusPSD

/-- Block-diagonal cotangent lift basis matrix `V = diag(Φ, Φ) ∈ ℝ^{2n × 2r}`. -/
def cotangentLiftBasis {n r : ℕ} (Φ : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ :=
  Matrix.fromBlocks Φ 0 0 Φ

theorem cotangentLiftBasis_def {n r : ℕ} (Φ : Matrix (Fin n) (Fin r) ℝ) :
    cotangentLiftBasis Φ = Matrix.fromBlocks Φ 0 0 Φ := rfl

/-- For the block-diagonal cotangent lift basis `V = diag(Φ, Φ)`, the symplectic inverse equals
the ordinary transpose `V⁺ = Vᵀ` unconditionally. -/
@[simp]
theorem symplecticInv_cotangentLiftBasis {n r : ℕ} (Φ : Matrix (Fin n) (Fin r) ℝ) :
    symplecticInv (cotangentLiftBasis Φ) = (cotangentLiftBasis Φ)ᵀ := by
  rw [symplecticInv_def, cotangentLiftBasis_def, canonicalJ_transpose, canonicalJ_def,
    canonicalJ_def]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply]

/-- When `Φ` has orthonormal columns (`Φᵀ Φ = I_r`), `cotangentLiftBasis Φ` lies in the symplectic
Stiefel manifold `Sp(2r, ℝ^{2n})`. -/
theorem isSymplecticMatrix_cotangentLiftBasis {n r : ℕ} {Φ : Matrix (Fin n) (Fin r) ℝ}
    (hΦ : Φᵀ * Φ = 1) :
    IsSymplecticMatrix (cotangentLiftBasis Φ) := by
  rw [IsSymplecticMatrix, cotangentLiftBasis_def, canonicalJ_def, canonicalJ_def]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hΦ]

/-- When `Φ` has orthonormal columns (`Φᵀ Φ = I_r`), `cotangentLiftBasis Φ` also has orthonormal
columns `Vᵀ V = I_{2r}`. -/
theorem transpose_mul_cotangentLiftBasis {n r : ℕ} {Φ : Matrix (Fin n) (Fin r) ℝ}
    (hΦ : Φᵀ * Φ = 1) :
    (cotangentLiftBasis Φ)ᵀ * cotangentLiftBasis Φ = 1 := by
  simp [cotangentLiftBasis_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hΦ]

/-- Extended snapshot matrix `Y_e = (Q_μ, γ P_μ) ∈ ℝ^{n × 2 n_s}` with momentum scaling factor `γ`
(`γ = 1` gives the unscaled extended snapshot matrix). -/
def extendedSnapshotMatrix {n ns : ℕ} (γ : ℝ)
    (Q P : Matrix (Fin n) (Fin ns) ℝ) : Matrix (Fin n) (Fin ns ⊕ Fin ns) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (Q i) ((γ • P) i) j

/-- Orthogonal singular value decomposition of the extended snapshot matrix `Y_e` for arbitrary
state and snapshot dimensions `n, ns : ℕ`: `Y_e = U * Σ * Vᵀ` with `U ∈ O(n)`, `V ∈ O(2 n_s)`,
and nonincreasing (`Antitone`), nonnegative singular values `σ : ℕ → ℝ` aligned directly with row
indices `0, …, n - 1` so the first `r` columns of `U` are the `r` leading left-singular vectors. -/
theorem exists_svd_extendedSnapshotMatrix {n ns : ℕ} (γ : ℝ)
    (Q P : Matrix (Fin n) (Fin ns) ℝ) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin ns ⊕ Fin ns) (Fin ns ⊕ Fin ns) ℝ)
      (σ : ℕ → ℝ),
      U ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      V ∈ Matrix.orthogonalGroup (Fin ns ⊕ Fin ns) ℝ ∧
      Antitone σ ∧
      (∀ k, 0 ≤ σ k) ∧
      extendedSnapshotMatrix γ Q P =
        U * (Matrix.of fun (j : Fin n) (i : Fin ns ⊕ Fin ns) ↦
          if (j : ℕ) = (finSumFinEquiv i : ℕ) then σ j else 0) * Vᵀ := by
  let Y := extendedSnapshotMatrix γ Q P
  let A := Matrix.toEuclideanLin Y
  let b₀_col := EuclideanSpace.basisFun (Fin ns ⊕ Fin ns) ℝ
  let b_col := b₀_col.reindex finSumFinEquiv
  let b_row := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨U₀, V₀, hA⟩ := A.exists_linearIsometryEquiv_eq_comp_toLin_comp b_col b_row
  let D : Matrix (Fin n) (Fin ns ⊕ Fin ns) ℝ :=
    Matrix.of fun (j : Fin n) (i : Fin ns ⊕ Fin ns) ↦
      if (j : ℕ) = (finSumFinEquiv i : ℕ) then A.singularValues j else 0
  have hD : Matrix.toLin b_col.toBasis b_row.toBasis
      (Matrix.of fun (j : Fin n) (k : Fin (ns + ns)) ↦
        if (j : ℕ) = (k : ℕ) then (A.singularValues k : ℝ) else 0) =
      Matrix.toLin b₀_col.toBasis b_row.toBasis D := by
    refine b₀_col.toBasis.ext fun i ↦ ?_
    have hbi : b₀_col.toBasis i = (b_col.toBasis : Fin (ns + ns) → _) (finSumFinEquiv i) := by
      simp [b_col]
    rw [Matrix.toLin_self, hbi, Matrix.toLin_self]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [D]
    simp only [Matrix.of_apply]
    by_cases hji : (j : ℕ) = (finSumFinEquiv i : ℕ) <;> simp [hji]
  have hcU : (U₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      U₀.toLinearEquiv.toLinearMap := rfl
  have hcV : (V₀ : EuclideanSpace ℝ (Fin ns ⊕ Fin ns) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin ns ⊕ Fin ns)) = V₀.toLinearEquiv.toLinearMap := rfl
  have hA' : A = U₀.toLinearEquiv.toLinearMap ∘ₗ
      Matrix.toLin b₀_col.toBasis b_row.toBasis D ∘ₗ
      V₀.toLinearEquiv.toLinearMap := by
    have hA₀ : A = (U₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ
        Matrix.toLin b_col.toBasis b_row.toBasis
          (Matrix.of fun (j : Fin n) (k : Fin (ns + ns)) ↦
            if (j : ℕ) = (k : ℕ) then (A.singularValues k : ℝ) else 0) ∘ₗ
        (V₀ : EuclideanSpace ℝ (Fin ns ⊕ Fin ns) →ₗ[ℝ] EuclideanSpace ℝ (Fin ns ⊕ Fin ns)) := by
      simpa using hA
    rw [hA₀, hcU, hcV, hD]
  let U : Matrix (Fin n) (Fin n) ℝ := U₀.toMatrix b_row.toBasis b_row.toBasis
  let V₁ : Matrix (Fin ns ⊕ Fin ns) (Fin ns ⊕ Fin ns) ℝ :=
    V₀.toMatrix b₀_col.toBasis b₀_col.toBasis
  have hU_mem : U ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    U₀.toMatrix_mem_unitaryGroup b_row b_row
  have hVT_mem : V₁ᵀ ∈ Matrix.orthogonalGroup (Fin ns ⊕ Fin ns) ℝ := by
    have hv := mem_unitaryGroup_iff'.mp (V₀.toMatrix_mem_unitaryGroup b₀_col b₀_col)
    exact mem_unitaryGroup_iff.mpr <| by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
        transpose_transpose] using hv
  refine ⟨U, V₁ᵀ, A.singularValues, hU_mem, hVT_mem, A.singularValues_antitone,
    A.singularValues_nonneg, ?_⟩
  have hmat := congrArg (LinearMap.toMatrix b₀_col.toBasis b_row.toBasis) hA'
  simpa only [Y, A, b_row, b₀_col, U, V₁, D, transpose_transpose,
    Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_comp b₀_col.toBasis b₀_col.toBasis b_row.toBasis,
    LinearMap.toMatrix_comp b₀_col.toBasis b_row.toBasis b_row.toBasis,
    LinearMap.toMatrix_toLin, Matrix.mul_assoc] using hmat

end LinearSymplecticMOR

end Papers.arxiv_2305_15490
