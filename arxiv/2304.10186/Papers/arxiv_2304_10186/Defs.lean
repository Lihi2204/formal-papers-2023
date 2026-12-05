module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minho Kim, "Algebraic Characterization of
   the Voronoi Cell Structure of the $A_n$ Lattice", arXiv:2304.10186 (v1),
   https://arxiv.org/abs/2304.10186v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Geometry.Euclidean.TwoDistance.Basic
public import PaperLib.LinearAlgebra.IntegralLattice.RootLatticeDecomp
public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Swap
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Core Definitions for the Voronoi Cell of the $A_n$ Lattice

This module defines all algebraic, matrix, lattice, and polytope objects studied in
`arXiv:2304.10186v1` ("Algebraic Characterization of the Voronoi Cell Structure of the $A_n$
Lattice", Sections 2--7) on top of canonical `Mathlib` and `PaperLib` carriers, together with
unfolding, evaluation, and membership API lemmas.

## Main declarations

- **Vectors, permutation/shift matrices, and point subgroups**: `allOnesVec`, `allOnesMatrix`,
  `matrixLinearMap`, `permMatrix`, `permMatrixHom`, `permGLHom`, `permToLinearIsometry`,
  `symmMatrixGroup`, `circularShiftPerm`, `circularShiftMatrix`, `circularShiftGroup`,
  `unitCubeFace`, `unitCubeFaceLiteral`.
- **Root lattice $A_n$ and orthogonal projections**: `anRoots`, `anGenMatrix`, `anLattice`,
  `anSubspaceLattice`, `voronoiCellAn`, `xiMatrix`, `xiVec`, `anDualGenMatrix`, `anDualLattice`,
  `projMatrix`, `fccGenMatrix`, `bccGenMatrix`.
- **Simplices, hyper-rhombi, and boundary subgroups**: `fundVertex`, `fundSimplex`, `fundRoof`,
  `IsParallelepiped`, `IsHyperRhombus`, `rhombCell`, `embedUpperPerm`, `embedMiddlePerm`,
  `groupG1`, `groupG2`, `groupG3`.
- **Checkerboard lattice $D_m$**: `dnLattice`, `voronoiCellDn`.

## Source correspondence

`p.tex` (`arXiv:2304.10186v1`), Sections 2--7:
- Section 2 (`p.tex:165-242`): `allOnesVec`, `allOnesMatrix`, `permMatrix`, `circularShiftMatrix`,
  `unitCubeFace`, `unitCubeFaceLiteral`.
- Section 3 (`p.tex:243-439`): `symmMatrixGroup`, `circularShiftGroup`, `anRoots`,
  `voronoiCellAn`.
- Section 4 (`p.tex:506-657`): `anGenMatrix`, `anLattice`, `anSubspaceLattice`, `xiMatrix`,
  `xiVec`, `anDualGenMatrix`, `anDualLattice`, `projMatrix`, `fccGenMatrix`, `bccGenMatrix`.
- Section 5 (`p.tex:721-777`): `fundVertex`, `fundSimplex`, `fundRoof`.
- Section 6 (`p.tex:841-1044, 1234-1335`): `IsParallelepiped`, `IsHyperRhombus`, `rhombCell`,
  `groupG1`, `groupG2`, `groupG3`.
- Section 7 (`p.tex:1634-1643`): `dnLattice`, `voronoiCellDn`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2304_10186/Errata.lean` for the
literal-vs-complement indexing discrepancy in `\cube{n}{\setJ}` (`unitCubeFaceLiteral` vs
`unitCubeFace`).
-/

public section

open Finset Function MeasureTheory Set
open scoped BigOperators Matrix Pointwise

namespace Papers.arxiv_2304_10186

/-! ### 1. Standard vectors, matrices, permutation/shift actions, and unit-cube faces -/

section MatricesAndCube

/-- The all-ones vector `𝟏` in `EuclideanSpace ℝ (Fin n)`. -/
def allOnesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

/-- Definitional unfolding of `allOnesVec`. -/
theorem allOnesVec_def (n : ℕ) :
    allOnesVec n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by rfl

/-- Coordinate evaluation of `allOnesVec`. -/
@[simp, grind =]
theorem allOnesVec_apply (n : ℕ) (i : Fin n) : allOnesVec n i = 1 := by rfl

/-- The `n × n` all-ones matrix `J_n = 𝟏 𝟏ᵀ`. -/
def allOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun _ _ ↦ (1 : ℝ))

/-- Definitional unfolding of `allOnesMatrix`. -/
theorem allOnesMatrix_def (n : ℕ) :
    allOnesMatrix n = Matrix.of (fun _ _ ↦ (1 : ℝ)) := by rfl

/-- Entry evaluation of `allOnesMatrix`. -/
@[simp, grind =]
theorem allOnesMatrix_apply (n : ℕ) (i j : Fin n) : allOnesMatrix n i j = 1 := by rfl

/-- The linear map on Euclidean spaces induced by an `m × n` real matrix `A`. -/
def matrixLinearMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x := WithLp.toLp 2 (A *ᵥ x.ofLp)
  map_add' x y := by
    ext i
    change (A *ᵥ (x.ofLp + y.ofLp)) i = (A *ᵥ x.ofLp) i + (A *ᵥ y.ofLp) i
    rw [Matrix.mulVec_add, Pi.add_apply]
  map_smul' r x := by
    ext i
    change (A *ᵥ (r • x.ofLp)) i = r * (A *ᵥ x.ofLp) i
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Definitional unfolding of `matrixLinearMap`. -/
theorem matrixLinearMap_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ⇑(matrixLinearMap A) = fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp) := by rfl

/-- Coordinate evaluation of `matrixLinearMap`. -/
@[simp, grind =]
theorem matrixLinearMap_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    matrixLinearMap A x i = (A *ᵥ x.ofLp) i := by rfl

/-- Functoriality of `matrixLinearMap` under matrix multiplication. -/
@[simp]
theorem matrixLinearMap_mul {k m n : ℕ} (A : Matrix (Fin k) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matrixLinearMap (A * B) x = matrixLinearMap A (matrixLinearMap B x) := by
  ext i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- Identity matrix induces the identity linear map. -/
@[simp]
theorem matrixLinearMap_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matrixLinearMap (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  ext i
  simp

/-- The permutation matrix `Π(σ)` mapping the basis vector `e_k` to `e_{σ k}`, given by
`σ⁻¹.permMatrix ℝ`. -/
def permMatrix (n : ℕ) (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  σ⁻¹.permMatrix ℝ

/-- Definitional unfolding of `permMatrix`. -/
theorem permMatrix_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permMatrix n σ = σ⁻¹.permMatrix ℝ := by rfl

/-- Action of `permMatrix n σ` on a column vector `v`: `(permMatrix n σ *ᵥ v) i = v (σ.symm i)`. -/
@[simp, grind =]
theorem permMatrix_mulVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    permMatrix n σ *ᵥ v = v ∘ σ.symm := by
  rw [permMatrix_def, Matrix.permMatrix_mulVec]
  rfl

/-- `permMatrix n` preserves multiplication:
`permMatrix n (σ * τ) = permMatrix n σ * permMatrix n τ`. -/
@[simp]
theorem permMatrix_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permMatrix n (σ * τ) = permMatrix n σ * permMatrix n τ := by
  rw [permMatrix_def, permMatrix_def, permMatrix_def, mul_inv_rev, Matrix.permMatrix_mul]

/-- `permMatrix n 1 = 1`. -/
@[simp]
theorem permMatrix_one (n : ℕ) : permMatrix n 1 = 1 := by
  rw [permMatrix_def, inv_one, Matrix.permMatrix_one]

/-- `permMatrix n` is injective. -/
theorem permMatrix_injective (n : ℕ) : Function.Injective (permMatrix n) := by
  intro σ τ h
  refine Equiv.ext fun i ↦ ?_
  have hv := congrArg (fun M ↦ (M *ᵥ Pi.single i (1 : ℝ)) (τ i)) h
  simp only [permMatrix_mulVec, Function.comp_apply, Equiv.symm_apply_apply,
    Pi.single_eq_same] at hv
  by_contra hne
  have h0 : σ.symm (τ i) ≠ i := fun heq ↦ hne ((Equiv.symm_apply_eq σ).mp heq).symm
  rw [Pi.single_eq_of_ne h0] at hv
  norm_num at hv

/-- Group homomorphism `Equiv.Perm (Fin n) →* Matrix (Fin n) (Fin n) ℝ` sending `σ` to
`permMatrix n σ`. -/
def permMatrixHom (n : ℕ) : Equiv.Perm (Fin n) →* Matrix (Fin n) (Fin n) ℝ where
  toFun := permMatrix n
  map_one' := permMatrix_one n
  map_mul' := permMatrix_mul

/-- Definitional unfolding of `permMatrixHom`. -/
theorem permMatrixHom_def (n : ℕ) :
    ⇑(permMatrixHom n) = permMatrix n := by rfl

/-- Evaluation of `permMatrixHom`. -/
@[simp]
theorem permMatrixHom_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permMatrixHom n σ = permMatrix n σ := by rfl

/-- Group homomorphism `Equiv.Perm (Fin n) →* Matrix.GeneralLinearGroup (Fin n) ℝ` sending `σ`
to the invertible matrix unit `permMatrix n σ`. -/
def permGLHom (n : ℕ) : Equiv.Perm (Fin n) →* Matrix.GeneralLinearGroup (Fin n) ℝ where
  toFun σ :=
    ⟨permMatrix n σ, permMatrix n σ⁻¹,
      by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one],
      by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]⟩
  map_one' := Units.ext (permMatrix_one n)
  map_mul' σ τ := Units.ext (permMatrix_mul σ τ)

/-- Underlying matrix of `permGLHom n σ` is `permMatrix n σ`. -/
@[simp]
theorem permGLHom_coe (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((permGLHom n σ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      permMatrix n σ := by rfl

/-- Injectivity of `permGLHom n`. -/
theorem permGLHom_injective (n : ℕ) : Function.Injective (permGLHom n) := by
  intro σ τ h
  exact permMatrix_injective n (congrArg Units.val h)

/-- The row-exchange matrix `Σ_{i,j}` equals `permMatrix n (Equiv.swap i j)`. -/
@[simp]
theorem permMatrix_swap {n : ℕ} (i j : Fin n) :
    permMatrix n (Equiv.swap i j) = Matrix.swap ℝ i j := by
  rw [permMatrix_def, Equiv.swap_inv, Matrix.swap]

/-- Linear isometry equivalence on `EuclideanSpace ℝ (Fin n)` induced by
`σ : Equiv.Perm (Fin n)`. -/
noncomputable def permToLinearIsometry {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

/-- Definitional unfolding of `permToLinearIsometry`. -/
theorem permToLinearIsometry_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permToLinearIsometry σ = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ := by rfl

/-- Coordinate evaluation of `permToLinearIsometry`. -/
@[simp, grind =]
theorem permToLinearIsometry_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    permToLinearIsometry σ x i = x (σ.symm i) := by
  simp [permToLinearIsometry_def, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- Agreement of `matrixLinearMap (permMatrix n σ)` with `permToLinearIsometry σ`. -/
@[simp]
theorem matrixLinearMap_permMatrix_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (matrixLinearMap (permMatrix n σ) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = permToLinearIsometry σ := by
  ext x i
  simp

/-- The matrix symmetric group `S_n` as the subgroup of `n × n` permutation matrices inside
`Matrix.GeneralLinearGroup (Fin n) ℝ`. -/
def symmMatrixGroup (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  (permGLHom n).range

/-- Definitional unfolding of `symmMatrixGroup`. -/
theorem symmMatrixGroup_def (n : ℕ) : symmMatrixGroup n = (permGLHom n).range := by rfl

/-- Membership in `symmMatrixGroup n`. -/
@[simp, grind =]
theorem mem_symmMatrixGroup_iff {n : ℕ} {M : Matrix.GeneralLinearGroup (Fin n) ℝ} :
    M ∈ symmMatrixGroup n ↔ ∃ σ : Equiv.Perm (Fin n), permGLHom n σ = M := Iff.rfl

/-- Circular shift permutation of `Fin n` shifting indices forward by `j : ℤ` modulo `n`
(corresponding to shifting rows of the identity matrix downward by `j`). -/
def circularShiftPerm (n : ℕ) (j : ℤ) : Equiv.Perm (Fin n) :=
  match n with
  | 0 => 1
  | m + 1 => (finRotate (m + 1)) ^ j

/-- Definitional unfolding of `circularShiftPerm` for `n = 0`. -/
theorem circularShiftPerm_zero (j : ℤ) : circularShiftPerm 0 j = 1 := by rfl

/-- Definitional unfolding of `circularShiftPerm` for `n = m + 1`. -/
theorem circularShiftPerm_succ (m : ℕ) (j : ℤ) :
    circularShiftPerm (m + 1) j = (finRotate (m + 1)) ^ j := by rfl

/-- `circularShiftPerm n` is additive in the shift integer `j`. -/
@[simp]
theorem circularShiftPerm_add (n : ℕ) (j k : ℤ) :
    circularShiftPerm n (j + k) = circularShiftPerm n j * circularShiftPerm n k := by
  cases n with
  | zero => simp [circularShiftPerm_zero]
  | succ m => simp [circularShiftPerm_succ, zpow_add]

/-- `circularShiftPerm n 0 = 1`. -/
@[simp]
theorem circularShiftPerm_zero_shift (n : ℕ) : circularShiftPerm n 0 = 1 := by
  cases n with
  | zero => rfl
  | succ m => simp [circularShiftPerm_succ]

/-- Group homomorphism `Multiplicative ℤ →* Equiv.Perm (Fin n)` sending `j` to
`circularShiftPerm n j`. -/
def circularShiftPermHom (n : ℕ) : Multiplicative ℤ →* Equiv.Perm (Fin n) where
  toFun j := circularShiftPerm n (Multiplicative.toAdd j)
  map_one' := circularShiftPerm_zero_shift n
  map_mul' j k := by simp only [toAdd_mul, circularShiftPerm_add]

/-- Evaluation of `circularShiftPermHom`. -/
@[simp]
theorem circularShiftPermHom_apply (n : ℕ) (j : ℤ) :
    circularShiftPermHom n (Multiplicative.ofAdd j) = circularShiftPerm n j := by rfl

/-- The `n × n` circular shift matrix `Γ_{n, j}`. -/
def circularShiftMatrix (n : ℕ) (j : ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  permMatrix n (circularShiftPerm n j)

/-- Definitional unfolding of `circularShiftMatrix`. -/
theorem circularShiftMatrix_def (n : ℕ) (j : ℤ) :
    circularShiftMatrix n j = permMatrix n (circularShiftPerm n j) := by rfl

/-- Group homomorphism `Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin n) ℝ` sending `j` to
`circularShiftMatrix n j`. -/
def circularShiftGLHom (n : ℕ) :
    Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin n) ℝ :=
  (permGLHom n).comp (circularShiftPermHom n)

/-- Underlying matrix of `circularShiftGLHom n (Multiplicative.ofAdd j)` is
`circularShiftMatrix n j`. -/
@[simp]
theorem circularShiftGLHom_coe (n : ℕ) (j : ℤ) :
    ((circularShiftGLHom n (Multiplicative.ofAdd j) : Matrix.GeneralLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = circularShiftMatrix n j := by rfl

/-- The circular shift subgroup `C_n = {Γ_{n, i} | 0 ≤ i ≤ n - 1}`. -/
def circularShiftGroup (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  (circularShiftGLHom n).range

/-- Definitional unfolding of `circularShiftGroup`. -/
theorem circularShiftGroup_def (n : ℕ) :
    circularShiftGroup n = (circularShiftGLHom n).range := by rfl

/-- Membership in `circularShiftGroup n`. -/
@[simp, grind =]
theorem mem_circularShiftGroup_iff {n : ℕ} {M : Matrix.GeneralLinearGroup (Fin n) ℝ} :
    M ∈ circularShiftGroup n ↔ ∃ j : ℤ, permGLHom n (circularShiftPerm n j) = M := by
  simp only [circularShiftGroup_def, MonoidHom.mem_range, circularShiftGLHom, MonoidHom.comp_apply,
    circularShiftPermHom]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨Multiplicative.toAdd j, hj⟩,
    fun ⟨j, hj⟩ ↦ ⟨Multiplicative.ofAdd j, hj⟩⟩

/-- The `(n - #J)`-dimensional face `□^n_J` of `unitCube n` adjacent to `0` and spanned by the
unit vectors excluding indices in `J` (`p.tex:230-235`, `p.tex:1570`, `p.tex:1585`). -/
def unitCubeFace (n : ℕ) (J : Finset (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | (∀ i ∉ J, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i ∈ J, x i = 0}

/-- Definitional unfolding of `unitCubeFace`. -/
theorem unitCubeFace_def (n : ℕ) (J : Finset (Fin n)) :
    unitCubeFace n J =
      {x : EuclideanSpace ℝ (Fin n) | (∀ i ∉ J, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i ∈ J, x i = 0} := by
  rfl

/-- Membership characterization for `unitCubeFace`. -/
@[simp, grind =]
theorem mem_unitCubeFace_iff {n : ℕ} {J : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCubeFace n J ↔ (∀ i ∉ J, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i ∈ J, x i = 0 :=
  Iff.rfl

/-- Literal displayed formula `□^n_J := {∑_{i ∈ J} t_i e_i | 0 ≤ t_i ≤ 1}` from `p.tex:220-226`,
kept strictly to formalize the Section 2 / Section 6 erratum counterexample. -/
def unitCubeFaceLiteral (n : ℕ) (J : Finset (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | (∀ i ∈ J, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i ∉ J, x i = 0}

/-- Membership characterization for `unitCubeFaceLiteral`. -/
@[simp, grind =]
theorem mem_unitCubeFaceLiteral_iff {n : ℕ} {J : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCubeFaceLiteral n J ↔ (∀ i ∈ J, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i ∉ J, x i = 0 :=
  Iff.rfl

end MatricesAndCube

/-! ### 2. The $A_n$ root system, lattices, Voronoi cell, and orthogonal projections -/

section RootLatticeAn

/-- The root system `A_n = {e_i - e_j ∈ ℝ^{n+1} | i ≠ j}` (`p.tex:399-404`). -/
def anRoots (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | ∃ i j : Fin (n + 1), i ≠ j ∧
    x = EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)}

/-- Membership characterization for `anRoots`. -/
@[simp, grind =]
theorem mem_anRoots_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ anRoots n ↔ ∃ i j : Fin (n + 1), i ≠ j ∧
      x = EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) :=
  Iff.rfl

/-- The `(n + 1) × n` generator matrix `G_A` with columns `e_k - e_{k+1}` (`p.tex:530-539`). -/
def anGenMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (if i = j.castSucc then (1 : ℝ) else 0) - if i = j.succ then 1 else 0

/-- Entry evaluation of `anGenMatrix`. -/
@[simp, grind =]
theorem anGenMatrix_apply (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    anGenMatrix n i j = (if i = j.castSucc then (1 : ℝ) else 0) - if i = j.succ then 1 else 0 := by
  rfl

/-- The $A_n$ root lattice `ℤ_A^n = ℤ^{n+1} ∩ ℍ₁` inside `EuclideanSpace ℝ (Fin (n + 1))`. -/
def anLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin (n + 1))) where
  carrier := {x | (∀ i : Fin (n + 1), ∃ m : ℤ, x i = m) ∧ ∑ i : Fin (n + 1), x i = 0}
  add_mem' {x y} hx hy := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hx.1 i; obtain ⟨b, hb⟩ := hy.1 i
      exact ⟨a + b, by simp [ha, hb]⟩
    · simp only [PiLp.add_apply, Finset.sum_add_distrib, hx.2, hy.2, add_zero]
  zero_mem' := ⟨fun _ ↦ ⟨0, by simp⟩, by simp⟩
  smul_mem' c x hx := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hx.1 i
      exact ⟨c * a, by simp [ha]⟩
    · simp only [PiLp.smul_apply, zsmul_eq_mul, ← Finset.mul_sum, hx.2, mul_zero]

/-- Membership characterization for `anLattice`. -/
@[simp, grind =]
theorem mem_anLattice_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ anLattice n ↔ (∀ i : Fin (n + 1), ∃ m : ℤ, x i = m) ∧ ∑ i : Fin (n + 1), x i = 0 :=
  Iff.rfl

/-- The $A_n$ root lattice inside the canonical subspace
`EuclideanSpace.zeroSumHyperplane (n + 1)`. -/
def anSubspaceLattice (n : ℕ) : Submodule ℤ (EuclideanSpace.zeroSumHyperplane (n + 1)) where
  carrier := {z | ∀ i : Fin (n + 1), ∃ m : ℤ, (z : EuclideanSpace ℝ (Fin (n + 1))) i = m}
  add_mem' {x y} hx hy i := by
    obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by simp [ha, hb]⟩
  zero_mem' _ := ⟨0, by simp⟩
  smul_mem' c x hx i := by
    obtain ⟨a, ha⟩ := hx i
    exact ⟨c * a, by simp [ha]⟩

/-- Membership characterization for `anSubspaceLattice`. -/
@[simp, grind =]
theorem mem_anSubspaceLattice_iff {n : ℕ} {z : EuclideanSpace.zeroSumHyperplane (n + 1)} :
    z ∈ anSubspaceLattice n ↔
      ∀ i : Fin (n + 1), ∃ m : ℤ, (z : EuclideanSpace ℝ (Fin (n + 1))) i = m :=
  Iff.rfl

/-- The Voronoi cell `V(p)` of the $A_n$ lattice inside its ambient hyperplane
`ℍ₁ = zeroSumHyperplane (n + 1)`. -/
noncomputable def voronoiCellAn (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  Metric.voronoiCell (anLattice n : Set (EuclideanSpace ℝ (Fin (n + 1)))) p ∩
    (EuclideanSpace.zeroSumHyperplane (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1))))

/-- Definitional unfolding of `voronoiCellAn`. -/
theorem voronoiCellAn_def (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    voronoiCellAn n p =
      Metric.voronoiCell (anLattice n : Set (EuclideanSpace ℝ (Fin (n + 1)))) p ∩
        (EuclideanSpace.zeroSumHyperplane (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  rfl

/-- Membership characterization for `voronoiCellAn`. -/
@[simp, grind =]
theorem mem_voronoiCellAn_iff {n : ℕ} {p x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ voronoiCellAn n p ↔
      (∀ q ∈ anLattice n, dist x p ≤ dist x q) ∧ ∑ i : Fin (n + 1), x i = 0 := by
  simp only [voronoiCellAn_def, Set.mem_inter_iff, Metric.mem_voronoiCell_iff, SetLike.mem_coe,
    EuclideanSpace.mem_zeroSumHyperplane_iff]

/-- The `(n + 1) × (n + 1)` orthogonal projection matrix `Ξ = I_{n+1} - 1/(n+1) J_{n+1}` onto
`ℍ₁` along `𝟏` (`p.tex:553-563`). -/
noncomputable def xiMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  1 - ((n : ℝ) + 1)⁻¹ • allOnesMatrix (n + 1)

/-- Entry evaluation of `xiMatrix`. -/
@[simp, grind =]
theorem xiMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    xiMatrix n i j = (if i = j then (1 : ℝ) else 0) - ((n : ℝ) + 1)⁻¹ := by
  simp [xiMatrix, Matrix.one_apply]

/-- The `k`-th column vector `ξ_k` of `Ξ` in `EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable def xiVec (n : ℕ) (k : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i : Fin (n + 1) ↦ xiMatrix n i k

/-- Coordinate evaluation of `xiVec`. -/
@[simp, grind =]
theorem xiVec_apply (n : ℕ) (k i : Fin (n + 1)) :
    xiVec n k i = (if i = k then (1 : ℝ) else 0) - ((n : ℝ) + 1)⁻¹ := by
  simp [xiVec]

/-- The `(n + 1) × n` dual lattice generator matrix `G_{A*} = [ξ_1 … ξ_n]` (`p.tex:576-580`). -/
noncomputable def anDualGenMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ xiMatrix n i j.castSucc

/-- Entry evaluation of `anDualGenMatrix`. -/
@[simp, grind =]
theorem anDualGenMatrix_apply (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    anDualGenMatrix n i j = xiMatrix n i j.castSucc := by rfl

/-- The dual lattice `ℤ_{A*}^n` generated over `ℤ` by `ξ_0, …, ξ_{n-1}` (`p.tex:572`). -/
noncomputable def anDualLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin (n + 1))) :=
  Submodule.span ℤ (Set.range fun j : Fin n ↦ xiVec n j.castSucc)

/-- Definitional unfolding of `anDualLattice`. -/
theorem anDualLattice_def (n : ℕ) :
    anDualLattice n = Submodule.span ℤ (Set.range fun j : Fin n ↦ xiVec n j.castSucc) := by rfl

/-- The `n × (n + 1)` orthogonal projection matrix `P_n` mapping `ℍ₁` isometrically onto `ℝ^n`
(`p.tex:588-598`). -/
noncomputable def projMatrix (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  (1 - (((n : ℝ)⁻¹ * (1 + (Real.sqrt ((n : ℝ) + 1))⁻¹)) • allOnesMatrix n)) *
    Matrix.of fun i : Fin n ↦ fun j : Fin (n + 1) ↦
      if (j : ℕ) = n then (1 : ℝ) else if (j : ℕ) = i then -1 else 0

/-- Definitional unfolding of `projMatrix`. -/
theorem projMatrix_def (n : ℕ) :
    projMatrix n =
      (1 - (((n : ℝ)⁻¹ * (1 + (Real.sqrt ((n : ℝ) + 1))⁻¹)) • allOnesMatrix n)) *
        Matrix.of fun i : Fin n ↦ fun j : Fin (n + 1) ↦
          if (j : ℕ) = n then (1 : ℝ) else if (j : ℕ) = i then -1 else 0 := by rfl

/-- The FCC lattice generator matrix `G_fcc` (`p.tex:640-645`). -/
def fccGenMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]

/-- Definitional unfolding of `fccGenMatrix`. -/
theorem fccGenMatrix_def :
    fccGenMatrix = Matrix.of ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]] := by rfl

/-- The BCC lattice generator matrix `G_bcc` (`p.tex:647-653`). -/
noncomputable def bccGenMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • Matrix.of ![![-1, 1, 1], ![1, -1, 1], ![1, 1, -1]]

/-- Definitional unfolding of `bccGenMatrix`. -/
theorem bccGenMatrix_def :
    bccGenMatrix = (1 / 2 : ℝ) • Matrix.of ![![-1, 1, 1], ![1, -1, 1], ![1, 1, -1]] := by rfl

end RootLatticeAn

/-! ### 3. Fundamental simplex, hyper-rhombi, $\rhomb{\mathcal{J}}$, and boundary subgroups -/

section SimplicesAndRhombi

/-- The `j`-th vertex `v_j = ∑_{i < j} ξ_i` (`0 ≤ j ≤ n`) of the fundamental simplex `σ₀`
(`p.tex:727-743`). -/
noncomputable def fundVertex (n : ℕ) (j : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  ∑ i : Fin (n + 1), if (i : ℕ) < (j : ℕ) then xiVec n i else 0

/-- Definitional unfolding of `fundVertex`. -/
theorem fundVertex_def (n : ℕ) (j : Fin (n + 1)) :
    fundVertex n j = ∑ i : Fin (n + 1), if (i : ℕ) < (j : ℕ) then xiVec n i else 0 := by rfl

/-- The `0`-th vertex of `σ₀` is `0`. -/
@[simp]
theorem fundVertex_zero (n : ℕ) : fundVertex n 0 = 0 := by
  simp [fundVertex_def]

/-- The fundamental simplex `σ₀ = convexHull ℝ {v_j | 0 ≤ j ≤ n}` (`p.tex:752-755`). -/
noncomputable def fundSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  convexHull ℝ (Set.range (fundVertex n))

/-- Definitional unfolding of `fundSimplex`. -/
theorem fundSimplex_def (n : ℕ) :
    fundSimplex n = convexHull ℝ (Set.range (fundVertex n)) := by rfl

/-- The roof `convexHull ℝ {v_j | 1 ≤ j ≤ n}` of the fundamental simplex `σ₀` (`p.tex:765-772`). -/
noncomputable def fundRoof (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  convexHull ℝ (fundVertex n '' {j : Fin (n + 1) | 0 < (j : ℕ)})

/-- Definitional unfolding of `fundRoof`. -/
theorem fundRoof_def (n : ℕ) :
    fundRoof n = convexHull ℝ (fundVertex n '' {j : Fin (n + 1) | 0 < (j : ℕ)}) := by rfl

/-- A `k`-dimensional parallelepiped in `E`: a translate `x₀ +ᵥ parallelepiped v` of the
parallelepiped spanned by `k` linearly independent vectors `v : Fin k → E`. -/
def IsParallelepiped {E : Type*} [AddCommGroup E] [Module ℝ E] (k : ℕ) (P : Set E) : Prop :=
  ∃ (x₀ : E) (v : Fin k → E), LinearIndependent ℝ v ∧ P = x₀ +ᵥ parallelepiped v

/-- Definitional unfolding of `IsParallelepiped`. -/
theorem isParallelepiped_def {E : Type*} [AddCommGroup E] [Module ℝ E] (k : ℕ) (P : Set E) :
    IsParallelepiped k P =
      (∃ (x₀ : E) (v : Fin k → E), LinearIndependent ℝ v ∧ P = x₀ +ᵥ parallelepiped v) := by
  rfl

/-- Membership characterization for `IsParallelepiped`. -/
@[simp, grind =]
theorem isParallelepiped_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ} {P : Set E} :
    IsParallelepiped k P ↔
      ∃ (x₀ : E) (v : Fin k → E), LinearIndependent ℝ v ∧ P = x₀ +ᵥ parallelepiped v :=
  Iff.rfl

/-- Recursive definition of a `k`-dimensional **hyper-rhombus** (`p.tex:841-847`):
for `k = 2`, a `2`-dimensional rhombus (parallelogram with equal edge lengths); for `k ≥ 3`, a
`k`-dimensional parallelepiped all of whose `(k - 1)`-dimensional faces are mutually congruent
`(k - 1)`-dimensional hyper-rhombi (with `k = 1` representing a `1`-dimensional segment so `k = 2`
equivalently characterizes parallelograms whose `1`-faces are all congruent). -/
def IsHyperRhombus {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ℕ → Set E → Prop
  | 0, _ => False
  | 1, P => IsParallelepiped 1 P
  | 2, P => ∃ (x₀ : E) (v : Fin 2 → E),
      LinearIndependent ℝ v ∧ ‖v 0‖ = ‖v 1‖ ∧ P = x₀ +ᵥ parallelepiped v
  | k + 3, P => IsParallelepiped (k + 3) P ∧
      (∀ F : Set E, Convex.IsKFace P (k + 2) F → IsHyperRhombus (k + 2) F) ∧
      (∀ F₁ F₂ : Set E, Convex.IsKFace P (k + 2) F₁ → Convex.IsKFace P (k + 2) F₂ →
        F₁.AreCongruent F₂)

/-- Definitional unfolding of `IsHyperRhombus 0`. -/
theorem isHyperRhombus_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} : IsHyperRhombus 0 P ↔ False := Iff.rfl

/-- Definitional unfolding of `IsHyperRhombus 1`. -/
theorem isHyperRhombus_one_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} : IsHyperRhombus 1 P ↔ IsParallelepiped 1 P := Iff.rfl

/-- Definitional unfolding of `IsHyperRhombus 2` (a `2`-dimensional rhombus). -/
theorem isHyperRhombus_two_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} :
    IsHyperRhombus 2 P ↔ ∃ (x₀ : E) (v : Fin 2 → E),
      LinearIndependent ℝ v ∧ ‖v 0‖ = ‖v 1‖ ∧ P = x₀ +ᵥ parallelepiped v :=
  Iff.rfl

/-- Definitional unfolding of `IsHyperRhombus (k + 3)`. -/
theorem isHyperRhombus_succ_succ_succ_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {P : Set E} :
    IsHyperRhombus (k + 3) P ↔ IsParallelepiped (k + 3) P ∧
      (∀ F : Set E, Convex.IsKFace P (k + 2) F → IsHyperRhombus (k + 2) F) ∧
      (∀ F₁ F₂ : Set E, Convex.IsKFace P (k + 2) F₁ → Convex.IsKFace P (k + 2) F₂ →
        F₁.AreCongruent F₂) :=
  Iff.rfl

/-- The sub-parallelepiped `◇_J` spanned by the columns of `Ξ` outside `J` (`p.tex:867-875`). -/
noncomputable def rhombCell (n : ℕ) (J : Finset (Fin (n + 1))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  Convex.zonotope (Finset.univ \ J) (xiVec n)

/-- Definitional unfolding of `rhombCell`. -/
theorem rhombCell_def (n : ℕ) (J : Finset (Fin (n + 1))) :
    rhombCell n J = Convex.zonotope (Finset.univ \ J) (xiVec n) := by rfl

/-- Membership characterization for `rhombCell`. -/
@[simp, grind =]
theorem mem_rhombCell_iff {n : ℕ} {J : Finset (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ rhombCell n J ↔ ∃ t : Fin (n + 1) → ℝ,
      (∀ i ∉ J, 0 ≤ t i ∧ t i ≤ 1) ∧ ∑ i ∈ Finset.univ \ J, t i • xiVec n i = x := by
  simp [rhombCell_def, Convex.mem_zonotope_iff]

/-- Embedding of `Equiv.Perm (Fin n)` into `Equiv.Perm (Fin (n + 1))` acting on the first `n`
coordinates and fixing `Fin.last n`. -/
def embedUpperPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := Fin.lastCases (Fin.last n) (fun k ↦ (σ k).castSucc) i
  invFun i := Fin.lastCases (Fin.last n) (fun k ↦ (σ.symm k).castSucc) i
  left_inv i := by
    induction i using Fin.lastCases with
    | last => simp
    | cast k => simp
  right_inv i := by
    induction i using Fin.lastCases with
    | last => simp
    | cast k => simp

/-- Group homomorphism `embedUpperPermHom : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1))`. -/
def embedUpperPermHom (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) where
  toFun := embedUpperPerm
  map_one' := by
    ext i
    induction i using Fin.lastCases <;> simp [embedUpperPerm]
  map_mul' σ τ := by
    ext i
    induction i using Fin.lastCases <;> simp [embedUpperPerm]

/-- Evaluation of `embedUpperPerm` on `k.castSucc`. -/
@[simp]
theorem embedUpperPerm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    embedUpperPerm σ k.castSucc = (σ k).castSucc := by
  simp [embedUpperPerm]

/-- Evaluation of `embedUpperPerm` on `Fin.last n`. -/
@[simp]
theorem embedUpperPerm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    embedUpperPerm σ (Fin.last n) = Fin.last n := by
  simp [embedUpperPerm]

private def midMap {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin (m + 2)) : Fin (m + 2) :=
  if h : 0 < i.1 ∧ i.1 < m + 1 then ⟨(σ ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩ else i

private lemma midMap_pos {m : ℕ} (σ : Equiv.Perm (Fin m)) {i : Fin (m + 2)}
    (h : 0 < i.1 ∧ i.1 < m + 1) :
    (midMap σ i).1 = (σ ⟨i.1 - 1, by omega⟩).1 + 1 := by
  change (if h' : 0 < i.1 ∧ i.1 < m + 1 then
    (⟨(σ ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩ : Fin (m + 2)) else i).1 = _
  rw [dite_eq_left h]

private lemma midMap_neg {m : ℕ} (σ : Equiv.Perm (Fin m)) {i : Fin (m + 2)}
    (h : ¬ (0 < i.1 ∧ i.1 < m + 1)) :
    midMap σ i = i :=
  dite_eq_right h

private def embedMiddlePermAux {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 2)) where
  toFun := midMap σ
  invFun := midMap σ.symm
  left_inv i := by
    by_cases h : 0 < i.1 ∧ i.1 < m + 1
    · set j := midMap σ i
      have hj1 : j.1 = (σ ⟨i.1 - 1, by omega⟩).1 + 1 := midMap_pos σ h
      have hj : 0 < j.1 ∧ j.1 < m + 1 := by rw [hj1]; exact ⟨Nat.succ_pos _, by omega⟩
      refine Fin.ext ?_
      rw [midMap_pos σ.symm hj]
      have hsub : (⟨j.1 - 1, by omega⟩ : Fin m) = σ ⟨i.1 - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hsub, Equiv.symm_apply_apply]
      dsimp; omega
    · rw [midMap_neg σ h, midMap_neg σ.symm h]
  right_inv i := by
    by_cases h : 0 < i.1 ∧ i.1 < m + 1
    · set j := midMap σ.symm i
      have hj1 : j.1 = (σ.symm ⟨i.1 - 1, by omega⟩).1 + 1 := midMap_pos σ.symm h
      have hj : 0 < j.1 ∧ j.1 < m + 1 := by rw [hj1]; exact ⟨Nat.succ_pos _, by omega⟩
      refine Fin.ext ?_
      rw [midMap_pos σ hj]
      have hsub : (⟨j.1 - 1, by omega⟩ : Fin m) = σ.symm ⟨i.1 - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hsub, Equiv.apply_symm_apply]
      dsimp; omega
    · rw [midMap_neg σ.symm h, midMap_neg σ h]

/-- Embedding of `Equiv.Perm (Fin (n - 1))` into `Equiv.Perm (Fin (n + 1))` fixing `0` and
`Fin.last n` (`G₂`, `p.tex:1235-1244`). -/
def embedMiddlePerm {n : ℕ} (σ : Equiv.Perm (Fin (n - 1))) : Equiv.Perm (Fin (n + 1)) :=
  match n with
  | 0 => 1
  | _ + 1 => embedMiddlePermAux σ

/-- `embedMiddlePerm` fixes `0`. -/
@[simp]
theorem embedMiddlePerm_zero {n : ℕ} (σ : Equiv.Perm (Fin (n - 1))) :
    embedMiddlePerm σ 0 = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    change midMap σ 0 = 0
    exact midMap_neg σ (by simp)

/-- `embedMiddlePerm` fixes `Fin.last n`. -/
@[simp]
theorem embedMiddlePerm_last {n : ℕ} (σ : Equiv.Perm (Fin (n - 1))) :
    embedMiddlePerm σ (Fin.last n) = Fin.last n := by
  cases n with
  | zero => rfl
  | succ m =>
    change midMap σ (Fin.last (m + 1)) = Fin.last (m + 1)
    exact midMap_neg σ (by simp)

/-- Evaluation of `embedMiddlePerm` on middle indices `r.castSucc.succ` for `n = m + 1`. -/
@[simp]
theorem embedMiddlePerm_castSucc_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (r : Fin m) :
    embedMiddlePerm (n := m + 1) σ r.castSucc.succ = (σ r).castSucc.succ := by
  have hr1 : 0 < (r.castSucc.succ : Fin (m + 2)).1 := by simp
  have hr2 : (r.castSucc.succ : Fin (m + 2)).1 < m + 1 := by simp
  refine Fin.ext ?_
  change (midMap σ r.castSucc.succ).1 = ((σ r).castSucc.succ : Fin (m + 2)).1
  rw [midMap_pos σ ⟨hr1, hr2⟩]
  have hsub : (⟨(r.castSucc.succ : Fin (m + 2)).1 - 1, by omega⟩ : Fin m) = r := by
    ext; simp
  rw [hsub]
  simp

/-- Group homomorphism
`embedMiddlePermHom : Equiv.Perm (Fin (n - 1)) →* Equiv.Perm (Fin (n + 1))`. -/
def embedMiddlePermHom (n : ℕ) : Equiv.Perm (Fin (n - 1)) →* Equiv.Perm (Fin (n + 1)) where
  toFun := embedMiddlePerm
  map_one' := by
    cases n with
    | zero => rfl
    | succ m =>
      refine Equiv.ext fun i ↦ ?_
      change midMap (1 : Equiv.Perm (Fin m)) i = i
      by_cases h : 0 < i.1 ∧ i.1 < m + 1
      · refine Fin.ext ?_
        rw [midMap_pos _ h]
        simp; omega
      · exact midMap_neg _ h
  map_mul' σ τ := by
    cases n with
    | zero => rfl
    | succ m =>
      refine Equiv.ext fun i ↦ ?_
      change midMap (σ * τ) i = midMap σ (midMap τ i)
      by_cases h : 0 < i.1 ∧ i.1 < m + 1
      · set j := midMap τ i
        have hj1 : j.1 = (τ ⟨i.1 - 1, by omega⟩).1 + 1 := midMap_pos τ h
        have hj : 0 < j.1 ∧ j.1 < m + 1 := by rw [hj1]; exact ⟨Nat.succ_pos _, by omega⟩
        refine Fin.ext ?_
        rw [midMap_pos (σ * τ) h, midMap_pos σ hj]
        have hsub : (⟨j.1 - 1, by omega⟩ : Fin m) = τ ⟨i.1 - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hsub]
        rfl
      · rw [midMap_neg (σ * τ) h, midMap_neg τ h, midMap_neg σ h]

/-- The subgroup `G₁` permuting the first `n` coordinates (`p.tex:1035-1042`). -/
def groupG1 (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :=
  ((permGLHom (n + 1)).comp (embedUpperPermHom n)).range

/-- Definitional unfolding of `groupG1`. -/
theorem groupG1_def (n : ℕ) :
    groupG1 n = ((permGLHom (n + 1)).comp (embedUpperPermHom n)).range := by rfl

/-- Membership characterization for `groupG1`. -/
@[simp, grind =]
theorem mem_groupG1_iff {n : ℕ} {M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ} :
    M ∈ groupG1 n ↔ ∃ σ : Equiv.Perm (Fin n), permGLHom (n + 1) (embedUpperPerm σ) = M :=
  Iff.rfl

/-- The subgroup `G₂` permuting the middle `n - 1` coordinates (`p.tex:1235-1244`). -/
def groupG2 (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :=
  ((permGLHom (n + 1)).comp (embedMiddlePermHom n)).range

/-- Definitional unfolding of `groupG2`. -/
theorem groupG2_def (n : ℕ) :
    groupG2 n = ((permGLHom (n + 1)).comp (embedMiddlePermHom n)).range := by rfl

/-- Membership characterization for `groupG2`. -/
@[simp, grind =]
theorem mem_groupG2_iff {n : ℕ} {M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ} :
    M ∈ groupG2 n ↔
      ∃ σ : Equiv.Perm (Fin (n - 1)), permGLHom (n + 1) (embedMiddlePerm σ) = M :=
  Iff.rfl

/-- The subgroup `G₃` circularly shifting the first `n` coordinates (`p.tex:1326-1334`). -/
def groupG3 (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :=
  ((permGLHom (n + 1)).comp ((embedUpperPermHom n).comp (circularShiftPermHom n))).range

/-- Definitional unfolding of `groupG3`. -/
theorem groupG3_def (n : ℕ) :
    groupG3 n =
      ((permGLHom (n + 1)).comp ((embedUpperPermHom n).comp (circularShiftPermHom n))).range := by
  rfl

/-- Membership characterization for `groupG3`. -/
@[simp, grind =]
theorem mem_groupG3_iff {n : ℕ} {M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ} :
    M ∈ groupG3 n ↔
      ∃ j : ℤ, permGLHom (n + 1) (embedUpperPerm (circularShiftPerm n j)) = M := by
  simp only [groupG3_def, MonoidHom.mem_range, MonoidHom.comp_apply, embedUpperPermHom,
    circularShiftPermHom]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨Multiplicative.toAdd j, hj⟩,
    fun ⟨j, hj⟩ ↦ ⟨Multiplicative.ofAdd j, hj⟩⟩

end SimplicesAndRhombi

/-! ### 4. The checkerboard lattice $D_m$ and its Voronoi cell -/

section RootLatticeDn

/-- The checkerboard lattice `ℤ_D^m = {x ∈ ℤ^m | x · 𝟏 is even}` (`p.tex:1636-1640`). -/
def dnLattice (m : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin m)) where
  carrier := {x | (∀ i : Fin m, ∃ z : ℤ, x i = z) ∧ ∃ k : ℤ, ∑ i : Fin m, x i = 2 * k}
  add_mem' {x y} hx hy := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hx.1 i; obtain ⟨b, hb⟩ := hy.1 i
      exact ⟨a + b, by simp [ha, hb]⟩
    · obtain ⟨k₁, hk₁⟩ := hx.2; obtain ⟨k₂, hk₂⟩ := hy.2
      exact ⟨k₁ + k₂, by
        simp only [PiLp.add_apply, Finset.sum_add_distrib, hk₁, hk₂, Int.cast_add]; ring⟩
  zero_mem' := ⟨fun _ ↦ ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  smul_mem' c x hx := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hx.1 i
      exact ⟨c * a, by simp [ha]⟩
    · obtain ⟨k, hk⟩ := hx.2
      exact ⟨c * k, by
        simp only [PiLp.smul_apply, zsmul_eq_mul, ← Finset.mul_sum, hk, Int.cast_mul]; ring⟩

/-- Membership characterization for `dnLattice`. -/
@[simp, grind =]
theorem mem_dnLattice_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ dnLattice m ↔ (∀ i : Fin m, ∃ z : ℤ, x i = z) ∧ ∃ k : ℤ, ∑ i : Fin m, x i = 2 * k :=
  Iff.rfl

/-- Every `A_n` lattice point lies in `D_{n+1}` (`0` is even). -/
theorem anLattice_le_dnLattice (n : ℕ) : anLattice n ≤ dnLattice (n + 1) := by
  intro x hx
  rw [mem_anLattice_iff] at hx
  exact ⟨hx.1, 0, by simp [hx.2]⟩

/-- The Voronoi cell `V_{D_m}(p)` of `dnLattice m` inside `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def voronoiCellDn (m : ℕ) (p : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  Metric.voronoiCell (dnLattice m : Set (EuclideanSpace ℝ (Fin m))) p

/-- Definitional unfolding of `voronoiCellDn`. -/
theorem voronoiCellDn_def (m : ℕ) (p : EuclideanSpace ℝ (Fin m)) :
    voronoiCellDn m p = Metric.voronoiCell (dnLattice m : Set (EuclideanSpace ℝ (Fin m))) p := by
  rfl

/-- Membership characterization for `voronoiCellDn`. -/
@[simp, grind =]
theorem mem_voronoiCellDn_iff {m : ℕ} {p x : EuclideanSpace ℝ (Fin m)} :
    x ∈ voronoiCellDn m p ↔ ∀ q ∈ dnLattice m, dist x p ≤ dist x q := by
  simp only [voronoiCellDn_def, Metric.mem_voronoiCell_iff, SetLike.mem_coe]

end RootLatticeDn

end Papers.arxiv_2304_10186
