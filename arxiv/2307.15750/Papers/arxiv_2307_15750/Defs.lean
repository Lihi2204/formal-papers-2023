module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Di Bartolo, Gianmarco La Rosa,
   "Biderivations of complete Lie algebras", arXiv:2307.15750, https://arxiv.org/abs/2307.15750,
   DOI: https://doi.org/10.1142/s0219498825500161. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.Lie.OuterDerivation.Characteristic
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.Submodule
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Definitions and Matricial Setup for Lie Biderivations

This module sets up the core definitions and coordinate representations used in the
formalization of *Biderivations of complete Lie algebras* (`arXiv:2307.15750`). It bridges
`LieAlgebra.IsBiderivation` to the alternative derivation characterization, constructs the
submodule of biderivations, defines basis-relative coordinate forms, bilinear matrices, and
structure constants, provides symmetric/skew-symmetric biderivation helpers, and characterizes
two-step nilpotent Lie algebras via `LieModule.lowerCentralSeries`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_15750

open scoped Matrix

section BiderivationDefs

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Bridge between `LieAlgebra.IsBiderivation` and the left/right Leibniz biderivation
identities. -/
theorem isBiderivation_iff_cond1_cond2 {B : L →ₗ[R] L →ₗ[R] L} :
    LieAlgebra.IsBiderivation B ↔
      (∀ x y z : L, B ⁅x, y⁆ z = ⁅x, B y z⁆ + ⁅B x z, y⁆) ∧
        (∀ x y z : L, B x ⁅y, z⁆ = ⁅B x y, z⁆ + ⁅y, B x z⁆) := by
  rw [LieAlgebra.isBiderivation_iff, and_comm]
  refine and_congr ?_ Iff.rfl
  constructor <;> intro h x y z <;> rw [h x y z, add_comm]

/-- Alternative characterization of a Lie biderivation: fixing either argument produces a
`LieDerivation`. -/
def IsBiderivationAlt (B : L →ₗ[R] L →ₗ[R] L) : Prop :=
  (∀ x : L, ∃ D : LieDerivation R L L, (D : L →ₗ[R] L) = B x) ∧
    (∀ y : L, ∃ D : LieDerivation R L L, (D : L →ₗ[R] L) = B.flip y)

/-- Definitional unfolding of `IsBiderivationAlt`. -/
theorem isBiderivationAlt_def (B : L →ₗ[R] L →ₗ[R] L) :
    IsBiderivationAlt B =
      ((∀ x : L, ∃ D : LieDerivation R L L, (D : L →ₗ[R] L) = B x) ∧
        (∀ y : L, ∃ D : LieDerivation R L L, (D : L →ₗ[R] L) = B.flip y)) := (rfl)

/-- Characterization of `IsBiderivationAlt`. -/
@[simp]
theorem isBiderivationAlt_iff {B : L →ₗ[R] L →ₗ[R] L} :
    IsBiderivationAlt B ↔
      (∀ x : L, ∃ D : LieDerivation R L L, (D : L →ₗ[R] L) = B x) ∧
        (∀ y : L, ∃ D : LieDerivation R L L, (D : L →ₗ[R] L) = B.flip y) := Iff.rfl

/-- Fixing the right argument `y` of a Lie biderivation `B` yields a `LieDerivation R L L`. -/
def toLieDerivationRight {B : L →ₗ[R] L →ₗ[R] L} (hB : LieAlgebra.IsBiderivation B) (y : L) :
    LieDerivation R L L where
  toLinearMap := B.flip y
  leibniz' a b := by
    change B ⁅a, b⁆ y = ⁅a, B b y⁆ - ⁅b, B a y⁆
    rw [hB.2 a b y, add_comm, sub_eq_add_neg, lie_skew]

/-- Definitional unfolding of `toLieDerivationRight` as a linear map. -/
theorem toLieDerivationRight_def {B : L →ₗ[R] L →ₗ[R] L}
    (hB : LieAlgebra.IsBiderivation B) (y : L) :
    ((toLieDerivationRight hB y : LieDerivation R L L) : L →ₗ[R] L) = B.flip y := (rfl)

/-- Application formula for `toLieDerivationRight`. -/
@[simp]
theorem toLieDerivationRight_apply {B : L →ₗ[R] L →ₗ[R] L}
    (hB : LieAlgebra.IsBiderivation B) (y x : L) :
    toLieDerivationRight hB y x = B x y := (rfl)

/-- A bilinear map is a Lie biderivation if and only if fixing either argument yields a Lie
derivation. -/
theorem isBiderivation_iff_alt {B : L →ₗ[R] L →ₗ[R] L} :
    LieAlgebra.IsBiderivation B ↔ IsBiderivationAlt B := by
  rw [LieAlgebra.isBiderivation_iff, isBiderivationAlt_iff]
  constructor
  · intro hB
    have hB' : LieAlgebra.IsBiderivation B := LieAlgebra.isBiderivation_iff.mpr hB
    exact ⟨fun x ↦ ⟨hB'.toLieDerivationLeft x, rfl⟩,
      fun y ↦ ⟨toLieDerivationRight hB' y, rfl⟩⟩
  · rintro ⟨hL, hR⟩
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · rcases hL x with ⟨D, hD⟩
      have h1 : ∀ w, B x w = D w := fun w ↦ (LinearMap.congr_fun hD w).symm
      rw [h1 ⁅y, z⁆, h1 y, h1 z]
      have hleib := D.leibniz' y z
      change D ⁅y, z⁆ = ⁅y, D z⁆ - ⁅z, D y⁆ at hleib
      rw [hleib, sub_eq_add_neg, lie_skew, add_comm]
    · rcases hR z with ⟨D, hD⟩
      have h1 : ∀ w, B w z = D w := fun w ↦ (LinearMap.congr_fun hD w).symm
      rw [h1 ⁅x, y⁆, h1 x, h1 y]
      have hleib := D.leibniz' x y
      change D ⁅x, y⁆ = ⁅x, D y⁆ - ⁅y, D x⁆ at hleib
      rw [hleib, sub_eq_add_neg, lie_skew, add_comm]

end BiderivationDefs

section BiderivationSubmodule

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The `R`-submodule of all Lie biderivations of `L`. -/
def biderivationSubmodule :
    Submodule R (L →ₗ[R] L →ₗ[R] L) where
  carrier := {B | LieAlgebra.IsBiderivation B}
  add_mem' {B₁ B₂} h₁ h₂ := by
    change LieAlgebra.IsBiderivation B₁ at h₁
    change LieAlgebra.IsBiderivation B₂ at h₂
    change LieAlgebra.IsBiderivation (B₁ + B₂)
    rw [LieAlgebra.isBiderivation_iff] at h₁ h₂ ⊢
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · simp only [LinearMap.add_apply, h₁.1, h₂.1, add_lie, lie_add]
      abel
    · simp only [LinearMap.add_apply, h₁.2, h₂.2, add_lie, lie_add]
      abel
  zero_mem' := by
    change LieAlgebra.IsBiderivation (0 : L →ₗ[R] L →ₗ[R] L)
    rw [LieAlgebra.isBiderivation_iff]
    simp
  smul_mem' c {B} hB := by
    change LieAlgebra.IsBiderivation B at hB
    change LieAlgebra.IsBiderivation (c • B)
    rw [LieAlgebra.isBiderivation_iff] at hB ⊢
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · simp only [LinearMap.smul_apply, hB.1, smul_add, smul_lie, lie_smul]
    · simp only [LinearMap.smul_apply, hB.2, smul_add, smul_lie, lie_smul]

/-- Carrier unfolding of `biderivationSubmodule`. -/
theorem biderivationSubmodule_def :
    (biderivationSubmodule R L : Set (L →ₗ[R] L →ₗ[R] L)) =
      {B | LieAlgebra.IsBiderivation B} := (rfl)

end BiderivationSubmodule

/-- Membership in `biderivationSubmodule` is equivalent to `LieAlgebra.IsBiderivation`. -/
@[simp]
theorem mem_biderivationSubmodule_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {B : L →ₗ[R] L →ₗ[R] L} :
    B ∈ biderivationSubmodule R L ↔ LieAlgebra.IsBiderivation B := Iff.rfl

section MatricialDefs

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

/-- The `k`-th coordinate bilinear form `β_k(x, y) = b.repr (B x y) k` of a bilinear map `B`
with respect to a basis `b`. -/
noncomputable def bilinCoordForm (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L)
    (k : Fin n) : L →ₗ[R] L →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y ↦ b.repr (B x y) k)
    (fun x₁ x₂ y ↦ by simp)
    (fun c x y ↦ by simp)
    (fun x y₁ y₂ ↦ by simp)
    (fun c x y ↦ by simp)

/-- Definitional unfolding of `bilinCoordForm`. -/
theorem bilinCoordForm_def (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L) (k : Fin n) :
    bilinCoordForm b B k =
      LinearMap.mk₂ R (fun x y ↦ b.repr (B x y) k)
        (fun x₁ x₂ y ↦ by simp) (fun c x y ↦ by simp)
        (fun x y₁ y₂ ↦ by simp) (fun c x y ↦ by simp) := (rfl)

/-- Application formula for `bilinCoordForm`. -/
@[simp]
theorem bilinCoordForm_apply (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L)
    (k : Fin n) (x y : L) :
    bilinCoordForm b B k x y = b.repr (B x y) k := (rfl)

/-- The `k`-th matrix `B_k` associated with a bilinear map `B` in basis `b`, whose `(i, j)`-entry
is `b.repr (B (b i) (b j)) k`. -/
noncomputable def bilinMatrix (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L)
    (k : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ b.repr (B (b i) (b j)) k

/-- Definitional unfolding of `bilinMatrix`. -/
theorem bilinMatrix_def (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L) (k : Fin n) :
    bilinMatrix b B k = Matrix.of fun i j ↦ b.repr (B (b i) (b j)) k := (rfl)

/-- Entrywise formula for `bilinMatrix`. -/
@[simp]
theorem bilinMatrix_apply (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L)
    (k i j : Fin n) :
    bilinMatrix b B k i j = b.repr (B (b i) (b j)) k := (rfl)

/-- The linear map sending a bilinear map `B : L →ₗ[R] L →ₗ[R] L` to its `n`-tuple of matrices
`k ↦ bilinMatrix b B k`. -/
noncomputable def bilinMatrixTuple (b : Module.Basis (Fin n) R L) :
    (L →ₗ[R] L →ₗ[R] L) →ₗ[R] (Fin n → Matrix (Fin n) (Fin n) R) where
  toFun B k := bilinMatrix b B k
  map_add' B₁ B₂ := by
    ext k i j
    simp
  map_smul' c B := by
    ext k i j
    simp

/-- Definitional unfolding of `bilinMatrixTuple`. -/
theorem bilinMatrixTuple_def (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L) :
    bilinMatrixTuple b B = fun k ↦ bilinMatrix b B k := (rfl)

/-- Coordinate formula for `bilinMatrixTuple`. -/
@[simp]
theorem bilinMatrixTuple_apply (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L)
    (k : Fin n) :
    bilinMatrixTuple b B k = bilinMatrix b B k := (rfl)

/-- The matricial representation map `F : BiDer(L) → M_n(R)^n` restricting `bilinMatrixTuple`
to `biderivationSubmodule R L`. -/
noncomputable def biderMatrixMap (b : Module.Basis (Fin n) R L) :
    biderivationSubmodule R L →ₗ[R] (Fin n → Matrix (Fin n) (Fin n) R) :=
  (bilinMatrixTuple b).comp (biderivationSubmodule R L).subtype

/-- Definitional unfolding of `biderMatrixMap`. -/
theorem biderMatrixMap_def (b : Module.Basis (Fin n) R L) :
    biderMatrixMap b = (bilinMatrixTuple b).comp (biderivationSubmodule R L).subtype := (rfl)

/-- Coordinate formula for `biderMatrixMap`. -/
@[simp]
theorem biderMatrixMap_apply (b : Module.Basis (Fin n) R L) (B : biderivationSubmodule R L)
    (k : Fin n) :
    biderMatrixMap b B k = bilinMatrix b B.1 k := (rfl)

/-- The structure constant `c_{ij}^k = b.repr ⁅b i, b j⁆ k` of `L` in basis `b`. -/
noncomputable def structureConst (b : Module.Basis (Fin n) R L) (i j k : Fin n) : R :=
  b.repr ⁅b i, b j⁆ k

/-- Definitional unfolding of `structureConst`. -/
theorem structureConst_def (b : Module.Basis (Fin n) R L) (i j k : Fin n) :
    structureConst b i j k = b.repr ⁅b i, b j⁆ k := (rfl)

/-- Antisymmetry of structure constants in the lower indices: `c_{ji}^k = -c_{ij}^k`. -/
theorem structureConst_skew (b : Module.Basis (Fin n) R L) (i j k : Fin n) :
    structureConst b j i k = -structureConst b i j k := by
  rw [structureConst_def, structureConst_def, ← lie_skew, map_neg, Finsupp.coe_neg, Pi.neg_apply]

/-- Diagonal structure constants vanish: `c_{ii}^k = 0`. -/
@[simp]
theorem structureConst_self (b : Module.Basis (Fin n) R L) (i k : Fin n) :
    structureConst b i i k = 0 := by
  rw [structureConst_def, lie_self, map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- The `k`-th structure constant matrix `(A_k)_{ij} = c_{ij}^k` of `L` in basis `b`. -/
noncomputable def structureMatrix (b : Module.Basis (Fin n) R L) (k : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ structureConst b i j k

/-- Definitional unfolding of `structureMatrix`. -/
theorem structureMatrix_def (b : Module.Basis (Fin n) R L) (k : Fin n) :
    structureMatrix b k = Matrix.of fun i j ↦ structureConst b i j k := (rfl)

/-- Entrywise formula for `structureMatrix`. -/
@[simp]
theorem structureMatrix_apply (b : Module.Basis (Fin n) R L) (k i j : Fin n) :
    structureMatrix b k i j = structureConst b i j k := (rfl)

/-- Each structure constant matrix is skew-symmetric: `(A_k)ᵀ = -A_k`. -/
theorem structureMatrix_transpose (b : Module.Basis (Fin n) R L) (k : Fin n) :
    (structureMatrix b k)ᵀ = -structureMatrix b k := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, structureMatrix_apply]
  exact structureConst_skew b i j k

/-- Expansion of `B (b i) (b j)` in the basis `b`. -/
theorem bilin_basis_eq_sum (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L)
    (i j : Fin n) :
    B (b i) (b j) = ∑ k, bilinMatrix b B k i j • b k := by
  conv_lhs => rw [← b.sum_repr (B (b i) (b j))]
  rfl

/-- Expansion of `⁅b i, b j⁆` in the basis `b` using structure constants. -/
theorem bracket_basis_eq_sum (b : Module.Basis (Fin n) R L) (i j : Fin n) :
    ⁅b i, b j⁆ = ∑ k, structureConst b i j k • b k := by
  conv_lhs => rw [← b.sum_repr ⁅b i, b j⁆]
  rfl

/-- Coordinate bilinear form formula for `B x y` in terms of `bilinMatrix b B k`. -/
theorem bilin_repr_eq_dotProduct_mulVec (b : Module.Basis (Fin n) R L)
    (B : L →ₗ[R] L →ₗ[R] L) (x y : L) (k : Fin n) :
    b.repr (B x y) k = dotProduct (b.repr x) ((bilinMatrix b B k).mulVec (b.repr y)) := by
  have hcoord : b.repr (B x y) k = (b.coord k) (B x y) := rfl
  rw [hcoord]
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec, bilinMatrix_apply, Finset.mul_sum, Module.Basis.coord_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Coordinate bilinear form formula for `⁅x, y⁆` in terms of `structureMatrix b k`. -/
theorem bracket_repr_eq_dotProduct_mulVec (b : Module.Basis (Fin n) R L)
    (x y : L) (k : Fin n) :
    b.repr ⁅x, y⁆ k = dotProduct (b.repr x) ((structureMatrix b k).mulVec (b.repr y)) := by
  let br : L →ₗ[R] L →ₗ[R] L :=
    LinearMap.mk₂ R (fun u v ↦ ⁅u, v⁆) add_lie smul_lie lie_add lie_smul
  have h := bilin_repr_eq_dotProduct_mulVec b br x y k
  have hmat : bilinMatrix b br k = structureMatrix b k := by
    ext i j
    simp [br, structureConst_def]
  rw [hmat] at h
  exact h

end MatricialDefs

section SymmSkewHelpers

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A Lie biderivation `B` is symmetric if `B x y = B y x` for all `x, y : L`. -/
def IsSymmetricBiderivation (B : L →ₗ[R] L →ₗ[R] L) : Prop :=
  LieAlgebra.IsBiderivation B ∧ ∀ x y : L, B x y = B y x

/-- Definitional unfolding of `IsSymmetricBiderivation`. -/
theorem isSymmetricBiderivation_def (B : L →ₗ[R] L →ₗ[R] L) :
    IsSymmetricBiderivation B = (LieAlgebra.IsBiderivation B ∧ ∀ x y : L, B x y = B y x) := (rfl)

/-- Characterization of `IsSymmetricBiderivation`. -/
@[simp]
theorem isSymmetricBiderivation_iff {B : L →ₗ[R] L →ₗ[R] L} :
    IsSymmetricBiderivation B ↔ LieAlgebra.IsBiderivation B ∧ ∀ x y : L, B x y = B y x := Iff.rfl

/-- Twice the symmetric part `B + B.flip` of a bilinear map `B`. -/
def symmPart (B : L →ₗ[R] L →ₗ[R] L) : L →ₗ[R] L →ₗ[R] L :=
  B + B.flip

/-- Definitional unfolding of `symmPart`. -/
theorem symmPart_def (B : L →ₗ[R] L →ₗ[R] L) : symmPart B = B + B.flip := (rfl)

/-- Application formula for `symmPart`. -/
@[simp]
theorem symmPart_apply (B : L →ₗ[R] L →ₗ[R] L) (x y : L) :
    symmPart B x y = B x y + B y x := (rfl)

/-- Twice the skew-symmetric part `B - B.flip` of a bilinear map `B`. -/
def skewPart (B : L →ₗ[R] L →ₗ[R] L) : L →ₗ[R] L →ₗ[R] L :=
  B - B.flip

/-- Definitional unfolding of `skewPart`. -/
theorem skewPart_def (B : L →ₗ[R] L →ₗ[R] L) : skewPart B = B - B.flip := (rfl)

/-- Application formula for `skewPart`. -/
@[simp]
theorem skewPart_apply (B : L →ₗ[R] L →ₗ[R] L) (x y : L) :
    skewPart B x y = B x y - B y x := (rfl)

/-- Flipping the arguments of a Lie biderivation yields a Lie biderivation. -/
theorem isBiderivation_flip {B : L →ₗ[R] L →ₗ[R] L} (hB : LieAlgebra.IsBiderivation B) :
    LieAlgebra.IsBiderivation B.flip := by
  rw [LieAlgebra.isBiderivation_iff] at hB ⊢
  exact ⟨fun x y z ↦ hB.2 y z x, fun x y z ↦ hB.1 z x y⟩

/-- If `B` is a Lie biderivation, then `symmPart B = B + B.flip` is a symmetric biderivation. -/
theorem isSymmetricBiderivation_symmPart {B : L →ₗ[R] L →ₗ[R] L}
    (hB : LieAlgebra.IsBiderivation B) :
    IsSymmetricBiderivation (symmPart B) := by
  rw [isSymmetricBiderivation_iff]
  refine ⟨?_, fun x y ↦ by simp [add_comm]⟩
  rw [symmPart_def]
  exact (biderivationSubmodule R L).add_mem hB (isBiderivation_flip hB)

/-- If `B` is a Lie biderivation, then `skewPart B = B - B.flip` is a skew-symmetric
biderivation. -/
theorem isSkewSymmetricBiderivation_skewPart {B : L →ₗ[R] L →ₗ[R] L}
    (hB : LieAlgebra.IsBiderivation B) :
    LieAlgebra.IsSkewSymmetricBiderivation (skewPart B) := by
  rw [LieAlgebra.isSkewSymmetricBiderivation_iff]
  refine ⟨?_, fun x y ↦ by simp [neg_sub]⟩
  rw [skewPart_def]
  exact (biderivationSubmodule R L).sub_mem hB (isBiderivation_flip hB)

/-- Decomposition identity `symmPart B + skewPart B = 2 • B`. -/
theorem symmPart_add_skewPart (B : L →ₗ[R] L →ₗ[R] L) :
    symmPart B + skewPart B = (2 : R) • B := by
  ext x y
  simp [two_smul]

end SymmSkewHelpers

section TwoStepNilpotent

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A Lie algebra has vanishing second term of the lower central series if and only if its
derived ideal lies in its center. -/
theorem lowerCentralSeries_two_eq_bot_iff_derived_le_center :
    LieModule.lowerCentralSeries R L L 2 = ⊥ ↔
      LieAlgebra.derivedSeries R L 1 ≤ LieAlgebra.center R L := by
  have h1 : LieModule.lowerCentralSeries R L L 1 = LieAlgebra.derivedSeries R L 1 := by
    simp [LieModule.lowerCentralSeries_succ,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero]
  rw [LieModule.lowerCentralSeries_succ, h1, eq_bot_iff, LieSubmodule.lie_le_iff]
  constructor
  · intro h z hz
    rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
    intro x
    have hxz : ⁅x, z⁆ ∈ (⊥ : LieIdeal R L) := h x (by trivial) z hz
    simpa [LieSubmodule.mem_bot] using hxz
  · intro h x _ z hz
    rw [LieSubmodule.mem_bot]
    exact (LieModule.mem_maxTrivSubmodule R L L z).mp (h hz) x

end TwoStepNilpotent

end Papers.arxiv_2307_15750
