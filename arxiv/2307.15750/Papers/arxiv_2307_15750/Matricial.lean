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

public import Papers.arxiv_2307_15750.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Lie.TransferInstance
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.Submodule

/-!
# Matricial Characterization of Lie Biderivations and Two-Step Nilpotent Lie Algebras

This module formalizes the matricial approach to Lie biderivations and the results on two-step
nilpotent Lie algebras from *Biderivations of complete Lie algebras* (`arXiv:2307.15750`). It
establishes:

* injectivity of the matrix tuple and biderivation matrix representation maps;
* characterization of Lie biderivations via structure constants, together with a counterexample to
  the misprinted index in the second identity of the source paper;
* characterization of Lie biderivations via row-stack and transposed column-stack derivation
  matrices, together with a counterexample to the untransposed column-stack formulation;
* the two-dimensional non-abelian Lie algebra `L22` witnessing a matrix pair outside the image of
  the biderivation representation;
* transfer of the Lie algebra structure from a Lie subalgebra of matrix tuples back to the
  submodule of biderivations;
* invariance of the derived ideal under biderivations and vanishing of biderivations on pairs of
  commutators in two-step nilpotent Lie algebras.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_15750

open scoped Matrix

section Injectivity

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

/-- The matrix tuple representation of bilinear maps with respect to a basis `b` is injective. -/
theorem bilinMatrixTuple_injective (b : Module.Basis (Fin n) R L) :
    Function.Injective (bilinMatrixTuple b) := by
  intro B₁ B₂ h
  refine b.ext fun i ↦ b.ext fun j ↦ b.repr.injective ?_
  ext k
  have hk := congr_arg (fun f ↦ f k i j) h
  simpa only [bilinMatrixTuple_apply, bilinMatrix_apply] using hk

/-- The matricial representation map `biderMatrixMap b : BiDer(L) → M_n(R)^n` is injective. -/
theorem biderMatrixMap_injective (b : Module.Basis (Fin n) R L) :
    Function.Injective (biderMatrixMap b) := by
  rw [biderMatrixMap_def]
  exact (bilinMatrixTuple_injective b).comp Subtype.val_injective

end Injectivity

section StructureConstants

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

private theorem repr_bilin_bracket_right (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L)
    (i j k r : Fin n) :
    b.repr (B (b i) ⁅b j, b k⁆) r = ∑ t, structureConst b j k t * bilinMatrix b B r i t := by
  rw [← Module.Basis.coord_apply, bracket_basis_eq_sum b j k]
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply, bilinMatrix_apply]

private theorem repr_bracket_bilin_right (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L)
    (i j k r : Fin n) :
    b.repr (⁅B (b i) (b j), b k⁆ + ⁅b j, B (b i) (b k)⁆) r =
      ∑ t, (structureConst b t k r * bilinMatrix b B t i j +
        structureConst b j t r * bilinMatrix b B t i k) := by
  rw [← Module.Basis.coord_apply]
  conv_lhs => rw [bilin_basis_eq_sum b B i j, bilin_basis_eq_sum b B i k]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_add, map_sum, map_smul, smul_eq_mul,
    Module.Basis.coord_apply, ← Finset.sum_add_distrib, ← structureConst_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

private theorem repr_bilin_bracket_left (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L)
    (i j k r : Fin n) :
    b.repr (B ⁅b i, b j⁆ (b k)) r = ∑ t, structureConst b i j t * bilinMatrix b B r t k := by
  rw [← Module.Basis.coord_apply, bracket_basis_eq_sum b i j]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Module.Basis.coord_apply, bilinMatrix_apply]

private theorem repr_bracket_bilin_left (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L)
    (i j k r : Fin n) :
    b.repr (⁅B (b i) (b k), b j⁆ + ⁅b i, B (b j) (b k)⁆) r =
      ∑ t, (structureConst b t j r * bilinMatrix b B t i k +
        structureConst b i t r * bilinMatrix b B t j k) := by
  rw [← Module.Basis.coord_apply]
  conv_lhs => rw [bilin_basis_eq_sum b B i k, bilin_basis_eq_sum b B j k]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_add, map_sum, map_smul, smul_eq_mul,
    Module.Basis.coord_apply, ← Finset.sum_add_distrib, ← structureConst_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Characterization of Lie biderivations in terms of basis matrices and structure constants. -/
theorem isBiderivation_iff_structureConst (b : Module.Basis (Fin n) R L)
    (B : L →ₗ[R] L →ₗ[R] L) :
    LieAlgebra.IsBiderivation B ↔
      (∀ i j k r,
        ∑ t, structureConst b j k t * bilinMatrix b B r i t =
          ∑ t, (structureConst b t k r * bilinMatrix b B t i j +
            structureConst b j t r * bilinMatrix b B t i k)) ∧
      (∀ i j k r,
        ∑ t, structureConst b i j t * bilinMatrix b B r t k =
          ∑ t, (structureConst b t j r * bilinMatrix b B t i k +
            structureConst b i t r * bilinMatrix b B t j k)) := by
  rw [LieAlgebra.isBiderivation_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j k r ↦ ?_, fun i j k r ↦ ?_⟩
    · rw [← repr_bilin_bracket_right b B i j k r, ← repr_bracket_bilin_right b B i j k r,
        h1 (b i) (b j) (b k)]
    · rw [← repr_bilin_bracket_left b B i j k r, ← repr_bracket_bilin_left b B i j k r,
        h2 (b i) (b j) (b k)]
  · rintro ⟨h1, h2⟩
    have hb1 : ∀ i j k, B (b i) ⁅b j, b k⁆ = ⁅B (b i) (b j), b k⁆ + ⁅b j, B (b i) (b k)⁆ := by
      intro i j k
      apply b.repr.injective
      ext r
      rw [repr_bilin_bracket_right, repr_bracket_bilin_right]
      exact h1 i j k r
    have hb2 : ∀ i j k, B ⁅b i, b j⁆ (b k) = ⁅B (b i) (b k), b j⁆ + ⁅b i, B (b j) (b k)⁆ := by
      intro i j k
      apply b.repr.injective
      ext r
      rw [repr_bilin_bracket_left, repr_bracket_bilin_left]
      exact h2 i j k r
    have h1_z : ∀ i j (z : L), B (b i) ⁅b j, z⁆ = ⁅B (b i) (b j), z⁆ + ⁅b j, B (b i) z⁆ := by
      intro i j z
      rw [← b.sum_repr z]
      simp only [map_sum, lie_sum, map_smul, lie_smul, ← Finset.sum_add_distrib, ← smul_add, hb1]
    have h1_yz : ∀ i (y z : L), B (b i) ⁅y, z⁆ = ⁅B (b i) y, z⁆ + ⁅y, B (b i) z⁆ := by
      intro i y z
      rw [← b.sum_repr y]
      simp only [map_sum, sum_lie, map_smul, smul_lie, ← Finset.sum_add_distrib, ← smul_add, h1_z]
    have h2_z : ∀ i j (z : L), B ⁅b i, b j⁆ z = ⁅B (b i) z, b j⁆ + ⁅b i, B (b j) z⁆ := by
      intro i j z
      rw [← b.sum_repr z]
      simp only [map_sum, sum_lie, lie_sum, map_smul, smul_lie, lie_smul, ← Finset.sum_add_distrib,
        ← smul_add, hb2]
    have h2_yz : ∀ i (y z : L), B ⁅b i, y⁆ z = ⁅B (b i) z, y⁆ + ⁅b i, B y z⁆ := by
      intro i y z
      rw [← b.sum_repr y]
      simp only [map_sum, LinearMap.sum_apply, lie_sum, map_smul, LinearMap.smul_apply, lie_smul,
        ← Finset.sum_add_distrib, ← smul_add, h2_z]
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · rw [← b.sum_repr x]
      simp only [map_sum, LinearMap.sum_apply, sum_lie, lie_sum, map_smul, LinearMap.smul_apply,
        smul_lie, lie_smul, ← Finset.sum_add_distrib, ← smul_add, h1_yz]
    · rw [← b.sum_repr x]
      simp only [map_sum, LinearMap.sum_apply, sum_lie, map_smul, LinearMap.smul_apply, smul_lie,
        ← Finset.sum_add_distrib, ← smul_add, h2_yz]

end StructureConstants

section RowColDerivations

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

/-- The matrix obtained by stacking the `i`-th rows of the coordinate matrices `B_1, ..., B_n`. -/
noncomputable def rowStackMatrix (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L)
    (i : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c ↦ bilinMatrix b B r i c

/-- Definitional unfolding of `rowStackMatrix`. -/
theorem rowStackMatrix_def (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L) (i : Fin n) :
    rowStackMatrix b B i = Matrix.of fun r c ↦ bilinMatrix b B r i c := (rfl)

/-- Entrywise formula for `rowStackMatrix`. -/
@[simp]
theorem rowStackMatrix_apply (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L)
    (i r c : Fin n) :
    rowStackMatrix b B i r c = bilinMatrix b B r i c := (rfl)

/-- The matrix obtained by placing the `i`-th columns of `B_1, ..., B_n` side by side. -/
noncomputable def colStackMatrix (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L)
    (i : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c ↦ bilinMatrix b B c r i

/-- Definitional unfolding of `colStackMatrix`. -/
theorem colStackMatrix_def (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L) (i : Fin n) :
    colStackMatrix b B i = Matrix.of fun r c ↦ bilinMatrix b B c r i := (rfl)

/-- Entrywise formula for `colStackMatrix`. -/
@[simp]
theorem colStackMatrix_apply (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L)
    (i r c : Fin n) :
    colStackMatrix b B i r c = bilinMatrix b B c r i := (rfl)

/-- The matrix of `B (b i)` in the basis `b` is `rowStackMatrix b B i`. -/
theorem toMatrix_bilin_left (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L) (i : Fin n) :
    LinearMap.toMatrix b b (B (b i)) = rowStackMatrix b B i := by
  ext r c
  simp [LinearMap.toMatrix_apply]

/-- The matrix of `B.flip (b i)` in the basis `b` is `(colStackMatrix b B i)ᵀ`. -/
theorem toMatrix_bilin_right (b : Module.Basis (Fin n) R L) (B : L →ₗ[R] L →ₗ[R] L) (i : Fin n) :
    LinearMap.toMatrix b b (B.flip (b i)) = (colStackMatrix b B i)ᵀ := by
  ext r c
  simp [LinearMap.toMatrix_apply]

/-- A bilinear map `B` is a Lie biderivation if and only if for every basis index `i`, the
row-stack matrix and the transpose of the column-stack matrix represent Lie derivations of `L`. -/
theorem isBiderivation_iff_row_col_derivations (b : Module.Basis (Fin n) R L)
    (B : L →ₗ[R] L →ₗ[R] L) :
    LieAlgebra.IsBiderivation B ↔
      ∀ i : Fin n,
        (∃ D₁ : LieDerivation R L L,
            LinearMap.toMatrix b b (D₁ : L →ₗ[R] L) = rowStackMatrix b B i) ∧
          (∃ D₂ : LieDerivation R L L,
            LinearMap.toMatrix b b (D₂ : L →ₗ[R] L) = (colStackMatrix b B i)ᵀ) := by
  constructor
  · intro hB i
    refine ⟨⟨hB.toLieDerivationLeft (b i), ?_⟩, ⟨toLieDerivationRight hB (b i), ?_⟩⟩
    · exact toMatrix_bilin_left b B i
    · rw [toLieDerivationRight_def]
      exact toMatrix_bilin_right b B i
  · intro h
    rw [LieAlgebra.isBiderivation_iff]
    have hL : ∀ i y z, B (b i) ⁅y, z⁆ = ⁅B (b i) y, z⁆ + ⁅y, B (b i) z⁆ := by
      intro i y z
      rcases (h i).1 with ⟨D₁, hD₁⟩
      have hEq : (D₁ : L →ₗ[R] L) = B (b i) := by
        apply (LinearMap.toMatrix b b).injective
        rw [hD₁, toMatrix_bilin_left]
      have hval : ∀ w, B (b i) w = D₁ w := fun w ↦ (LinearMap.congr_fun hEq w).symm
      rw [hval ⁅y, z⁆, hval y, hval z]
      have hleib := D₁.leibniz' y z
      change D₁ ⁅y, z⁆ = ⁅y, D₁ z⁆ - ⁅z, D₁ y⁆ at hleib
      rw [hleib, sub_eq_add_neg, lie_skew, add_comm]
    have hR : ∀ i x y, B ⁅x, y⁆ (b i) = ⁅B x (b i), y⁆ + ⁅x, B y (b i)⁆ := by
      intro i x y
      rcases (h i).2 with ⟨D₂, hD₂⟩
      have hEq : (D₂ : L →ₗ[R] L) = B.flip (b i) := by
        apply (LinearMap.toMatrix b b).injective
        rw [hD₂, toMatrix_bilin_right]
      have hval : ∀ w, B w (b i) = D₂ w := fun w ↦ (LinearMap.congr_fun hEq w).symm
      rw [hval ⁅x, y⁆, hval x, hval y]
      have hleib := D₂.leibniz' x y
      change D₂ ⁅x, y⁆ = ⁅x, D₂ y⁆ - ⁅y, D₂ x⁆ at hleib
      rw [hleib, sub_eq_add_neg, lie_skew, add_comm]
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · conv_lhs => rw [← b.sum_repr x]
      conv_rhs => rw [← b.sum_repr x]
      simp only [map_sum, LinearMap.sum_apply, sum_lie, lie_sum, map_smul, LinearMap.smul_apply,
        smul_lie, lie_smul, ← Finset.sum_add_distrib, ← smul_add, hL]
    · conv_lhs => rw [← b.sum_repr z]
      conv_rhs => rw [← b.sum_repr z]
      simp only [map_sum, sum_lie, lie_sum, map_smul, smul_lie, lie_smul,
        ← Finset.sum_add_distrib, ← smul_add, hR]

end RowColDerivations

section ExampleL22

/-- The two-dimensional non-abelian Lie algebra `L_{2,2}` over `F` with bracket `[e₁, e₂] = e₁`. -/
@[ext]
structure L22 (F : Type*) where
  /-- First coordinate along `e₁`. -/
  x₁ : F
  /-- Second coordinate along `e₂`. -/
  x₂ : F

instance instZeroL22 {F : Type*} [Zero F] : Zero (L22 F) where
  zero := ⟨0, 0⟩

instance instAddL22 {F : Type*} [Add F] : Add (L22 F) where
  add a b := ⟨a.x₁ + b.x₁, a.x₂ + b.x₂⟩

instance instNegL22 {F : Type*} [Neg F] : Neg (L22 F) where
  neg a := ⟨-a.x₁, -a.x₂⟩

instance instSubL22 {F : Type*} [Sub F] : Sub (L22 F) where
  sub a b := ⟨a.x₁ - b.x₁, a.x₂ - b.x₂⟩

instance instSMulL22 {R F : Type*} [SMul R F] : SMul R (L22 F) where
  smul c a := ⟨c • a.x₁, c • a.x₂⟩

@[simp] theorem L22.zero_x₁ {F : Type*} [Zero F] : (0 : L22 F).x₁ = 0 := rfl
@[simp] theorem L22.zero_x₂ {F : Type*} [Zero F] : (0 : L22 F).x₂ = 0 := rfl
@[simp] theorem L22.add_x₁ {F : Type*} [Add F] (a b : L22 F) : (a + b).x₁ = a.x₁ + b.x₁ := rfl
@[simp] theorem L22.add_x₂ {F : Type*} [Add F] (a b : L22 F) : (a + b).x₂ = a.x₂ + b.x₂ := rfl
@[simp] theorem L22.neg_x₁ {F : Type*} [Neg F] (a : L22 F) : (-a).x₁ = -a.x₁ := rfl
@[simp] theorem L22.neg_x₂ {F : Type*} [Neg F] (a : L22 F) : (-a).x₂ = -a.x₂ := rfl
@[simp] theorem L22.sub_x₁ {F : Type*} [Sub F] (a b : L22 F) : (a - b).x₁ = a.x₁ - b.x₁ := rfl
@[simp] theorem L22.sub_x₂ {F : Type*} [Sub F] (a b : L22 F) : (a - b).x₂ = a.x₂ - b.x₂ := rfl
@[simp] theorem L22.smul_x₁ {R F : Type*} [SMul R F] (c : R) (a : L22 F) :
    (c • a).x₁ = c • a.x₁ := rfl
@[simp] theorem L22.smul_x₂ {R F : Type*} [SMul R F] (c : R) (a : L22 F) :
    (c • a).x₂ = c • a.x₂ := rfl

instance instAddCommGroupL22 {F : Type*} [AddCommGroup F] : AddCommGroup (L22 F) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance instModuleL22 {F : Type*} [CommRing F] : Module F (L22 F) where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [smul_eq_mul, mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [smul_eq_mul, mul_add]
  add_smul c d a := by ext <;> simp [smul_eq_mul, add_mul]
  zero_smul a := by ext <;> simp

instance instBracketL22 {F : Type*} [CommRing F] : Bracket (L22 F) (L22 F) where
  bracket a b := ⟨a.x₁ * b.x₂ - a.x₂ * b.x₁, 0⟩

@[simp] theorem L22.bracket_x₁ {F : Type*} [CommRing F] (a b : L22 F) :
    ⁅a, b⁆.x₁ = a.x₁ * b.x₂ - a.x₂ * b.x₁ := rfl

@[simp] theorem L22.bracket_x₂ {F : Type*} [CommRing F] (a b : L22 F) :
    ⁅a, b⁆.x₂ = 0 := rfl

instance instLieRingL22 {F : Type*} [CommRing F] : LieRing (L22 F) where
  add_lie a b c := by ext <;> simp; ring
  lie_add a b c := by ext <;> simp; ring
  lie_self a := by ext <;> simp; ring
  leibniz_lie a b c := by ext <;> simp; ring

instance instLieAlgebraL22 {F : Type*} [CommRing F] : LieAlgebra F (L22 F) where
  lie_smul c a b := by ext <;> simp; ring

/-- Coordinate linear equivalence `L22 F ≃ₗ[F] (Fin 2 → F)`. -/
def l22EquivFun (F : Type*) [Field F] : L22 F ≃ₗ[F] (Fin 2 → F) where
  toFun a := ![a.x₁, a.x₂]
  invFun f := ⟨f 0, f 1⟩
  left_inv a := by ext <;> rfl
  right_inv f := by
    ext i
    fin_cases i <;> rfl
  map_add' a b := by
    ext i
    fin_cases i <;> rfl
  map_smul' c a := by
    ext i
    fin_cases i <;> rfl

/-- Standard basis `{e₁, e₂}` of `L22 F`. -/
noncomputable def l22Basis (F : Type*) [Field F] : Module.Basis (Fin 2) F (L22 F) :=
  Module.Basis.ofEquivFun (l22EquivFun F)

/-- Definitional unfolding of `l22Basis`. -/
theorem l22Basis_def (F : Type*) [Field F] :
    l22Basis F = Module.Basis.ofEquivFun (l22EquivFun F) := (rfl)

/-- First basis vector `e₁ = ⟨1, 0⟩` of `L22 F`. -/
@[simp]
theorem l22Basis_zero (F : Type*) [Field F] : l22Basis F 0 = ⟨1, 0⟩ := by
  apply (l22EquivFun F).injective
  ext i
  rw [l22Basis_def, Module.Basis.coe_ofEquivFun]
  change (l22EquivFun F) ((l22EquivFun F).symm (Pi.single 0 1)) i = _
  rw [LinearEquiv.apply_symm_apply]
  fin_cases i <;> simp [l22EquivFun]

/-- Second basis vector `e₂ = ⟨0, 1⟩` of `L22 F`. -/
@[simp]
theorem l22Basis_one (F : Type*) [Field F] : l22Basis F 1 = ⟨0, 1⟩ := by
  apply (l22EquivFun F).injective
  ext i
  rw [l22Basis_def, Module.Basis.coe_ofEquivFun]
  change (l22EquivFun F) ((l22EquivFun F).symm (Pi.single 1 1)) i = _
  rw [LinearEquiv.apply_symm_apply]
  fin_cases i <;> simp [l22EquivFun]

/-- First coordinate of an element of `L22 F` in `l22Basis F`. -/
@[simp]
theorem l22Basis_repr_zero (F : Type*) [Field F] (a : L22 F) :
    (l22Basis F).repr a 0 = a.x₁ := by
  rw [l22Basis_def]
  simp [l22EquivFun]

/-- Second coordinate of an element of `L22 F` in `l22Basis F`. -/
@[simp]
theorem l22Basis_repr_one (F : Type*) [Field F] (a : L22 F) :
    (l22Basis F).repr a 1 = a.x₂ := by
  rw [l22Basis_def]
  simp [l22EquivFun]

/-- The defining bracket relation `[e₁, e₂] = e₁` of `L22 F`. -/
theorem l22Basis_bracket_zero_one (F : Type*) [Field F] :
    ⁅l22Basis F 0, l22Basis F 1⁆ = l22Basis F 0 := by
  ext <;> simp

/-- The pair of matrices `(!![0, 0; 0, 1], !![1, 0; 0, 0])` does not lie in the image of
`biderMatrixMap (l22Basis F)` for `L22 F`. -/
theorem example_2_4_1_not_mem_range (F : Type*) [Field F] :
    (fun k : Fin 2 ↦ if k = 0 then !![(0 : F), 0; 0, 1] else !![1, 0; 0, 0]) ∉
      Set.range (biderMatrixMap (l22Basis F)) := by
  rintro ⟨⟨B, hB⟩, h⟩
  have hB' : LieAlgebra.IsBiderivation B := mem_biderivationSubmodule_iff.mp hB
  have h00_0 : (l22Basis F).repr (B (l22Basis F 0) (l22Basis F 0)) 0 = 0 := by
    have hk := congr_arg (fun f ↦ f 0 0 0) h
    simpa [biderMatrixMap_apply, bilinMatrix_apply] using hk
  have h00_1 : (l22Basis F).repr (B (l22Basis F 0) (l22Basis F 0)) 1 = 1 := by
    have hk := congr_arg (fun f ↦ f 1 0 0) h
    simpa [biderMatrixMap_apply, bilinMatrix_apply] using hk
  have h10_0 : (l22Basis F).repr (B (l22Basis F 1) (l22Basis F 0)) 0 = 0 := by
    have hk := congr_arg (fun f ↦ f 0 1 0) h
    simpa [biderMatrixMap_apply, bilinMatrix_apply] using hk
  have h10_1 : (l22Basis F).repr (B (l22Basis F 1) (l22Basis F 0)) 1 = 0 := by
    have hk := congr_arg (fun f ↦ f 1 1 0) h
    simpa [biderMatrixMap_apply, bilinMatrix_apply] using hk
  have hB00 : B (l22Basis F 0) (l22Basis F 0) = l22Basis F 1 := by
    ext
    · simpa [l22Basis_repr_zero] using h00_0
    · simpa [l22Basis_repr_one] using h00_1
  have hB10 : B (l22Basis F 1) (l22Basis F 0) = 0 := by
    ext
    · simpa [l22Basis_repr_zero] using h10_0
    · simpa [l22Basis_repr_one] using h10_1
  have hleib := (LieAlgebra.isBiderivation_iff.mp hB').2
    (l22Basis F 0) (l22Basis F 1) (l22Basis F 0)
  rw [l22Basis_bracket_zero_one, hB00, hB10, lie_self, lie_zero, add_zero] at hleib
  have hcontra : (1 : F) = 0 := by
    have hx := congr_arg L22.x₂ hleib
    simp at hx
  exact one_ne_zero hcontra

/-- Counterexample showing that the literal second identity of Proposition 2.3 in the source paper
(with `c_{jt}^r b_{jk}^t` instead of `c_{it}^r b_{jk}^t`) fails for the inner biderivation on
`L22 F`. -/
theorem prop_2_3_literal_counterexample (F : Type*) [Field F] :
    let b := l22Basis F
    let B := LieAlgebra.innerBiderivation F (L22 F) 1
    LieAlgebra.IsBiderivation B ∧
      ¬ (∀ i j k r : Fin 2,
          ∑ t : Fin 2, structureConst b i j t * bilinMatrix b B r t k =
            ∑ t : Fin 2, (structureConst b t j r * bilinMatrix b B t i k +
              structureConst b j t r * bilinMatrix b B t j k)) := by
  dsimp only
  refine ⟨(LieAlgebra.isSkewSymmetricBiderivation_innerBiderivation (R := F) (G := L22 F) 1).1, ?_⟩
  intro h
  have hspec := h 1 0 1 0
  simp only [Fin.sum_univ_two, structureConst_def, bilinMatrix_apply,
    LieAlgebra.innerBiderivation_apply, one_smul, l22Basis_zero, l22Basis_one,
    l22Basis_repr_zero, l22Basis_repr_one, L22.bracket_x₁, L22.bracket_x₂] at hspec
  norm_num at hspec

/-- Counterexample showing that the literal untransposed column-stack matrix in Proposition 2.4 of
the source paper fails to represent a Lie derivation for the inner biderivation on `L22 F`. -/
theorem prop_2_4_literal_counterexample (F : Type*) [Field F] :
    let b := l22Basis F
    let B := LieAlgebra.innerBiderivation F (L22 F) 1
    LieAlgebra.IsBiderivation B ∧
      ¬ ∃ D : LieDerivation F (L22 F) (L22 F),
        LinearMap.toMatrix b b (D : L22 F →ₗ[F] L22 F) = colStackMatrix b B 0 := by
  dsimp only
  refine ⟨(LieAlgebra.isSkewSymmetricBiderivation_innerBiderivation (R := F) (G := L22 F) 1).1, ?_⟩
  rintro ⟨D, hD⟩
  have hD0_0 : (D (l22Basis F 0)).x₁ = 0 := by
    have h := congr_arg (fun M ↦ M 0 0) hD
    simpa [LinearMap.toMatrix_apply, colStackMatrix_apply, bilinMatrix_apply,
      LieAlgebra.innerBiderivation_apply] using h
  have hD0_1 : (D (l22Basis F 0)).x₂ = -1 := by
    have h := congr_arg (fun M ↦ M 1 0) hD
    simpa [LinearMap.toMatrix_apply, colStackMatrix_apply, bilinMatrix_apply,
      LieAlgebra.innerBiderivation_apply] using h
  have hD1_0 : (D (l22Basis F 1)).x₁ = 0 := by
    have h := congr_arg (fun M ↦ M 0 1) hD
    simpa [LinearMap.toMatrix_apply, colStackMatrix_apply, bilinMatrix_apply,
      LieAlgebra.innerBiderivation_apply] using h
  have hD1_1 : (D (l22Basis F 1)).x₂ = 0 := by
    have h := congr_arg (fun M ↦ M 1 1) hD
    simpa [LinearMap.toMatrix_apply, colStackMatrix_apply, bilinMatrix_apply,
      LieAlgebra.innerBiderivation_apply] using h
  have hleib := D.leibniz' (l22Basis F 0) (l22Basis F 1)
  change D ⁅l22Basis F 0, l22Basis F 1⁆ =
    ⁅l22Basis F 0, D (l22Basis F 1)⁆ - ⁅l22Basis F 1, D (l22Basis F 0)⁆ at hleib
  rw [l22Basis_bracket_zero_one] at hleib
  have hx₂ := congr_arg L22.x₂ hleib
  simp only [hD0_1, L22.sub_x₂, L22.bracket_x₂, sub_self] at hx₂
  exact neg_ne_zero.mpr one_ne_zero hx₂

end ExampleL22

section BiderivationLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

/-- Linear isomorphism between `biderivationSubmodule R L` and a Lie subalgebra `J` of matrix
tuples whose underlying submodule equals `LinearMap.range (biderMatrixMap b)`. -/
noncomputable def biderEquivLieSubalgebra (b : Module.Basis (Fin n) R L)
    (J : LieSubalgebra R (Fin n → Matrix (Fin n) (Fin n) R))
    (hJ : (J : Submodule R _) = LinearMap.range (biderMatrixMap b)) :
    biderivationSubmodule R L ≃ₗ[R] J :=
  LinearEquiv.ofBijective
    ({ toFun := fun B ↦ ⟨biderMatrixMap b B, by
        change biderMatrixMap b B ∈ (J : Submodule R _)
        rw [hJ]
        exact LinearMap.mem_range_self _ B⟩
       map_add' := fun A B ↦ Subtype.ext (map_add (biderMatrixMap b) A B)
       map_smul' := fun c A ↦ Subtype.ext (map_smul (biderMatrixMap b) c A) } :
      biderivationSubmodule R L →ₗ[R] J)
    ⟨fun A B h ↦ biderMatrixMap_injective b (congr_arg Subtype.val h),
     fun ⟨y, hy⟩ ↦ by
       have hy' : y ∈ LinearMap.range (biderMatrixMap b) := by
         rw [← hJ]
         exact hy
       rcases hy' with ⟨B, hB⟩
       exact ⟨B, Subtype.ext hB⟩⟩

/-- Underlying matrix tuple of `biderEquivLieSubalgebra b J hJ B`. -/
@[simp]
theorem coe_biderEquivLieSubalgebra_apply (b : Module.Basis (Fin n) R L)
    (J : LieSubalgebra R (Fin n → Matrix (Fin n) (Fin n) R))
    (hJ : (J : Submodule R _) = LinearMap.range (biderMatrixMap b))
    (B : biderivationSubmodule R L) :
    (biderEquivLieSubalgebra b J hJ B : Fin n → Matrix (Fin n) (Fin n) R) =
      biderMatrixMap b B := by
  rfl

/-- The transferred `LieRing` structure on `biderivationSubmodule R L` induced by `biderMatrixMap b`
when its range forms a Lie subalgebra `J` of `Fin n → Matrix (Fin n) (Fin n) R`. -/
@[instance_reducible]
noncomputable def biderLieRing (b : Module.Basis (Fin n) R L)
    (J : LieSubalgebra R (Fin n → Matrix (Fin n) (Fin n) R))
    (hJ : (J : Submodule R _) = LinearMap.range (biderMatrixMap b)) :
    LieRing (biderivationSubmodule R L) :=
  (biderEquivLieSubalgebra b J hJ).toAddEquiv.lieRing

/-- The transferred `LieAlgebra R` structure on `biderivationSubmodule R L` induced by
`biderMatrixMap b` when its range forms a Lie subalgebra `J`. -/
@[instance_reducible]
noncomputable def biderLieAlgebra (b : Module.Basis (Fin n) R L)
    (J : LieSubalgebra R (Fin n → Matrix (Fin n) (Fin n) R))
    (hJ : (J : Submodule R _) = LinearMap.range (biderMatrixMap b)) :
    let _ := biderLieRing b J hJ
    LieAlgebra R (biderivationSubmodule R L) :=
  (biderEquivLieSubalgebra b J hJ).lieAlgebra

/-- The Lie bracket `{A, B} = F⁻¹([F(A), F(B)])` on `biderivationSubmodule R L`. -/
noncomputable def biderBracket (b : Module.Basis (Fin n) R L)
    (J : LieSubalgebra R (Fin n → Matrix (Fin n) (Fin n) R))
    (hJ : (J : Submodule R _) = LinearMap.range (biderMatrixMap b))
    (A B : biderivationSubmodule R L) : biderivationSubmodule R L :=
  (biderEquivLieSubalgebra b J hJ).symm
    ⁅biderEquivLieSubalgebra b J hJ A, biderEquivLieSubalgebra b J hJ B⁆

/-- Definitional unfolding of `biderBracket`. -/
theorem biderBracket_def (b : Module.Basis (Fin n) R L)
    (J : LieSubalgebra R (Fin n → Matrix (Fin n) (Fin n) R))
    (hJ : (J : Submodule R _) = LinearMap.range (biderMatrixMap b))
    (A B : biderivationSubmodule R L) :
    biderBracket b J hJ A B =
      (biderEquivLieSubalgebra b J hJ).symm
        ⁅biderEquivLieSubalgebra b J hJ A, biderEquivLieSubalgebra b J hJ B⁆ := (rfl)

/-- The bracket of `biderLieRing b J hJ` agrees with `biderBracket b J hJ`. -/
theorem biderLieRing_bracket (b : Module.Basis (Fin n) R L)
    (J : LieSubalgebra R (Fin n → Matrix (Fin n) (Fin n) R))
    (hJ : (J : Submodule R _) = LinearMap.range (biderMatrixMap b))
    (A B : biderivationSubmodule R L) :
    let _ := biderLieRing b J hJ
    ⁅A, B⁆ = biderBracket b J hJ A B := (rfl)

/-- The matrix representation map intertwines `biderBracket` with the commutator bracket on
`Fin n → Matrix (Fin n) (Fin n) R`. -/
theorem biderMatrixMap_biderBracket (b : Module.Basis (Fin n) R L)
    (J : LieSubalgebra R (Fin n → Matrix (Fin n) (Fin n) R))
    (hJ : (J : Submodule R _) = LinearMap.range (biderMatrixMap b))
    (A B : biderivationSubmodule R L) :
    biderMatrixMap b (biderBracket b J hJ A B) = ⁅biderMatrixMap b A, biderMatrixMap b B⁆ := by
  rw [← coe_biderEquivLieSubalgebra_apply b J hJ, biderBracket_def, LinearEquiv.apply_symm_apply]
  rfl

/-- Componentwise commutator formula for `biderMatrixMap b (biderBracket b J hJ A B)`. -/
theorem biderMatrixMap_biderBracket_apply (b : Module.Basis (Fin n) R L)
    (J : LieSubalgebra R (Fin n → Matrix (Fin n) (Fin n) R))
    (hJ : (J : Submodule R _) = LinearMap.range (biderMatrixMap b))
    (A B : biderivationSubmodule R L) (k : Fin n) :
    biderMatrixMap b (biderBracket b J hJ A B) k =
      ⁅biderMatrixMap b A k, biderMatrixMap b B k⁆ := by
  rw [biderMatrixMap_biderBracket]
  rfl

end BiderivationLieAlgebra

section TwoStepNilpotent

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Every Lie biderivation maps `L × L'` into the derived ideal `L'`. -/
theorem biderivation_mem_derivedSeries_left {B : L →ₗ[R] L →ₗ[R] L}
    (hB : LieAlgebra.IsBiderivation B) (x : L) {z : L}
    (hz : z ∈ LieAlgebra.derivedSeries R L 1) :
    B x z ∈ LieAlgebra.derivedSeries R L 1 := by
  have hmem : ∀ a b : L, ⁅a, b⁆ ∈ LieAlgebra.derivedSeries R L 1 := by
    intro a b
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (by trivial) (by trivial)
  let K : LieIdeal R L :=
    { carrier := {u | B x u ∈ LieAlgebra.derivedSeries R L 1}
      add_mem' := fun {u v} hu hv ↦ by
        change B x (u + v) ∈ LieAlgebra.derivedSeries R L 1
        rw [map_add]
        exact (LieAlgebra.derivedSeries R L 1).add_mem hu hv
      zero_mem' := by
        change B x 0 ∈ LieAlgebra.derivedSeries R L 1
        rw [map_zero]
        exact (LieAlgebra.derivedSeries R L 1).zero_mem
      smul_mem' := fun c {u} hu ↦ by
        change B x (c • u) ∈ LieAlgebra.derivedSeries R L 1
        rw [map_smul]
        exact (LieAlgebra.derivedSeries R L 1).smul_mem c hu
      lie_mem := fun {y u} _ ↦ by
        change B x ⁅y, u⁆ ∈ LieAlgebra.derivedSeries R L 1
        rw [(LieAlgebra.isBiderivation_iff.mp hB).1 x y u]
        exact (LieAlgebra.derivedSeries R L 1).add_mem (hmem (B x y) u) (hmem y (B x u)) }
  have hle : LieAlgebra.derivedSeries R L 1 ≤ K := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    intro a _ b _
    change B x ⁅a, b⁆ ∈ LieAlgebra.derivedSeries R L 1
    rw [(LieAlgebra.isBiderivation_iff.mp hB).1 x a b]
    exact (LieAlgebra.derivedSeries R L 1).add_mem (hmem (B x a) b) (hmem a (B x b))
  exact hle hz

/-- Every Lie biderivation maps `L' × L` into the derived ideal `L'`. -/
theorem biderivation_mem_derivedSeries_right {B : L →ₗ[R] L →ₗ[R] L}
    (hB : LieAlgebra.IsBiderivation B) (x : L) {z : L}
    (hz : z ∈ LieAlgebra.derivedSeries R L 1) :
    B z x ∈ LieAlgebra.derivedSeries R L 1 :=
  biderivation_mem_derivedSeries_left (isBiderivation_flip hB) x hz

/-- In a two-step nilpotent Lie algebra, every Lie biderivation sends `L × L'` and `L' × L` into
the derived ideal `L'` and hence into the center `Z(L)`. -/
theorem prop_2_6_two_step_nilpotent
    (h2 : LieModule.lowerCentralSeries R L L 2 = ⊥)
    {B : L →ₗ[R] L →ₗ[R] L} (hB : LieAlgebra.IsBiderivation B)
    (x : L) {z : L} (hz : z ∈ LieAlgebra.derivedSeries R L 1) :
    B x z ∈ LieAlgebra.derivedSeries R L 1 ∧
      B z x ∈ LieAlgebra.derivedSeries R L 1 ∧
      B x z ∈ LieAlgebra.center R L ∧
      B z x ∈ LieAlgebra.center R L := by
  have hle : LieAlgebra.derivedSeries R L 1 ≤ LieAlgebra.center R L :=
    (lowerCentralSeries_two_eq_bot_iff_derived_le_center (R := R) (L := L)).mp h2
  have hL : B x z ∈ LieAlgebra.derivedSeries R L 1 := biderivation_mem_derivedSeries_left hB x hz
  have hR : B z x ∈ LieAlgebra.derivedSeries R L 1 := biderivation_mem_derivedSeries_right hB x hz
  exact ⟨hL, hR, hle hL, hle hR⟩

/-- In a two-step nilpotent Lie algebra, every Lie biderivation vanishes on `L' × L'`. -/
theorem cor_2_7_two_step_nilpotent_zero
    (h2 : LieModule.lowerCentralSeries R L L 2 = ⊥)
    {B : L →ₗ[R] L →ₗ[R] L} (hB : LieAlgebra.IsBiderivation B)
    {z z' : L} (hz : z ∈ LieAlgebra.derivedSeries R L 1)
    (hz' : z' ∈ LieAlgebra.derivedSeries R L 1) :
    B z z' = 0 := by
  have hcenter : ∀ w : L, B z w ∈ LieAlgebra.center R L := fun w ↦
    (prop_2_6_two_step_nilpotent h2 hB w hz).2.2.2
  have hbr : ∀ a b : L, B z ⁅a, b⁆ = 0 := by
    intro a b
    rw [(LieAlgebra.isBiderivation_iff.mp hB).1 z a b]
    have ha : ⁅B z a, b⁆ = 0 := by
      have hba : ⁅b, B z a⁆ = 0 :=
        (LieModule.mem_maxTrivSubmodule R L L (B z a)).mp (hcenter a) b
      rw [← lie_skew, hba, neg_zero]
    have hb : ⁅a, B z b⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule R L L (B z b)).mp (hcenter b) a
    rw [ha, hb, add_zero]
  let K : LieIdeal R L :=
    { carrier := {u | B z u = 0}
      add_mem' := fun {u v} hu hv ↦ by
        change B z (u + v) = 0
        rw [map_add, hu, hv, add_zero]
      zero_mem' := by
        change B z 0 = 0
        exact map_zero _
      smul_mem' := fun c {u} hu ↦ by
        change B z (c • u) = 0
        rw [map_smul, hu, smul_zero]
      lie_mem := fun {y u} _ ↦ hbr y u }
  have hle : LieAlgebra.derivedSeries R L 1 ≤ K := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    intro a _ b _
    exact hbr a b
  exact hle hz'

end TwoStepNilpotent

end Papers.arxiv_2307_15750
