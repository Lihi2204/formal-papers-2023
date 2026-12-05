module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Asrorov, U. Bekbaev, I. Rakhimov,
   "Classification of Frobenius algebra structures on two-dimensional vector space over any base
   field", arXiv:2308.05246, https://arxiv.org/abs/2308.05246. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Two-Dimensional Frobenius Algebras

Foundational definitions and API lemmas for Frobenius pairs and their isomorphisms, `2 × 2`
bilinear-form matrices, `GL (Fin 2) F` congruence, associative structure-constants matrices,
unitality predicates, and automorphism subgroups for `arXiv:2308.05246`.

## Main declarations

- Frobenius pairs: `IsFrobeniusPair`, `FrobeniusPairEquiv` (`σ ≃ₚ[F] τ`).
- Matrix bilinear forms and congruence: `mat2`, `bilinOfMatrix`, `form2Cond`, `congMat`,
  `BilinOrbitEquiv`, `gl2Neg`, `gl2_eq_mk_entries`, `AlgPairCong`, `AlgPairOrbit`.
- Associativity, unitality, and stabilizers: `IsAssocStruct`, `nonUnitalRingOfIsAssocStruct`,
  `IsTwoSidedUnit`, `IsUnitalAlg`, `HasLeftUnit`, `autSubgroup`, `AlgAut`.

## Source correspondence

- `main.tex` Sections 2–3: definitions of Frobenius pairs and pair
  isomorphisms (`de`), structure-constant equations (`Form2`), `gᵀ S g` congruence, and
  automorphism subgroups.
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2308_05246

open scoped Matrix
open TwoDimAlgebra TwoDimAlgebra.StructMatrix

/-! ### Frobenius pairs -/

section FrobeniusPair

/-- An associative (possibly non-unital) Frobenius pair `(A, σ)` over `F`: multiplication on `A` is
associative, and `σ : LinearMap.BilinForm F A` is nondegenerate and satisfies
`σ (x * y) z = σ x (y * z)` for all `x, y, z : A`. -/
structure IsFrobeniusPair {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A] [Module F A]
    (σ : LinearMap.BilinForm F A) : Prop where
  /-- Multiplication on `A` is associative. -/
  mul_assoc : ∀ x y z : A, (x * y) * z = x * (y * z)
  /-- The bilinear form `σ` is nondegenerate. -/
  nondegenerate : σ.Nondegenerate
  /-- The Frobenius associativity identity `σ (x * y) z = σ x (y * z)`. -/
  frobenius_mul : ∀ x y z : A, σ (x * y) z = σ x (y * z)

theorem isFrobeniusPair_def {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A] [Module F A]
    (σ : LinearMap.BilinForm F A) : IsFrobeniusPair σ =
      ((∀ x y z : A, (x * y) * z = x * (y * z)) ∧
        σ.Nondegenerate ∧ ∀ x y z : A, σ (x * y) z = σ x (y * z)) :=
  propext ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

@[simp, grind =]
theorem isFrobeniusPair_iff {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A] [Module F A]
    (σ : LinearMap.BilinForm F A) : IsFrobeniusPair σ ↔
      (∀ x y z : A, (x * y) * z = x * (y * z)) ∧
        σ.Nondegenerate ∧ ∀ x y z : A, σ (x * y) z = σ x (y * z) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

theorem isFrobeniusPair_iff_of_nonUnitalRing {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] (σ : LinearMap.BilinForm F A) :
    IsFrobeniusPair σ ↔ σ.Nondegenerate ∧ ∀ x y z : A, σ (x * y) z = σ x (y * z) :=
  ⟨fun h ↦ ⟨h.2, h.3⟩, fun ⟨h2, h3⟩ ↦ ⟨mul_assoc, h2, h3⟩⟩

theorem isFrobeniusPair_iff_of_assoc {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A]
    [Module F A] (hass : ∀ x y z : A, (x * y) * z = x * (y * z)) (σ : LinearMap.BilinForm F A) :
    IsFrobeniusPair σ ↔ σ.Nondegenerate ∧ ∀ x y z : A, σ (x * y) z = σ x (y * z) :=
  ⟨fun h ↦ ⟨h.2, h.3⟩, fun ⟨h2, h3⟩ ↦ ⟨hass, h2, h3⟩⟩

/-- An isomorphism of Frobenius pairs `(A, σ)` and `(B, τ)` over `F`: a non-unital `F`-algebra
equivalence `e : A ≃ₙₐ[F] B` preserving the bilinear form (`σ x y = τ (e x) (e y)`). -/
structure FrobeniusPairEquiv (F : Type*) {A B : Type*} [CommRing F] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module F A] [Module F B]
    (σ : LinearMap.BilinForm F A) (τ : LinearMap.BilinForm F B) where
  /-- Underlying non-unital `F`-algebra isomorphism `A ≃ₙₐ[F] B`. -/
  toNonUnitalAlgEquiv : A ≃ₙₐ[F] B
  /-- Preservation of the bilinear forms: `σ x y = τ (e x) (e y)`. -/
  map_form' : ∀ x y : A, σ x y = τ (toNonUnitalAlgEquiv x) (toNonUnitalAlgEquiv y)

/-- Notation `σ ≃ₚ[F] τ` for Frobenius pair isomorphisms over `F`. -/
scoped notation:25 σ " ≃ₚ[" F "] " τ => FrobeniusPairEquiv F σ τ

namespace FrobeniusPairEquiv

section API

variable {F A B C : Type*} [CommRing F] [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
  [NonUnitalNonAssocRing C] [Module F A] [Module F B] [Module F C]
  {σ : LinearMap.BilinForm F A} {τ : LinearMap.BilinForm F B} {υ : LinearMap.BilinForm F C}

instance : EquivLike (σ ≃ₚ[F] τ) A B where
  coe e := e.toNonUnitalAlgEquiv
  inv e := e.toNonUnitalAlgEquiv.symm
  left_inv e := e.toNonUnitalAlgEquiv.left_inv
  right_inv e := e.toNonUnitalAlgEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr 1; exact DFunLike.coe_injective h

@[ext] theorem ext {e₁ e₂ : σ ≃ₚ[F] τ} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
@[simp, grind =] theorem toNonUnitalAlgEquiv_apply (e : σ ≃ₚ[F] τ) (x : A) :
    e.toNonUnitalAlgEquiv x = e x := rfl
theorem map_form (e : σ ≃ₚ[F] τ) (x y : A) : σ x y = τ (e x) (e y) := e.map_form' x y
@[simp, grind =] theorem map_form_apply (e : σ ≃ₚ[F] τ) (x y : A) :
    τ (e x) (e y) = σ x y := (e.map_form' x y).symm

/-- The identity isomorphism of a Frobenius pair `(A, σ)`. -/
def refl (σ : LinearMap.BilinForm F A) : σ ≃ₚ[F] σ where
  toNonUnitalAlgEquiv := NonUnitalAlgEquiv.refl F A
  map_form' _ _ := rfl

/-- The inverse of a Frobenius pair isomorphism `e : σ ≃ₚ[F] τ`. -/
def symm (e : σ ≃ₚ[F] τ) : τ ≃ₚ[F] σ where
  toNonUnitalAlgEquiv := e.toNonUnitalAlgEquiv.symm
  map_form' x y := by
    conv_lhs => rw [← e.toNonUnitalAlgEquiv.apply_symm_apply x,
      ← e.toNonUnitalAlgEquiv.apply_symm_apply y]
    exact (e.map_form' _ _).symm

/-- Composition of Frobenius pair isomorphisms. -/
def trans (e₁ : σ ≃ₚ[F] τ) (e₂ : τ ≃ₚ[F] υ) : σ ≃ₚ[F] υ where
  toNonUnitalAlgEquiv := e₁.toNonUnitalAlgEquiv.trans e₂.toNonUnitalAlgEquiv
  map_form' x y := (e₁.map_form x y).trans (e₂.map_form (e₁ x) (e₁ y))

@[simp, grind =] theorem refl_apply (x : A) : refl σ x = x := by rfl
theorem symm_apply (e : σ ≃ₚ[F] τ) (y : B) :
    e.symm y = e.toNonUnitalAlgEquiv.symm y := by rfl
@[simp, grind =] theorem trans_apply (e₁ : σ ≃ₚ[F] τ) (e₂ : τ ≃ₚ[F] υ) (x : A) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl
@[simp] theorem symm_symm (e : σ ≃ₚ[F] τ) : e.symm.symm = e := by ext x; rfl
@[simp] theorem apply_symm_apply (e : σ ≃ₚ[F] τ) (y : B) : e (e.symm y) = y :=
  e.toNonUnitalAlgEquiv.apply_symm_apply y
@[simp] theorem symm_apply_apply (e : σ ≃ₚ[F] τ) (x : A) : e.symm (e x) = x :=
  e.toNonUnitalAlgEquiv.symm_apply_apply x
@[simp] theorem map_zero (e : σ ≃ₚ[F] τ) : e 0 = 0 := _root_.map_zero e.toNonUnitalAlgEquiv
theorem map_mul (e : σ ≃ₚ[F] τ) (x y : A) : e (x * y) = e x * e y :=
  _root_.map_mul e.toNonUnitalAlgEquiv x y
theorem map_add (e : σ ≃ₚ[F] τ) (x y : A) : e (x + y) = e x + e y :=
  _root_.map_add e.toNonUnitalAlgEquiv x y
theorem map_smul (e : σ ≃ₚ[F] τ) (c : F) (x : A) : e (c • x) = c • e x :=
  _root_.map_smul e.toNonUnitalAlgEquiv c x
theorem symm_map_form (e : σ ≃ₚ[F] τ) (x y : B) : τ x y = σ (e.symm x) (e.symm y) :=
  e.symm.map_form x y

end API
end FrobeniusPairEquiv
end FrobeniusPair

/-! ### Bilinear forms from `2 × 2` matrices and matrix congruence -/

section BilinAndMatrices

section MatrixBasics

/-- Construct an explicit `2 × 2` matrix over `R`. -/
def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

theorem mat2_def {R : Type*} (a b c d : R) :
    mat2 a b c d = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := by rfl
@[simp, grind =] theorem mat2_0_0 {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := by rfl
@[simp, grind =] theorem mat2_0_1 {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := by rfl
@[simp, grind =] theorem mat2_1_0 {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := by rfl
@[simp, grind =] theorem mat2_1_1 {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := by rfl

theorem mat2_eta {R : Type*} (S : Matrix (Fin 2) (Fin 2) R) :
    mat2 (S 0 0) (S 0 1) (S 1 0) (S 1 1) = S := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =] theorem mat2_eq_iff {R : Type*} (a b c d a' b' c' d' : R) :
    mat2 a b c d = mat2 a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  refine ⟨fun h ↦ ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1,
      congrFun (congrFun h 1) 0, congrFun (congrFun h 1) 1⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

end MatrixBasics

section CommRing

variable {F : Type*} [CommRing F]

theorem mat2_det (a b c d : F) : (mat2 a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

/-- The `F`-bilinear form on `M.Alg` represented by a `2 × 2` matrix `S` in the standard basis
`M.stdBasis`: `bilinOfMatrix M S u v = xᵀ S y`. -/
noncomputable def bilinOfMatrix (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F) :
    LinearMap.BilinForm F M.Alg := Matrix.toBilin M.stdBasis S

theorem bilinOfMatrix_def (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F) :
    bilinOfMatrix M S = Matrix.toBilin M.stdBasis S := by rfl

@[simp, grind =]
theorem bilinOfMatrix_apply (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F) (u v : M.Alg) :
    bilinOfMatrix M S u v = u.fst * S 0 0 * v.fst + u.fst * S 0 1 * v.snd +
      u.snd * S 1 0 * v.fst + u.snd * S 1 1 * v.snd := by
  simp only [bilinOfMatrix, Matrix.toBilin_apply, Fin.sum_univ_two, stdBasis_repr_zero,
    stdBasis_repr_one]; ring

theorem bilinOfMatrix_eq_dotProduct_mulVec (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F)
    (u v : M.Alg) : bilinOfMatrix M S u v = M.coords u ⬝ᵥ (S *ᵥ M.coords v) := by
  simp only [bilinOfMatrix_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, coords_zero,
    coords_one]; ring

theorem bilinOfMatrix_stdBasis (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F)
    (i j : Fin 2) : bilinOfMatrix M S (M.stdBasis i) (M.stdBasis j) = S i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- The eight bilinear equations equating the monomial coefficients of `(xᵀ ⊗ yᵀ) Aᵀ S z` and
`xᵀ S A (y ⊗ z)` for structure-constants matrix `M` and bilinear-form matrix `S`. -/
def form2Cond (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F) : Prop :=
  M.β₁ * S 1 0 = M.β₁ * S 0 1 ∧ M.α₂ * S 0 0 + M.β₂ * S 1 0 = M.α₃ * S 0 0 + M.β₃ * S 0 1 ∧
  M.α₃ * S 0 0 + M.β₃ * S 1 0 = M.α₁ * S 1 0 + M.β₁ * S 1 1 ∧
  M.α₄ * S 0 0 + M.β₄ * S 1 0 = M.α₃ * S 1 0 + M.β₃ * S 1 1 ∧
  M.α₁ * S 0 1 + M.β₁ * S 1 1 = M.α₂ * S 0 0 + M.β₂ * S 0 1 ∧
  M.α₂ * S 0 1 + M.β₂ * S 1 1 = M.α₄ * S 0 0 + M.β₄ * S 0 1 ∧
  M.α₃ * S 0 1 + M.β₃ * S 1 1 = M.α₂ * S 1 0 + M.β₂ * S 1 1 ∧ M.α₄ * S 0 1 = M.α₄ * S 1 0

theorem form2Cond_def (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F) :
    form2Cond M S = (M.β₁ * S 1 0 = M.β₁ * S 0 1 ∧
      M.α₂ * S 0 0 + M.β₂ * S 1 0 = M.α₃ * S 0 0 + M.β₃ * S 0 1 ∧
      M.α₃ * S 0 0 + M.β₃ * S 1 0 = M.α₁ * S 1 0 + M.β₁ * S 1 1 ∧
      M.α₄ * S 0 0 + M.β₄ * S 1 0 = M.α₃ * S 1 0 + M.β₃ * S 1 1 ∧
      M.α₁ * S 0 1 + M.β₁ * S 1 1 = M.α₂ * S 0 0 + M.β₂ * S 0 1 ∧
      M.α₂ * S 0 1 + M.β₂ * S 1 1 = M.α₄ * S 0 0 + M.β₄ * S 0 1 ∧
      M.α₃ * S 0 1 + M.β₃ * S 1 1 = M.α₂ * S 1 0 + M.β₂ * S 1 1 ∧
      M.α₄ * S 0 1 = M.α₄ * S 1 0) := by rfl

@[simp, grind =] theorem form2Cond_iff (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F) :
    form2Cond M S ↔ M.β₁ * S 1 0 = M.β₁ * S 0 1 ∧
      M.α₂ * S 0 0 + M.β₂ * S 1 0 = M.α₃ * S 0 0 + M.β₃ * S 0 1 ∧
      M.α₃ * S 0 0 + M.β₃ * S 1 0 = M.α₁ * S 1 0 + M.β₁ * S 1 1 ∧
      M.α₄ * S 0 0 + M.β₄ * S 1 0 = M.α₃ * S 1 0 + M.β₃ * S 1 1 ∧
      M.α₁ * S 0 1 + M.β₁ * S 1 1 = M.α₂ * S 0 0 + M.β₂ * S 0 1 ∧
      M.α₂ * S 0 1 + M.β₂ * S 1 1 = M.α₄ * S 0 0 + M.β₄ * S 0 1 ∧
      M.α₃ * S 0 1 + M.β₃ * S 1 1 = M.α₂ * S 1 0 + M.β₂ * S 1 1 ∧
      M.α₄ * S 0 1 = M.α₄ * S 1 0 := by rfl

/-- Congruence action `(g, S) ↦ gᵀ * S * g` on `2 × 2` matrices. -/
def congMat (g S : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) F := gᵀ * S * g

theorem congMat_def (g S : Matrix (Fin 2) (Fin 2) F) : congMat g S = gᵀ * S * g := by rfl
@[simp, grind =] theorem congMat_apply (g S : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) :
    congMat g S i j = (gᵀ * S * g) i j := by rfl
@[simp, grind =] theorem congMat_one (S : Matrix (Fin 2) (Fin 2) F) :
    congMat (1 : Matrix (Fin 2) (Fin 2) F) S = S := by simp [congMat]
theorem congMat_mul (g h S : Matrix (Fin 2) (Fin 2) F) :
    congMat (g * h) S = congMat h (congMat g S) := by
  simp only [congMat, Matrix.transpose_mul, Matrix.mul_assoc]
@[simp, grind =] theorem congMat_neg (g S : Matrix (Fin 2) (Fin 2) F) :
    congMat (-g) S = congMat g S := by simp [congMat]
theorem det_congMat (g S : Matrix (Fin 2) (Fin 2) F) :
    (congMat g S).det = g.det * S.det * g.det := by
  simp [congMat, Matrix.det_mul, Matrix.det_transpose]

theorem congMat_entries (g S : Matrix (Fin 2) (Fin 2) F) :
    congMat g S 0 0 = g 0 0 * g 0 0 * S 0 0 + g 0 0 * g 1 0 * S 0 1 +
      g 1 0 * g 0 0 * S 1 0 + g 1 0 * g 1 0 * S 1 1 ∧
    congMat g S 0 1 = g 0 0 * g 0 1 * S 0 0 + g 0 0 * g 1 1 * S 0 1 +
      g 1 0 * g 0 1 * S 1 0 + g 1 0 * g 1 1 * S 1 1 ∧
    congMat g S 1 0 = g 0 1 * g 0 0 * S 0 0 + g 0 1 * g 1 0 * S 0 1 +
      g 1 1 * g 0 0 * S 1 0 + g 1 1 * g 1 0 * S 1 1 ∧
    congMat g S 1 1 = g 0 1 * g 0 1 * S 0 0 + g 0 1 * g 1 1 * S 0 1 +
      g 1 1 * g 0 1 * S 1 0 + g 1 1 * g 1 1 * S 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [congMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring

theorem congMat_mat2 (g00 g01 g10 g11 a b c d : F) :
    congMat (mat2 g00 g01 g10 g11) (mat2 a b c d) =
      mat2 (g00 ^ 2 * a + g00 * g10 * (b + c) + g10 ^ 2 * d)
        (g00 * g01 * a + g00 * g11 * b + g10 * g01 * c + g10 * g11 * d)
        (g01 * g00 * a + g01 * g10 * b + g11 * g00 * c + g11 * g10 * d)
        (g01 ^ 2 * a + g01 * g11 * (b + c) + g11 ^ 2 * d) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [congMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring

theorem congMat_lower (g00 g10 g11 a b c d : F) :
    congMat (mat2 g00 0 g10 g11) (mat2 a b c d) =
      mat2 (g00 ^ 2 * a + g00 * g10 * (b + c) + g10 ^ 2 * d)
        (g00 * g11 * b + g10 * g11 * d) (g00 * g11 * c + g10 * g11 * d) (g11 ^ 2 * d) := by
  rw [congMat_mat2]; simp [mul_comm]

theorem congMat_gl_lower (g : GL (Fin 2) F) (hg : g 0 1 = 0) (S : Matrix (Fin 2) (Fin 2) F) :
    congMat g.1 S =
      mat2 (g 0 0 ^ 2 * S 0 0 + g 0 0 * g 1 0 * (S 0 1 + S 1 0) + g 1 0 ^ 2 * S 1 1)
        (g 0 0 * g 1 1 * S 0 1 + g 1 0 * g 1 1 * S 1 1)
        (g 0 0 * g 1 1 * S 1 0 + g 1 0 * g 1 1 * S 1 1) (g 1 1 ^ 2 * S 1 1) := by
  have hg1 : g.1 = mat2 (g 0 0) 0 (g 1 0) (g 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hg]
  conv_lhs => rw [hg1, ← mat2_eta S]
  exact congMat_lower (g 0 0) (g 1 0) (g 1 1) (S 0 0) (S 0 1) (S 1 0) (S 1 1)

theorem congMat_gl_lower_iff {g : GL (Fin 2) F} (hb : g 0 1 = 0)
    {S T : Matrix (Fin 2) (Fin 2) F} :
    T = congMat g.1 S ↔
      T 0 0 = g 0 0 ^ 2 * S 0 0 + g 0 0 * g 1 0 * (S 0 1 + S 1 0) + g 1 0 ^ 2 * S 1 1 ∧
      T 0 1 = g 0 0 * g 1 1 * S 0 1 + g 1 0 * g 1 1 * S 1 1 ∧
      T 1 0 = g 0 0 * g 1 1 * S 1 0 + g 1 0 * g 1 1 * S 1 1 ∧
      T 1 1 = g 1 1 ^ 2 * S 1 1 := by
  rw [congMat_gl_lower g hb S, ← mat2_eta T, mat2_eq_iff]; rfl

/-- Bilinear form congruence orbit relation induced by a predicate `P` on `GL (Fin 2) F`. -/
def BilinOrbitEquiv (P : GL (Fin 2) F → Prop) (S T : Matrix (Fin 2) (Fin 2) F) : Prop :=
  ∃ g : GL (Fin 2) F, P g ∧ T = congMat g.1 S

theorem bilinOrbitEquiv_def (P : GL (Fin 2) F → Prop) (S T : Matrix (Fin 2) (Fin 2) F) :
    BilinOrbitEquiv P S T = ∃ g : GL (Fin 2) F, P g ∧ T = congMat g.1 S := by rfl
@[simp, grind =] theorem bilinOrbitEquiv_iff (P : GL (Fin 2) F → Prop)
    (S T : Matrix (Fin 2) (Fin 2) F) :
    BilinOrbitEquiv P S T ↔ ∃ g : GL (Fin 2) F, P g ∧ T = congMat g.1 S := by rfl
theorem bilinOrbitEquiv_refl {P : GL (Fin 2) F → Prop} (h1 : P 1)
    (S : Matrix (Fin 2) (Fin 2) F) : BilinOrbitEquiv P S S := ⟨1, h1, by simp⟩
theorem bilinOrbitEquiv_symm {P : GL (Fin 2) F → Prop} (hinv : ∀ g, P g → P g⁻¹)
    {S T : Matrix (Fin 2) (Fin 2) F} (h : BilinOrbitEquiv P S T) : BilinOrbitEquiv P T S := by
  rcases h with ⟨g, hg, rfl⟩; refine ⟨g⁻¹, hinv g hg, ?_⟩
  rw [← congMat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, congMat_one]
theorem bilinOrbitEquiv_trans {P : GL (Fin 2) F → Prop} (hmul : ∀ g h, P g → P h → P (g * h))
    {S T U : Matrix (Fin 2) (Fin 2) F} (h1 : BilinOrbitEquiv P S T) (h2 : BilinOrbitEquiv P T U) :
    BilinOrbitEquiv P S U := by
  rcases h1 with ⟨g, hg, rfl⟩; rcases h2 with ⟨k, hk, rfl⟩
  exact ⟨g * k, hmul g k hg hk, by rw [Units.val_mul, congMat_mul]⟩

end CommRing

section Field

variable {F : Type*} [Field F]

@[simp, grind =]
theorem bilinOfMatrix_nondegenerate_iff (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F) :
    (bilinOfMatrix M S).Nondegenerate ↔ S.det ≠ 0 := by
  rw [bilinOfMatrix_def, LinearMap.BilinForm.nondegenerate_iff_det_ne_zero M.stdBasis,
    LinearMap.BilinForm.toMatrix_toBilin]

@[simp, grind =]
theorem det_congMat_ne_zero_iff (g : GL (Fin 2) F) (S : Matrix (Fin 2) (Fin 2) F) :
    (congMat (g : Matrix (Fin 2) (Fin 2) F) S).det ≠ 0 ↔ S.det ≠ 0 := by
  rw [det_congMat, mul_ne_zero_iff, mul_ne_zero_iff]
  have hg : (g : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨hg, h⟩, hg⟩⟩

theorem bilinOrbitEquiv_det_ne_zero {P : GL (Fin 2) F → Prop} {S T : Matrix (Fin 2) (Fin 2) F}
    (h : BilinOrbitEquiv P S T) : T.det ≠ 0 ↔ S.det ≠ 0 := by
  rcases h with ⟨g, -, rfl⟩; exact det_congMat_ne_zero_iff g S

/-- Negate a `GL (Fin 2) F` matrix entrywise. -/
def gl2Neg (g : GL (Fin 2) F) : GL (Fin 2) F :=
  gl2Mk (-g 0 0) (-g 0 1) (-g 1 0) (-g 1 1) <| by
    have h := Matrix.GeneralLinearGroup.det_ne_zero g
    rw [Matrix.det_fin_two] at h; simpa [sub_eq_add_neg] using h

@[simp, grind =] theorem gl2Neg_0_0 (g : GL (Fin 2) F) : (gl2Neg g) 0 0 = -g 0 0 := by rfl
@[simp, grind =] theorem gl2Neg_0_1 (g : GL (Fin 2) F) : (gl2Neg g) 0 1 = -g 0 1 := by rfl
@[simp, grind =] theorem gl2Neg_1_0 (g : GL (Fin 2) F) : (gl2Neg g) 1 0 = -g 1 0 := by rfl
@[simp, grind =] theorem gl2Neg_1_1 (g : GL (Fin 2) F) : (gl2Neg g) 1 1 = -g 1 1 := by rfl
@[simp, grind =] theorem gl2Neg_val (g : GL (Fin 2) F) : (gl2Neg g).1 = -g.1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem gl2_lower_entries_ne_zero {g : GL (Fin 2) F} (hg : g 0 1 = 0) :
    g 0 0 ≠ 0 ∧ g 1 1 ≠ 0 := by
  have h := Matrix.GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_fin_two, hg, zero_mul, sub_zero, mul_ne_zero_iff] at h; exact h

theorem gl2_eq_mk_entries {g : GL (Fin 2) F} {a b c d : F} {hdet : a * d - b * c ≠ 0}
    (h00 : g 0 0 = a) (h01 : g 0 1 = b) (h10 : g 1 0 = c) (h11 : g 1 1 = d) :
    g = gl2Mk a b c d hdet := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- Equivalence of algebra-form pairs `(M, S)` and `(N, T)` via change-of-basis matrix `g`. -/
def AlgPairCong (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F)
    (N : StructMatrix F) (T : Matrix (Fin 2) (Fin 2) F) : Prop :=
  ∃ g : GL (Fin 2) F, M.changeBasis g = N ∧ T = congMat g.1 S

theorem algPairCong_def (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F)
    (N : StructMatrix F) (T : Matrix (Fin 2) (Fin 2) F) :
    AlgPairCong M S N T = ∃ g : GL (Fin 2) F, M.changeBasis g = N ∧ T = congMat g.1 S := by rfl
@[simp, grind =] theorem algPairCong_iff (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F)
    (N : StructMatrix F) (T : Matrix (Fin 2) (Fin 2) F) :
    AlgPairCong M S N T ↔ ∃ g : GL (Fin 2) F, M.changeBasis g = N ∧ T = congMat g.1 S := by
  rfl
theorem algPairCong_refl (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F) :
    AlgPairCong M S M S := ⟨1, M.changeBasis_one, by simp⟩
theorem algPairCong_symm {M N : StructMatrix F} {S T : Matrix (Fin 2) (Fin 2) F}
    (h : AlgPairCong M S N T) : AlgPairCong N T M S := by
  rcases h with ⟨g, rfl, rfl⟩
  refine ⟨g⁻¹, by rw [changeBasis_mul, mul_inv_cancel, changeBasis_one], ?_⟩
  rw [← congMat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, congMat_one]
theorem algPairCong_trans {M N P : StructMatrix F} {S T U : Matrix (Fin 2) (Fin 2) F}
    (h1 : AlgPairCong M S N T) (h2 : AlgPairCong N T P U) : AlgPairCong M S P U := by
  rcases h1 with ⟨g, rfl, rfl⟩; rcases h2 with ⟨k, rfl, rfl⟩
  exact ⟨g * k, by rw [changeBasis_mul], by rw [Units.val_mul, congMat_mul]⟩

/-- Fixed-algebra pair congruence orbit relation on bilinear forms `S, T` for `M`. -/
def AlgPairOrbit (M : StructMatrix F) (S T : Matrix (Fin 2) (Fin 2) F) : Prop :=
  AlgPairCong M S M T

theorem algPairOrbit_def (M : StructMatrix F) (S T : Matrix (Fin 2) (Fin 2) F) :
    AlgPairOrbit M S T = AlgPairCong M S M T := by rfl
@[simp, grind =] theorem algPairOrbit_iff (M : StructMatrix F) (S T : Matrix (Fin 2) (Fin 2) F) :
    AlgPairOrbit M S T ↔ ∃ g : GL (Fin 2) F, M.changeBasis g = M ∧ T = congMat g.1 S := by
  rfl
theorem algPairOrbit_refl (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F) :
    AlgPairOrbit M S S := algPairCong_refl M S
theorem algPairOrbit_symm {M : StructMatrix F} {S T : Matrix (Fin 2) (Fin 2) F}
    (h : AlgPairOrbit M S T) : AlgPairOrbit M T S := algPairCong_symm h
theorem algPairOrbit_trans {M : StructMatrix F} {S T U : Matrix (Fin 2) (Fin 2) F}
    (h1 : AlgPairOrbit M S T) (h2 : AlgPairOrbit M T U) : AlgPairOrbit M S U :=
  algPairCong_trans h1 h2

theorem algPairOrbit_iff_bilinOrbitEquiv {M : StructMatrix F} {P : GL (Fin 2) F → Prop}
    (hAut : ∀ g : GL (Fin 2) F, M.changeBasis g = M ↔ P g) (S T : Matrix (Fin 2) (Fin 2) F) :
    AlgPairOrbit M S T ↔ BilinOrbitEquiv P S T := by
  simp only [algPairOrbit_iff, bilinOrbitEquiv_iff, hAut]

end Field

end BilinAndMatrices

/-! ### Associativity, unitality, and automorphism groups -/

section AssociativityAndAut

section RingAssoc
variable {R : Type*} [CommRing R]

/-- A structure-constants matrix `M` defines an associative algebra `M.Alg`. -/
def IsAssocStruct (M : StructMatrix R) : Prop := ∀ x y z : M.Alg, (x * y) * z = x * (y * z)
theorem isAssocStruct_def (M : StructMatrix R) :
    IsAssocStruct M = (∀ x y z : M.Alg, (x * y) * z = x * (y * z)) := by rfl
@[simp, grind =] theorem isAssocStruct_iff (M : StructMatrix R) :
    IsAssocStruct M ↔ ∀ x y z : M.Alg, (x * y) * z = x * (y * z) := by rfl
/-- `IsAssocStruct M` is equivalent to `Std.Associative` for multiplication on `M.Alg`. -/
theorem isAssocStruct_iff_associative_alg (M : StructMatrix R) :
    IsAssocStruct M ↔ Std.Associative (α := M.Alg) (· * ·) := ⟨fun h ↦ ⟨h⟩, fun h ↦ h.assoc⟩
/-- Construct a `NonUnitalRing` structure on `M.Alg` from `IsAssocStruct M`. -/
@[expose, instance_reducible]
def nonUnitalRingOfIsAssocStruct (M : StructMatrix R) (h : IsAssocStruct M) :
    NonUnitalRing M.Alg where mul_assoc := (isAssocStruct_iff M).mp h

end RingAssoc

section Unitality
/-- An element `u : A` is a two-sided multiplicative unit of `A`. -/
def IsTwoSidedUnit {A : Type*} [Mul A] (u : A) : Prop := ∀ x : A, u * x = x ∧ x * u = x
theorem isTwoSidedUnit_def {A : Type*} [Mul A] (u : A) :
    IsTwoSidedUnit u = (∀ x : A, u * x = x ∧ x * u = x) := by rfl
@[simp, grind =] theorem isTwoSidedUnit_iff {A : Type*} [Mul A] (u : A) :
    IsTwoSidedUnit u ↔ ∀ x : A, u * x = x ∧ x * u = x := by rfl
/-- Any two two-sided units in a magma are equal. -/
theorem eq_of_isTwoSidedUnit {A : Type*} [Mul A] {u v : A}
    (hu : IsTwoSidedUnit u) (hv : IsTwoSidedUnit v) : u = v := (hv u).2.symm.trans (hu v).1
/-- A magma `A` is unital if it admits a two-sided unit. -/
def IsUnitalAlg (A : Type*) [Mul A] : Prop := ∃ u : A, IsTwoSidedUnit u
theorem isUnitalAlg_def (A : Type*) [Mul A] : IsUnitalAlg A = (∃ u : A, IsTwoSidedUnit u) := by
  rfl
@[simp, grind =] theorem isUnitalAlg_iff (A : Type*) [Mul A] :
    IsUnitalAlg A ↔ ∃ u : A, IsTwoSidedUnit u := by rfl
/-- A magma `A` has a left unit if some element acts as a left identity. -/
def HasLeftUnit (A : Type*) [Mul A] : Prop := ∃ u : A, ∀ x : A, u * x = x
theorem hasLeftUnit_def (A : Type*) [Mul A] : HasLeftUnit A = (∃ u : A, ∀ x : A, u * x = x) := by
  rfl
@[simp, grind =] theorem hasLeftUnit_iff (A : Type*) [Mul A] :
    HasLeftUnit A ↔ ∃ u : A, ∀ x : A, u * x = x := by rfl
end Unitality

section AutomorphismSubgroup
variable {F : Type*} [Field F]

/-- The subgroup of `GL (Fin 2) F` stabilizing `M` under `changeBasis`. -/
def autSubgroup (M : StructMatrix F) : Subgroup (GL (Fin 2) F) where
  carrier := { g : GL (Fin 2) F | M.changeBasis g = M }
  mul_mem' {g h} hg hh := by
    change M.changeBasis (g * h) = M; rw [← StructMatrix.changeBasis_mul, hg, hh]
  one_mem' := StructMatrix.changeBasis_one M
  inv_mem' {g} hg := by
    change M.changeBasis g⁻¹ = M
    simpa [StructMatrix.changeBasis_mul] using (congrArg (fun N ↦ N.changeBasis g⁻¹) hg).symm

@[simp, grind =] theorem mem_autSubgroup_iff (M : StructMatrix F) (g : GL (Fin 2) F) :
    g ∈ autSubgroup M ↔ M.changeBasis g = M := by rfl

/-- Wrapper type equipping `M.Alg ≃ₙₐ[F] M.Alg` with a `Group` structure under composition. -/
@[ext] structure AlgAut (M : StructMatrix F) where
  /-- The underlying non-unital `F`-algebra automorphism. -/
  toEquiv : M.Alg ≃ₙₐ[F] M.Alg

instance instGroupAlgAut (M : StructMatrix F) : Group (AlgAut M) where
  mul φ ψ := ⟨ψ.toEquiv.trans φ.toEquiv⟩
  one := ⟨NonUnitalAlgEquiv.refl F M.Alg⟩
  inv φ := ⟨φ.toEquiv.symm⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := AlgAut.ext (NonUnitalAlgEquiv.ext fun _ ↦ rfl)
  mul_one _ := AlgAut.ext (NonUnitalAlgEquiv.ext fun _ ↦ rfl)
  inv_mul_cancel φ := AlgAut.ext (NonUnitalAlgEquiv.ext fun x ↦ φ.toEquiv.symm_apply_apply x)

end AutomorphismSubgroup

end AssociativityAndAut

end Papers.arxiv_2308_05246
