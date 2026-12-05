module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanshan Liu, Liangyun Chen, "Deformations
   and abelian extensions of compatible pre-Lie algebras", arXiv:2302.07178,
   https://arxiv.org/abs/2302.07178v1, DOI: https://doi.org/10.1016/j.geomphys.2024.105335.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.PreLie.Representation
public import PaperLib.Algebra.DifferentialGraded.Lie

/-!
# Compatible Pre-Lie Algebras, Representations, Compatible Lie Algebras, and Bidifferential DGLAs

This module formalizes the algebraic foundations of compatible pre-Lie algebras over an arbitrary
commutative ring `R`, proving every result under standard Lean axioms without characteristic or
invertibility assumptions (with an explicit half-bracket equivalence when `2` is invertible):

1. **Compatible pre-Lie algebras and linear pencils**: `IsCompatiblePreLie`, bundled
   `CompatiblePreLieAlgebra`, bridges `toLeftPreLieAlgebra₁` / `toLeftPreLieAlgebra₂` to Mathlib's
   `LeftPreLieAlgebra`, the linear-combination characterization
   `isCompatiblePreLie_iff_forall_linear_comb`, homomorphisms `IsCompatiblePreLieHom` and
   `CompatiblePreLieHom`, and a nontrivial concrete instance `compatiblePreLieProd` on `R × R`.
2. **Representations and semidirect products**: `IsCompatiblePreLieRep`, the regular representation
   `IsCompatiblePreLie.isCompatiblePreLieRep_regular`, the zero representation
   `isCompatiblePreLieRep_zero`, and the semidirect product characterization
   `isCompatiblePreLie_preLieSemidirectBilin_iff` together with `CompatiblePreLieSemidirect`.
3. **Compatible Lie algebras and the sub-adjacent functor**: `IsLieBracket`, `IsCompatibleLie`,
   `CompatibleLieAlgebra`, `IsCompatibleLieRep`, the sub-adjacent compatible Lie algebra and its
   left-multiplication representation `IsCompatiblePreLie.subAdjacentCompatibleLie`, and the
   representation `(ρ - μ, ρ' - μ')` via `IsCompatiblePreLieRep.subAdjacentCompatibleLieRep`.
4. **Bidifferential graded Lie algebras and Maurer--Cartan elements**:
   `IsBidiffGradedLieAlgebra`, `isBidiffGradedLieAlgebra_zero`, `IsBidiffMaurerCartan`,
   `isBidiffMaurerCartan_iff_half`, and `IsBidiffMaurerCartan.add_isMaurerCartan`.

## Main declarations

- `Papers.arxiv_2302_07178.IsCompatiblePreLie`,
  `Papers.arxiv_2302_07178.CompatiblePreLieAlgebra`,
  `Papers.arxiv_2302_07178.isCompatiblePreLie_iff_forall_linear_comb`,
  `Papers.arxiv_2302_07178.IsCompatiblePreLieHom`,
  `Papers.arxiv_2302_07178.CompatiblePreLieHom`,
  `Papers.arxiv_2302_07178.compatiblePreLieProd`.
- `Papers.arxiv_2302_07178.IsCompatiblePreLieRep`,
  `Papers.arxiv_2302_07178.IsCompatiblePreLie.isCompatiblePreLieRep_regular`,
  `Papers.arxiv_2302_07178.isCompatiblePreLieRep_zero`,
  `Papers.arxiv_2302_07178.isCompatiblePreLie_preLieSemidirectBilin_iff`,
  `Papers.arxiv_2302_07178.CompatiblePreLieSemidirect`.
- `Papers.arxiv_2302_07178.IsLieBracket`,
  `Papers.arxiv_2302_07178.IsCompatibleLie`,
  `Papers.arxiv_2302_07178.CompatibleLieAlgebra`,
  `Papers.arxiv_2302_07178.IsCompatibleLieRep`,
  `Papers.arxiv_2302_07178.IsCompatiblePreLie.subAdjacentCompatibleLie`,
  `Papers.arxiv_2302_07178.IsCompatiblePreLieRep.subAdjacentCompatibleLieRep`.
- `Papers.arxiv_2302_07178.IsBidiffGradedLieAlgebra`,
  `Papers.arxiv_2302_07178.isBidiffGradedLieAlgebra_zero`,
  `Papers.arxiv_2302_07178.IsBidiffMaurerCartan`,
  `Papers.arxiv_2302_07178.isBidiffMaurerCartan_iff_half`,
  `Papers.arxiv_2302_07178.IsBidiffMaurerCartan.add_isMaurerCartan`.

## Source correspondence

- `main.tex`, Section 2:
  - Compatible pre-Lie algebra (`\eqref{compatible-pre-Lie}`): `IsCompatiblePreLie`,
    `CompatiblePreLieAlgebra`.
  - Linear pencil characterization (`\label{linear}`, `\eqref{compatible-product}`):
    `isCompatiblePreLie_iff_forall_linear_comb`.
  - Compatible pre-Lie homomorphism: `IsCompatiblePreLieHom`, `CompatiblePreLieHom`.
  - Compatible pre-Lie representation (`\eqref{rep-1}`, `\eqref{rep-2}`) and regular
    representation: `IsCompatiblePreLieRep`, `IsCompatiblePreLie.isCompatiblePreLieRep_regular`.
  - Semidirect product compatible pre-Lie algebra: `isCompatiblePreLie_preLieSemidirectBilin_iff`,
    `CompatiblePreLieSemidirect`.
  - Compatible Lie algebra and representation: `IsLieBracket`, `IsCompatibleLie`,
    `CompatibleLieAlgebra`, `IsCompatibleLieRep`.
  - Sub-adjacent compatible Lie algebra and representation `(ρ - μ, ρ' - μ')`:
    `IsCompatiblePreLie.subAdjacentCompatibleLie`,
    `IsCompatiblePreLieRep.subAdjacentCompatibleLieRep`.
  - Bidifferential graded Lie algebra and Maurer--Cartan elements:
    `IsBidiffGradedLieAlgebra`, `IsBidiffMaurerCartan`, `isBidiffMaurerCartan_iff_half`.
-/

public section

namespace Papers.arxiv_2302_07178

/-! ### 1. Compatible Pre-Lie Algebras and Linear Pencils -/

section CompatiblePreLie
variable {R g g' : Type*} [CommRing R] [AddCommGroup g] [Module R g]
  [AddCommGroup g'] [Module R g']

/-- Two `R`-bilinear multiplications `mul₁, mul₂ : g →ₗ[R] g →ₗ[R] g` form a compatible pre-Lie
algebra structure on `g` if both are left-symmetric and satisfy the mixed associator symmetry
`(x * y) · z + (x · y) * z - x · (y * z) - x * (y · z) - (y * x) · z - (y · x) * z + y · (x * z)`
`+ y * (x · z) = 0`. -/
def IsCompatiblePreLie (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g) : Prop :=
  LinearMap.IsLeftSymmetric mul₁ ∧ LinearMap.IsLeftSymmetric mul₂ ∧
    ∀ x y z : g,
      mul₁ (mul₂ x y) z + mul₂ (mul₁ x y) z - mul₁ x (mul₂ y z) - mul₂ x (mul₁ y z) -
        mul₁ (mul₂ y x) z - mul₂ (mul₁ y x) z + mul₁ y (mul₂ x z) + mul₂ y (mul₁ x z) = 0

/-- Definitional unfolding of `IsCompatiblePreLie`. -/
theorem isCompatiblePreLie_def (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g) :
    IsCompatiblePreLie mul₁ mul₂ ↔
      LinearMap.IsLeftSymmetric mul₁ ∧ LinearMap.IsLeftSymmetric mul₂ ∧
        ∀ x y z : g,
          mul₁ (mul₂ x y) z + mul₂ (mul₁ x y) z - mul₁ x (mul₂ y z) - mul₂ x (mul₁ y z) -
            mul₁ (mul₂ y x) z - mul₂ (mul₁ y x) z + mul₁ y (mul₂ x z) + mul₂ y (mul₁ x z) = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isCompatiblePreLie_iff {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} :
    IsCompatiblePreLie mul₁ mul₂ ↔
      LinearMap.IsLeftSymmetric mul₁ ∧ LinearMap.IsLeftSymmetric mul₂ ∧
        ∀ x y z : g,
          mul₁ (mul₂ x y) z + mul₂ (mul₁ x y) z - mul₁ x (mul₂ y z) - mul₂ x (mul₁ y z) -
            mul₁ (mul₂ y x) z - mul₂ (mul₁ y x) z + mul₁ y (mul₂ x z) + mul₂ y (mul₁ x z) = 0 :=
  Iff.rfl

/-- Left-symmetry of the first multiplication in `IsCompatiblePreLie`. -/
theorem IsCompatiblePreLie.isLeftSymmetric_left {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (h : IsCompatiblePreLie mul₁ mul₂) : LinearMap.IsLeftSymmetric mul₁ := h.1

/-- Left-symmetry of the second multiplication in `IsCompatiblePreLie`. -/
theorem IsCompatiblePreLie.isLeftSymmetric_right {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (h : IsCompatiblePreLie mul₁ mul₂) : LinearMap.IsLeftSymmetric mul₂ := h.2.1

/-- Pointwise mixed associator compatibility identity for `IsCompatiblePreLie`. -/
theorem IsCompatiblePreLie.compat_apply {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (h : IsCompatiblePreLie mul₁ mul₂) (x y z : g) :
    mul₁ (mul₂ x y) z + mul₂ (mul₁ x y) z - mul₁ x (mul₂ y z) - mul₂ x (mul₁ y z) -
      mul₁ (mul₂ y x) z - mul₂ (mul₁ y x) z + mul₁ y (mul₂ x z) + mul₂ y (mul₁ x z) = 0 :=
  h.2.2 x y z

/-- Symmetry of `IsCompatiblePreLie` in its two multiplications. -/
theorem IsCompatiblePreLie.symm {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (h : IsCompatiblePreLie mul₁ mul₂) : IsCompatiblePreLie mul₂ mul₁ := by
  refine ⟨h.isLeftSymmetric_right, h.isLeftSymmetric_left, fun x y z ↦ ?_⟩
  have hc := h.compat_apply x y z
  rw [← hc]; abel

/-- Any left-symmetric multiplication is compatible with itself. -/
theorem isCompatiblePreLie_self {mul : g →ₗ[R] g →ₗ[R] g}
    (h : LinearMap.IsLeftSymmetric mul) : IsCompatiblePreLie mul mul := by
  refine ⟨h, h, fun x y z ↦ ?_⟩
  have hxy := h x y z
  simp only [LinearMap.mulAssociator_apply] at hxy
  have hgoal :
      mul (mul x y) z + mul (mul x y) z - mul x (mul y z) - mul x (mul y z) -
        mul (mul y x) z - mul (mul y x) z + mul y (mul x z) + mul y (mul x z) =
      (mul (mul x y) z - mul x (mul y z) - (mul (mul y x) z - mul y (mul x z))) +
        (mul (mul x y) z - mul x (mul y z) - (mul (mul y x) z - mul y (mul x z))) := by abel
  rw [hgoal, hxy, sub_self, add_zero]

/-- `0` is compatible on the left with `mul₂` if and only if `mul₂` is left-symmetric. -/
theorem isCompatiblePreLie_zero_left_iff {mul₂ : g →ₗ[R] g →ₗ[R] g} :
    IsCompatiblePreLie (0 : g →ₗ[R] g →ₗ[R] g) mul₂ ↔ LinearMap.IsLeftSymmetric mul₂ := by
  simp [LinearMap.isLeftSymmetric_iff]

/-- `mul₁` is compatible on the right with `0` if and only if `mul₁` is left-symmetric. -/
theorem isCompatiblePreLie_zero_right_iff {mul₁ : g →ₗ[R] g →ₗ[R] g} :
    IsCompatiblePreLie mul₁ (0 : g →ₗ[R] g →ₗ[R] g) ↔ LinearMap.IsLeftSymmetric mul₁ := by
  simp [LinearMap.isLeftSymmetric_iff]

end CompatiblePreLie

/-- Bundled compatible pre-Lie algebra `(g, mul₁, mul₂)` over a commutative ring `R`. -/
@[ext]
structure CompatiblePreLieAlgebra (R g : Type*) [CommRing R] [AddCommGroup g] [Module R g] where
  /-- First left-symmetric multiplication `·`. -/
  mul₁ : g →ₗ[R] g →ₗ[R] g
  /-- Second left-symmetric multiplication `*`. -/
  mul₂ : g →ₗ[R] g →ₗ[R] g
  /-- Compatibility condition between `mul₁` and `mul₂`. -/
  isCompatiblePreLie : IsCompatiblePreLie mul₁ mul₂

section CompatiblePreLieHom
variable {R g g' : Type*} [CommRing R] [AddCommGroup g] [Module R g]
  [AddCommGroup g'] [Module R g']

/-- First Mathlib `LeftPreLieAlgebra` `(g, mul₁)` underlying a compatible pre-Lie algebra. -/
@[instance_reducible]
def CompatiblePreLieAlgebra.toLeftPreLieAlgebra₁ (A : CompatiblePreLieAlgebra R g) :
    @LeftPreLieAlgebra R _ (LinearMap.BilinAlg A.mul₁)
      (LinearMap.BilinAlg.leftPreLieRing A.isCompatiblePreLie.isLeftSymmetric_left) :=
  LinearMap.BilinAlg.leftPreLieAlgebra A.isCompatiblePreLie.isLeftSymmetric_left

/-- Second Mathlib `LeftPreLieAlgebra` `(g, mul₂)` underlying a compatible pre-Lie algebra. -/
@[instance_reducible]
def CompatiblePreLieAlgebra.toLeftPreLieAlgebra₂ (A : CompatiblePreLieAlgebra R g) :
    @LeftPreLieAlgebra R _ (LinearMap.BilinAlg A.mul₂)
      (LinearMap.BilinAlg.leftPreLieRing A.isCompatiblePreLie.isLeftSymmetric_right) :=
  LinearMap.BilinAlg.leftPreLieAlgebra A.isCompatiblePreLie.isLeftSymmetric_right

/-- **Linear-pencil characterization**: `(mul₁, mul₂)` is a compatible pre-Lie algebra structure
if and only if `mul₁` and `mul₂` are left-symmetric and every `R`-linear combination
`k₁ • mul₁ + k₂ • mul₂` is left-symmetric. -/
theorem isCompatiblePreLie_iff_forall_linear_comb {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} :
    IsCompatiblePreLie mul₁ mul₂ ↔
      LinearMap.IsLeftSymmetric mul₁ ∧ LinearMap.IsLeftSymmetric mul₂ ∧
        ∀ k₁ k₂ : R, LinearMap.IsLeftSymmetric (k₁ • mul₁ + k₂ • mul₂) := by
  refine ⟨fun h ↦ ⟨h.isLeftSymmetric_left, h.isLeftSymmetric_right, fun k₁ k₂ x y z ↦ ?_⟩,
    fun ⟨h₁, h₂, hlin⟩ ↦ ⟨h₁, h₂, fun x y z ↦ ?_⟩⟩
  · have ha₁ := h.isLeftSymmetric_left x y z
    have ha₂ := h.isLeftSymmetric_right x y z
    have hc := h.compat_apply x y z
    simp only [LinearMap.mulAssociator_apply] at ha₁ ha₂ ⊢
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_add,
      smul_smul, mul_comm k₂ k₁]
    have ha₁' := congrArg (fun u ↦ (k₁ * k₁) • u) (sub_eq_zero.mpr ha₁)
    have ha₂' := congrArg (fun u ↦ (k₂ * k₂) • u) (sub_eq_zero.mpr ha₂)
    have hc' := congrArg (fun u ↦ (k₁ * k₂) • u) hc
    rw [smul_zero] at ha₁' ha₂' hc'
    have hcomb := congrArg₂ (· + ·) (congrArg₂ (· + ·) ha₁' ha₂') hc'
    rw [add_zero, add_zero] at hcomb
    apply eq_of_sub_eq_zero
    rw [← hcomb]
    simp only [smul_add, smul_sub]
    abel
  · have hsum := hlin 1 1 x y z
    have ha₁ := h₁ x y z
    have ha₂ := h₂ x y z
    simp only [LinearMap.mulAssociator_apply, LinearMap.add_apply, one_smul, map_add]
      at hsum ha₁ ha₂
    have hsum' := sub_eq_zero.mpr hsum
    have ha₁' := sub_eq_zero.mpr ha₁
    have ha₂' := sub_eq_zero.mpr ha₂
    have hcomb := congrArg₂ (· - ·) (congrArg₂ (· - ·) hsum' ha₁') ha₂'
    rw [sub_zero, sub_zero] at hcomb
    rw [← hcomb]
    abel

/-- Every `R`-linear combination `k₁ • mul₁ + k₂ • mul₂` of a compatible pre-Lie pair is
left-symmetric. -/
theorem IsCompatiblePreLie.isLeftSymmetric_smul_add_smul {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (h : IsCompatiblePreLie mul₁ mul₂) (k₁ k₂ : R) :
    LinearMap.IsLeftSymmetric (k₁ • mul₁ + k₂ • mul₂) :=
  (isCompatiblePreLie_iff_forall_linear_comb.mp h).2.2 k₁ k₂

/-- An `R`-linear map `φ : g →ₗ[R] g'` is a compatible pre-Lie homomorphism from
`(mul₁, mul₂)` to `(mul₁', mul₂')` if it preserves both bilinear products. -/
def IsCompatiblePreLieHom (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (mul₁' mul₂' : g' →ₗ[R] g' →ₗ[R] g') (φ : g →ₗ[R] g') : Prop :=
  (∀ x y : g, φ (mul₁ x y) = mul₁' (φ x) (φ y)) ∧
    (∀ x y : g, φ (mul₂ x y) = mul₂' (φ x) (φ y))

/-- Definitional unfolding of `IsCompatiblePreLieHom`. -/
theorem isCompatiblePreLieHom_def (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (mul₁' mul₂' : g' →ₗ[R] g' →ₗ[R] g') (φ : g →ₗ[R] g') :
    IsCompatiblePreLieHom mul₁ mul₂ mul₁' mul₂' φ ↔
      (∀ x y : g, φ (mul₁ x y) = mul₁' (φ x) (φ y)) ∧
        (∀ x y : g, φ (mul₂ x y) = mul₂' (φ x) (φ y)) :=
  Iff.rfl

@[simp, grind =]
theorem isCompatiblePreLieHom_iff {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {mul₁' mul₂' : g' →ₗ[R] g' →ₗ[R] g'} {φ : g →ₗ[R] g'} :
    IsCompatiblePreLieHom mul₁ mul₂ mul₁' mul₂' φ ↔
      (∀ x y : g, φ (mul₁ x y) = mul₁' (φ x) (φ y)) ∧
        (∀ x y : g, φ (mul₂ x y) = mul₂' (φ x) (φ y)) :=
  Iff.rfl

/-- Bundled homomorphism `A → B` between compatible pre-Lie algebras. -/
@[ext]
structure CompatiblePreLieHom (A : CompatiblePreLieAlgebra R g)
    (B : CompatiblePreLieAlgebra R g') where
  /-- Underlying `R`-linear map `g →ₗ[R] g'`. -/
  toLinearMap : g →ₗ[R] g'
  /-- Preservation of the first product `mul₁`. -/
  map_mul₁' : ∀ x y : g, toLinearMap (A.mul₁ x y) = B.mul₁ (toLinearMap x) (toLinearMap y)
  /-- Preservation of the second product `mul₂`. -/
  map_mul₂' : ∀ x y : g, toLinearMap (A.mul₂ x y) = B.mul₂ (toLinearMap x) (toLinearMap y)

/-- Predicate form `IsCompatiblePreLieHom` of a bundled `CompatiblePreLieHom`. -/
theorem CompatiblePreLieHom.isCompatiblePreLieHom {A : CompatiblePreLieAlgebra R g}
    {B : CompatiblePreLieAlgebra R g'} (φ : CompatiblePreLieHom A B) :
    IsCompatiblePreLieHom A.mul₁ A.mul₂ B.mul₁ B.mul₂ φ.toLinearMap :=
  ⟨φ.map_mul₁', φ.map_mul₂'⟩

/-- Identity homomorphism on a compatible pre-Lie algebra. -/
def CompatiblePreLieHom.id (A : CompatiblePreLieAlgebra R g) : CompatiblePreLieHom A A where
  toLinearMap := LinearMap.id
  map_mul₁' _ _ := rfl
  map_mul₂' _ _ := rfl

end CompatiblePreLieHom

private def prodLeftMul (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (x.1 * y.1, x.1 * y.2))
    (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
    (fun r x y ↦ by ext <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
    (fun r x y ↦ by ext <;> simp [mul_left_comm])

private def prodRightMul (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (0, x.1 * y.2))
    (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
    (fun r x y ↦ by ext <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
    (fun r x y ↦ by ext <;> simp [mul_left_comm])

/-- Concrete compatible pre-Lie algebra structure on `R × R` over any commutative ring `R`,
with products `(x₁, x₂) · (y₁, y₂) = (x₁ y₁, x₁ y₂)` and
`(x₁, x₂) * (y₁, y₂) = (0, x₁ y₂)`. -/
def compatiblePreLieProd (R : Type*) [CommRing R] : CompatiblePreLieAlgebra R (R × R) where
  mul₁ := prodLeftMul R
  mul₂ := prodRightMul R
  isCompatiblePreLie := by
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · ext
      · simp [LinearMap.mulAssociator_apply, prodLeftMul]; ring
      · simp [LinearMap.mulAssociator_apply, prodLeftMul]; ring
    · ext
      · simp [LinearMap.mulAssociator_apply, prodRightMul]
      · simp only [LinearMap.mulAssociator_apply, prodRightMul, LinearMap.mk₂_apply,
          Prod.snd_sub, zero_mul, zero_sub]
        exact congrArg Neg.neg (mul_left_comm x.1 y.1 z.2)
    · ext
      · simp [prodLeftMul, prodRightMul]
      · simp [prodLeftMul, prodRightMul]; ring

/-- Over any nontrivial commutative ring `R`, the two products of `compatiblePreLieProd R` are
distinct and nonzero. -/
theorem compatiblePreLieProd_nontrivial {R : Type*} [CommRing R] [Nontrivial R] :
    (compatiblePreLieProd R).mul₁ ≠ 0 ∧ (compatiblePreLieProd R).mul₂ ≠ 0 ∧
      (compatiblePreLieProd R).mul₁ ≠ (compatiblePreLieProd R).mul₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg Prod.fst (DFunLike.congr_fun (DFunLike.congr_fun h (1, 0)) (1, 0))
    simp [compatiblePreLieProd, prodLeftMul] at h1
  · have h2 := congrArg Prod.snd (DFunLike.congr_fun (DFunLike.congr_fun h (1, 0)) (0, 1))
    simp [compatiblePreLieProd, prodRightMul] at h2
  · have h12 := congrArg Prod.fst (DFunLike.congr_fun (DFunLike.congr_fun h (1, 0)) (1, 0))
    simp [compatiblePreLieProd, prodLeftMul, prodRightMul] at h12

/-! ### 2. Representations and Semidirect Products -/

section CompatiblePreLieRep
variable {R g V : Type*} [CommRing R] [AddCommGroup g] [Module R g] [AddCommGroup V] [Module R V]

/-- A quadruple `(ρ, μ, ρ', μ')` of `R`-linear maps `g →ₗ[R] Module.End R V` is a representation
of a compatible pre-Lie algebra `(mul₁, mul₂)` on `V` if `(ρ, μ)` is a pre-Lie representation of
`mul₁`, `(ρ', μ')` is a pre-Lie representation of `mul₂`, and the two mixed bimodule identities hold
for all `x, y : g`. -/
def IsCompatiblePreLieRep (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ μ ρ' μ' : g →ₗ[R] Module.End R V) : Prop :=
  LinearMap.IsLeftSymmetricRep mul₁ ρ μ ∧ LinearMap.IsLeftSymmetricRep mul₂ ρ' μ' ∧
    (∀ x y : g,
      ρ (mul₂ x y) + ρ' (mul₁ x y) - ρ x ∘ₗ ρ' y - ρ' x ∘ₗ ρ y =
        ρ (mul₂ y x) + ρ' (mul₁ y x) - ρ y ∘ₗ ρ' x - ρ' y ∘ₗ ρ x) ∧
    (∀ x y : g,
      μ y ∘ₗ ρ' x - ρ x ∘ₗ μ' y - μ y ∘ₗ μ' x + μ (mul₂ x y) =
        -μ' y ∘ₗ ρ x + ρ' x ∘ₗ μ y + μ' y ∘ₗ μ x - μ' (mul₁ x y))

/-- Definitional unfolding of `IsCompatiblePreLieRep`. -/
theorem isCompatiblePreLieRep_def (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ μ ρ' μ' : g →ₗ[R] Module.End R V) :
    IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ' ↔
      LinearMap.IsLeftSymmetricRep mul₁ ρ μ ∧ LinearMap.IsLeftSymmetricRep mul₂ ρ' μ' ∧
        (∀ x y : g,
          ρ (mul₂ x y) + ρ' (mul₁ x y) - ρ x ∘ₗ ρ' y - ρ' x ∘ₗ ρ y =
            ρ (mul₂ y x) + ρ' (mul₁ y x) - ρ y ∘ₗ ρ' x - ρ' y ∘ₗ ρ x) ∧
        (∀ x y : g,
          μ y ∘ₗ ρ' x - ρ x ∘ₗ μ' y - μ y ∘ₗ μ' x + μ (mul₂ x y) =
            -μ' y ∘ₗ ρ x + ρ' x ∘ₗ μ y + μ' y ∘ₗ μ x - μ' (mul₁ x y)) :=
  Iff.rfl

@[simp, grind =]
theorem isCompatiblePreLieRep_iff {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} :
    IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ' ↔
      LinearMap.IsLeftSymmetricRep mul₁ ρ μ ∧ LinearMap.IsLeftSymmetricRep mul₂ ρ' μ' ∧
        (∀ x y : g,
          ρ (mul₂ x y) + ρ' (mul₁ x y) - ρ x ∘ₗ ρ' y - ρ' x ∘ₗ ρ y =
            ρ (mul₂ y x) + ρ' (mul₁ y x) - ρ y ∘ₗ ρ' x - ρ' y ∘ₗ ρ x) ∧
        (∀ x y : g,
          μ y ∘ₗ ρ' x - ρ x ∘ₗ μ' y - μ y ∘ₗ μ' x + μ (mul₂ x y) =
            -μ' y ∘ₗ ρ x + ρ' x ∘ₗ μ y + μ' y ∘ₗ μ x - μ' (mul₁ x y)) :=
  Iff.rfl

/-- First pre-Lie representation `(ρ, μ)` of `mul₁` in `IsCompatiblePreLieRep`. -/
theorem IsCompatiblePreLieRep.isLeftSymmetricRep_left {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} (h : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ') :
    LinearMap.IsLeftSymmetricRep mul₁ ρ μ := h.1

/-- Second pre-Lie representation `(ρ', μ')` of `mul₂` in `IsCompatiblePreLieRep`. -/
theorem IsCompatiblePreLieRep.isLeftSymmetricRep_right {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} (h : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ') :
    LinearMap.IsLeftSymmetricRep mul₂ ρ' μ' := h.2.1

/-- First mixed representation identity for `IsCompatiblePreLieRep`. -/
theorem IsCompatiblePreLieRep.mixed_left {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} (h : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ')
    (x y : g) :
    ρ (mul₂ x y) + ρ' (mul₁ x y) - ρ x ∘ₗ ρ' y - ρ' x ∘ₗ ρ y =
      ρ (mul₂ y x) + ρ' (mul₁ y x) - ρ y ∘ₗ ρ' x - ρ' y ∘ₗ ρ x :=
  h.2.2.1 x y

/-- Second mixed representation identity for `IsCompatiblePreLieRep`. -/
theorem IsCompatiblePreLieRep.mixed_right {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} (h : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ')
    (x y : g) :
    μ y ∘ₗ ρ' x - ρ x ∘ₗ μ' y - μ y ∘ₗ μ' x + μ (mul₂ x y) =
      -μ' y ∘ₗ ρ x + ρ' x ∘ₗ μ y + μ' y ∘ₗ μ x - μ' (mul₁ x y) :=
  h.2.2.2 x y

/-- The zero quadruple `(0, 0, 0, 0)` is a representation of any pair `(mul₁, mul₂)` on `V`. -/
theorem isCompatiblePreLieRep_zero (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g) :
    IsCompatiblePreLieRep mul₁ mul₂ (0 : g →ₗ[R] Module.End R V) 0 0 0 := by
  simp

/-- **Regular representation**: for any compatible pre-Lie pair `(mul₁, mul₂)`, the left and
right multiplication maps `(mul₁, mul₁.flip, mul₂, mul₂.flip)` form a representation on `g`. -/
theorem IsCompatiblePreLie.isCompatiblePreLieRep_regular {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (h : IsCompatiblePreLie mul₁ mul₂) :
    IsCompatiblePreLieRep mul₁ mul₂ mul₁ mul₁.flip mul₂ mul₂.flip := by
  refine ⟨h.isLeftSymmetric_left.isLeftSymmetricRep_regular,
    h.isLeftSymmetric_right.isLeftSymmetricRep_regular, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · ext z
    have hc := h.compat_apply x y z
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
    exact sub_eq_zero.mp (by rw [← hc]; abel)
  · ext z
    have hc := h.compat_apply z x y
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, LinearMap.flip_apply]
    apply eq_of_sub_eq_zero
    have hgoal :
        mul₁ (mul₂ x z) y - mul₁ x (mul₂ z y) - mul₁ (mul₂ z x) y + mul₁ z (mul₂ x y) -
          (-mul₂ (mul₁ x z) y + mul₂ x (mul₁ z y) + mul₂ (mul₁ z x) y - mul₂ z (mul₁ x y)) =
        -(mul₁ (mul₂ z x) y + mul₂ (mul₁ z x) y - mul₁ z (mul₂ x y) - mul₂ z (mul₁ x y) -
          mul₁ (mul₂ x z) y - mul₂ (mul₁ x z) y + mul₁ x (mul₂ z y) + mul₂ x (mul₁ z y)) := by
      abel
    rw [hgoal, hc, neg_zero]

/-- **Semidirect product characterization**: `(g × V, preLieSemidirectBilin mul₁ ρ μ,
preLieSemidirectBilin mul₂ ρ' μ')` is a compatible pre-Lie algebra if and only if `(mul₁, mul₂)` is
a compatible pre-Lie structure on `g` and `(ρ, μ, ρ', μ')` is a representation on `V`. -/
theorem isCompatiblePreLie_preLieSemidirectBilin_iff {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} :
    IsCompatiblePreLie (LinearMap.preLieSemidirectBilin mul₁ ρ μ)
      (LinearMap.preLieSemidirectBilin mul₂ ρ' μ') ↔
      IsCompatiblePreLie mul₁ mul₂ ∧ IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ' := by
  rw [isCompatiblePreLie_iff, LinearMap.isLeftSymmetric_preLieSemidirectBilin_iff,
    LinearMap.isLeftSymmetric_preLieSemidirectBilin_iff]
  refine ⟨fun ⟨⟨hm₁, hr₁⟩, ⟨hm₂, hr₂⟩, hcompat⟩ ↦
      ⟨⟨hm₁, hm₂, fun x y z ↦ ?_⟩, ⟨hr₁, hr₂, fun x y ↦ ?_, fun x y ↦ ?_⟩⟩,
    fun ⟨⟨hm₁, hm₂, hcompat⟩, ⟨hr₁, hr₂, hmix₁, hmix₂⟩⟩ ↦
      ⟨⟨hm₁, hr₁⟩, ⟨hm₂, hr₂⟩, fun p q r ↦ ?_⟩⟩
  · have h₁ := congrArg Prod.fst (hcompat (x, 0) (y, 0) (z, 0))
    simpa only [LinearMap.preLieSemidirectBilin_apply, Prod.fst_add, Prod.fst_sub,
      Prod.fst_zero] using h₁
  · ext w
    have hw := congrArg Prod.snd (hcompat (x, 0) (y, 0) (0, w))
    simp only [LinearMap.preLieSemidirectBilin_apply, Prod.snd_add, Prod.snd_sub, Prod.snd_zero,
      map_zero, add_zero, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply] at hw ⊢
    exact eq_of_sub_eq_zero (by rw [← hw]; abel)
  · ext v
    have hv := congrArg Prod.snd (hcompat (0, v) (x, 0) (y, 0))
    simp only [LinearMap.preLieSemidirectBilin_apply, Prod.snd_add, Prod.snd_sub, Prod.snd_zero,
      map_zero, LinearMap.zero_apply, add_zero, zero_add, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply] at hv ⊢
    apply eq_of_sub_eq_zero
    rw [← neg_zero, ← hv]; abel
  · ext
    · simpa only [LinearMap.preLieSemidirectBilin_apply, Prod.fst_add, Prod.fst_sub,
        Prod.fst_zero] using hcompat p.1 q.1 r.1
    · have h1 := DFunLike.congr_fun (hmix₁ p.1 q.1) r.2
      have h2 := DFunLike.congr_fun (hmix₂ p.1 r.1) q.2
      have h3 := DFunLike.congr_fun (hmix₂ q.1 r.1) p.2
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.comp_apply] at h1 h2 h3
      simp only [LinearMap.preLieSemidirectBilin_apply, Prod.snd_add, Prod.snd_sub,
        Prod.snd_zero, map_add]
      have h1' := sub_eq_zero.mpr h1
      have h2' := sub_eq_zero.mpr h2
      have h3' := sub_eq_zero.mpr h3
      have hcomb := congrArg₂ (· - ·) (congrArg₂ (· + ·) h1' h2') h3'
      rw [add_zero, sub_zero] at hcomb
      rw [← hcomb]
      apply eq_of_sub_eq_zero
      abel

/-- Semidirect product compatible pre-Lie algebra `g ⋉_{(ρ, μ, ρ', μ')} V` on `g × V`
associated to a compatible pre-Lie structure `(mul₁, mul₂)` and a representation
`(ρ, μ, ρ', μ')`. -/
def CompatiblePreLieSemidirect {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} (h : IsCompatiblePreLie mul₁ mul₂)
    (hrep : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ') :
    CompatiblePreLieAlgebra R (g × V) where
  mul₁ := LinearMap.preLieSemidirectBilin mul₁ ρ μ
  mul₂ := LinearMap.preLieSemidirectBilin mul₂ ρ' μ'
  isCompatiblePreLie := isCompatiblePreLie_preLieSemidirectBilin_iff.mpr ⟨h, hrep⟩

@[simp, grind =]
theorem compatiblePreLieSemidirect_mul₁ {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} (h : IsCompatiblePreLie mul₁ mul₂)
    (hrep : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ') :
    (CompatiblePreLieSemidirect h hrep).mul₁ = LinearMap.preLieSemidirectBilin mul₁ ρ μ := by
  unfold CompatiblePreLieSemidirect; rfl

@[simp, grind =]
theorem compatiblePreLieSemidirect_mul₂ {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} (h : IsCompatiblePreLie mul₁ mul₂)
    (hrep : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ') :
    (CompatiblePreLieSemidirect h hrep).mul₂ = LinearMap.preLieSemidirectBilin mul₂ ρ' μ' := by
  unfold CompatiblePreLieSemidirect; rfl

end CompatiblePreLieRep

/-! ### 3. Compatible Lie Algebras and the Sub-Adjacent Functor -/

section CompatibleLie
variable {R g V : Type*} [CommRing R] [AddCommGroup g] [Module R g] [AddCommGroup V] [Module R V]

/-- An `R`-bilinear map `b : g →ₗ[R] g →ₗ[R] g` is a Lie bracket if it is alternating and
satisfies the cyclic Jacobi identity. -/
def IsLieBracket (b : g →ₗ[R] g →ₗ[R] g) : Prop :=
  (∀ x : g, b x x = 0) ∧
    (∀ x y z : g, b x (b y z) + b y (b z x) + b z (b x y) = 0)

/-- Definitional unfolding of `IsLieBracket`. -/
theorem isLieBracket_def (b : g →ₗ[R] g →ₗ[R] g) :
    IsLieBracket b ↔
      (∀ x : g, b x x = 0) ∧
        (∀ x y z : g, b x (b y z) + b y (b z x) + b z (b x y) = 0) :=
  Iff.rfl

@[simp, grind =]
theorem isLieBracket_iff {b : g →ₗ[R] g →ₗ[R] g} :
    IsLieBracket b ↔
      (∀ x : g, b x x = 0) ∧
        (∀ x y z : g, b x (b y z) + b y (b z x) + b z (b x y) = 0) :=
  Iff.rfl

/-- The commutator bracket of any left-symmetric bilinear product is a Lie bracket. -/
theorem isLieBracket_commBracket {mul : g →ₗ[R] g →ₗ[R] g}
    (h : LinearMap.IsLeftSymmetric mul) : IsLieBracket (LinearMap.commBracket mul) :=
  ⟨fun x ↦ LinearMap.commBracket_self mul x, fun x y z ↦ h.isLieAdmissible x y z⟩

/-- Two `R`-bilinear maps `b₁, b₂ : g →ₗ[R] g →ₗ[R] g` form a compatible Lie algebra structure
on `g` if both are Lie brackets and satisfy the mixed cyclic Jacobi identity. -/
def IsCompatibleLie (b₁ b₂ : g →ₗ[R] g →ₗ[R] g) : Prop :=
  IsLieBracket b₁ ∧ IsLieBracket b₂ ∧
    ∀ x y z : g,
      b₁ (b₂ x y) z + b₁ (b₂ y z) x + b₁ (b₂ z x) y +
        b₂ (b₁ x y) z + b₂ (b₁ y z) x + b₂ (b₁ z x) y = 0

/-- Definitional unfolding of `IsCompatibleLie`. -/
theorem isCompatibleLie_def (b₁ b₂ : g →ₗ[R] g →ₗ[R] g) :
    IsCompatibleLie b₁ b₂ ↔
      IsLieBracket b₁ ∧ IsLieBracket b₂ ∧
        ∀ x y z : g,
          b₁ (b₂ x y) z + b₁ (b₂ y z) x + b₁ (b₂ z x) y +
            b₂ (b₁ x y) z + b₂ (b₁ y z) x + b₂ (b₁ z x) y = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isCompatibleLie_iff {b₁ b₂ : g →ₗ[R] g →ₗ[R] g} :
    IsCompatibleLie b₁ b₂ ↔
      IsLieBracket b₁ ∧ IsLieBracket b₂ ∧
        ∀ x y z : g,
          b₁ (b₂ x y) z + b₁ (b₂ y z) x + b₁ (b₂ z x) y +
            b₂ (b₁ x y) z + b₂ (b₁ y z) x + b₂ (b₁ z x) y = 0 :=
  Iff.rfl

end CompatibleLie

/-- Bundled compatible Lie algebra `(g, b₁, b₂)` over a commutative ring `R`. -/
@[ext]
structure CompatibleLieAlgebra (R g : Type*) [CommRing R] [AddCommGroup g] [Module R g] where
  /-- First Lie bracket `[·, ·]`. -/
  b₁ : g →ₗ[R] g →ₗ[R] g
  /-- Second Lie bracket `{·, ·}`. -/
  b₂ : g →ₗ[R] g →ₗ[R] g
  /-- Compatibility condition between `b₁` and `b₂`. -/
  isCompatibleLie : IsCompatibleLie b₁ b₂

section CompatibleLieRep
variable {R g V : Type*} [CommRing R] [AddCommGroup g] [Module R g] [AddCommGroup V] [Module R V]

/-- A pair `(ρ, μ)` of `R`-linear maps `g →ₗ[R] Module.End R V` is a representation of a
compatible Lie algebra `(b₁, b₂)` on `V` if `ρ` represents `(g, b₁)`, `μ` represents `(g, b₂)`,
and `ρ (b₂ x y) + μ (b₁ x y) = [ρ x, μ y] - [ρ y, μ x]` for all `x, y : g`. -/
def IsCompatibleLieRep (b₁ b₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ μ : g →ₗ[R] Module.End R V) : Prop :=
  (∀ x y : g, ρ (b₁ x y) = ρ x ∘ₗ ρ y - ρ y ∘ₗ ρ x) ∧
    (∀ x y : g, μ (b₂ x y) = μ x ∘ₗ μ y - μ y ∘ₗ μ x) ∧
    ∀ x y : g,
      ρ (b₂ x y) + μ (b₁ x y) =
        (ρ x ∘ₗ μ y - μ y ∘ₗ ρ x) - (ρ y ∘ₗ μ x - μ x ∘ₗ ρ y)

/-- Definitional unfolding of `IsCompatibleLieRep`. -/
theorem isCompatibleLieRep_def (b₁ b₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ μ : g →ₗ[R] Module.End R V) :
    IsCompatibleLieRep b₁ b₂ ρ μ ↔
      (∀ x y : g, ρ (b₁ x y) = ρ x ∘ₗ ρ y - ρ y ∘ₗ ρ x) ∧
        (∀ x y : g, μ (b₂ x y) = μ x ∘ₗ μ y - μ y ∘ₗ μ x) ∧
        ∀ x y : g,
          ρ (b₂ x y) + μ (b₁ x y) =
            (ρ x ∘ₗ μ y - μ y ∘ₗ ρ x) - (ρ y ∘ₗ μ x - μ x ∘ₗ ρ y) :=
  Iff.rfl

@[simp, grind =]
theorem isCompatibleLieRep_iff {b₁ b₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ : g →ₗ[R] Module.End R V} :
    IsCompatibleLieRep b₁ b₂ ρ μ ↔
      (∀ x y : g, ρ (b₁ x y) = ρ x ∘ₗ ρ y - ρ y ∘ₗ ρ x) ∧
        (∀ x y : g, μ (b₂ x y) = μ x ∘ₗ μ y - μ y ∘ₗ μ x) ∧
        ∀ x y : g,
          ρ (b₂ x y) + μ (b₁ x y) =
            (ρ x ∘ₗ μ y - μ y ∘ₗ ρ x) - (ρ y ∘ₗ μ x - μ x ∘ₗ ρ y) :=
  Iff.rfl

/-- **Sub-adjacent compatible Lie algebra**: the commutator brackets
`(LinearMap.commBracket mul₁, LinearMap.commBracket mul₂)` of a compatible pre-Lie structure
form a compatible Lie algebra. -/
theorem IsCompatiblePreLie.isCompatibleLie_commBracket {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (h : IsCompatiblePreLie mul₁ mul₂) :
    IsCompatibleLie (LinearMap.commBracket mul₁) (LinearMap.commBracket mul₂) := by
  refine ⟨isLieBracket_commBracket h.isLeftSymmetric_left,
    isLieBracket_commBracket h.isLeftSymmetric_right, fun x y z ↦ ?_⟩
  have h1 := h.compat_apply x y z
  have h2 := h.compat_apply y z x
  have h3 := h.compat_apply z x y
  simp only [LinearMap.commBracket_apply, LinearMap.sub_apply, map_sub]
  have hcomb := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
  rw [add_zero, add_zero] at hcomb
  rw [← hcomb]; abel

/-- Left multiplications `(mul₁, mul₂)` form a representation of the sub-adjacent compatible
Lie algebra `(LinearMap.commBracket mul₁, LinearMap.commBracket mul₂)` on `g`. -/
theorem IsCompatiblePreLie.isCompatibleLieRep_leftMul {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (h : IsCompatiblePreLie mul₁ mul₂) :
    IsCompatibleLieRep (LinearMap.commBracket mul₁) (LinearMap.commBracket mul₂) mul₁ mul₂ := by
  refine ⟨h.isLeftSymmetric_left.isLeftSymmetricRep_regular.map_commBracket,
    h.isLeftSymmetric_right.isLeftSymmetricRep_regular.map_commBracket, fun x y ↦ ?_⟩
  ext z
  have hc := h.compat_apply x y z
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.commBracket_apply, map_sub]
  exact eq_of_sub_eq_zero (by rw [← hc]; abel)

/-- **Sub-adjacent compatible Lie algebra and representation**: for any compatible pre-Lie
structure `(mul₁, mul₂)`, `(LinearMap.commBracket mul₁, LinearMap.commBracket mul₂)` is a
compatible Lie algebra and `(mul₁, mul₂)` is a representation of it on `g`. -/
theorem IsCompatiblePreLie.subAdjacentCompatibleLie {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (h : IsCompatiblePreLie mul₁ mul₂) :
    IsCompatibleLie (LinearMap.commBracket mul₁) (LinearMap.commBracket mul₂) ∧
      IsCompatibleLieRep (LinearMap.commBracket mul₁) (LinearMap.commBracket mul₂) mul₁ mul₂ :=
  ⟨h.isCompatibleLie_commBracket, h.isCompatibleLieRep_leftMul⟩

/-- Bundled sub-adjacent compatible Lie algebra `(g, [·, ·], {·, ·})` of a compatible pre-Lie
algebra. -/
def CompatiblePreLieAlgebra.subAdjacentCompatibleLieAlgebra (A : CompatiblePreLieAlgebra R g) :
    CompatibleLieAlgebra R g where
  b₁ := LinearMap.commBracket A.mul₁
  b₂ := LinearMap.commBracket A.mul₂
  isCompatibleLie := A.isCompatiblePreLie.isCompatibleLie_commBracket

/-- **Sub-adjacent compatible Lie representation**: if `(ρ, μ, ρ', μ')` is a representation of a
compatible pre-Lie structure `(mul₁, mul₂)` on `V`, then `(ρ - μ, ρ' - μ')` is a representation
of the sub-adjacent compatible Lie algebra
`(LinearMap.commBracket mul₁, LinearMap.commBracket mul₂)` on `V`. -/
theorem IsCompatiblePreLieRep.subAdjacentCompatibleLieRep
    {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} {ρ μ ρ' μ' : g →ₗ[R] Module.End R V}
    (hrep : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ') :
    IsCompatibleLieRep (LinearMap.commBracket mul₁) (LinearMap.commBracket mul₂)
      (ρ - μ) (ρ' - μ') := by
  refine ⟨hrep.isLeftSymmetricRep_left.sub_map_commBracket,
    hrep.isLeftSymmetricRep_right.sub_map_commBracket, fun x y ↦ ?_⟩
  have h1 := hrep.mixed_left x y
  have h2 := hrep.mixed_right x y
  have h3 := hrep.mixed_right y x
  simp only [LinearMap.sub_apply, LinearMap.commBracket_apply, map_sub,
    LinearMap.comp_sub, LinearMap.sub_comp]
  have h1' := sub_eq_zero.mpr h1
  have h2' := sub_eq_zero.mpr h2
  have h3' := sub_eq_zero.mpr h3
  have hcomb := congrArg₂ (· + ·) (congrArg₂ (· - ·) h1' h2') h3'
  rw [sub_zero, add_zero] at hcomb
  apply eq_of_sub_eq_zero
  rw [← hcomb]; abel

end CompatibleLieRep

/-! ### 4. Bidifferential Graded Lie Algebras and Maurer--Cartan Elements -/

section BidiffDGLie
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- A quadruple `(ℒ, bracket, d₁, d₂)` is a **bidifferential graded Lie algebra** of degree shift
`s : ℤ` if `(ℒ, s, bracket, d₁)` and `(ℒ, s, bracket, d₂)` are differential graded Lie algebras
and the two differentials anticommute: `d₁ (d₂ x) + d₂ (d₁ x) = 0` for all `x : L`. -/
class IsBidiffGradedLieAlgebra (ℒ : ℤ → Submodule R L) (s : ℤ)
    (bracket : L →ₗ[R] L →ₗ[R] L) (d₁ d₂ : L →ₗ[R] L) : Prop
    extends TauCeti.IsDGLieAlgebra ℒ s bracket d₁ where
  /-- Differential graded Lie algebra structure for the second differential `d₂`. -/
  toIsDGLieAlgebra₂ : TauCeti.IsDGLieAlgebra ℒ s bracket d₂
  /-- Anticommutativity `d₁ ∘ d₂ + d₂ ∘ d₁ = 0` of the two differentials. -/
  anticomm (x : L) : d₁ (d₂ x) + d₂ (d₁ x) = 0

/-- Definitional unfolding of `IsBidiffGradedLieAlgebra`. -/
theorem isBidiffGradedLieAlgebra_def (ℒ : ℤ → Submodule R L) (s : ℤ)
    (bracket : L →ₗ[R] L →ₗ[R] L) (d₁ d₂ : L →ₗ[R] L) :
    IsBidiffGradedLieAlgebra ℒ s bracket d₁ d₂ ↔
      TauCeti.IsDGLieAlgebra ℒ s bracket d₁ ∧ TauCeti.IsDGLieAlgebra ℒ s bracket d₂ ∧
        ∀ x : L, d₁ (d₂ x) + d₂ (d₁ x) = 0 :=
  ⟨fun h ↦ ⟨h.toIsDGLieAlgebra, h.toIsDGLieAlgebra₂, h.anticomm⟩,
    fun ⟨h₁, h₂, hac⟩ ↦
      { toIsDGLieAlgebra := h₁, toIsDGLieAlgebra₂ := h₂, anticomm := hac }⟩

@[simp, grind =]
theorem isBidiffGradedLieAlgebra_iff {ℒ : ℤ → Submodule R L} {s : ℤ}
    {bracket : L →ₗ[R] L →ₗ[R] L} {d₁ d₂ : L →ₗ[R] L} :
    IsBidiffGradedLieAlgebra ℒ s bracket d₁ d₂ ↔
      TauCeti.IsDGLieAlgebra ℒ s bracket d₁ ∧ TauCeti.IsDGLieAlgebra ℒ s bracket d₂ ∧
        ∀ x : L, d₁ (d₂ x) + d₂ (d₁ x) = 0 :=
  isBidiffGradedLieAlgebra_def ℒ s bracket d₁ d₂

/-- Any graded Lie algebra `(ℒ, s, bracket)` becomes a bidifferential graded Lie algebra with
`d₁ = 0` and `d₂ = 0`. -/
theorem isBidiffGradedLieAlgebra_zero {ℒ : ℤ → Submodule R L} {s : ℤ}
    {bracket : L →ₗ[R] L →ₗ[R] L} (hL : TauCeti.IsGradedLieAlgebra ℒ s bracket) :
    IsBidiffGradedLieAlgebra ℒ s bracket (0 : L →ₗ[R] L) (0 : L →ₗ[R] L) :=
  isBidiffGradedLieAlgebra_iff.mpr
    ⟨TauCeti.isDGLieAlgebra_zero hL, TauCeti.isDGLieAlgebra_zero hL, fun _ ↦ by simp⟩

/-- Symmetry of `IsBidiffGradedLieAlgebra` in its two differentials `d₁` and `d₂`. -/
theorem IsBidiffGradedLieAlgebra.symm {ℒ : ℤ → Submodule R L} {s : ℤ}
    {bracket : L →ₗ[R] L →ₗ[R] L} {d₁ d₂ : L →ₗ[R] L}
    (h : IsBidiffGradedLieAlgebra ℒ s bracket d₁ d₂) :
    IsBidiffGradedLieAlgebra ℒ s bracket d₂ d₁ :=
  isBidiffGradedLieAlgebra_iff.mpr ⟨h.toIsDGLieAlgebra₂, h.toIsDGLieAlgebra,
    fun x ↦ by rw [add_comm]; exact h.anticomm x⟩

/-- A pair `(p₁, p₂)` in `ℒ 1 × ℒ 1` is a **Maurer--Cartan element** of a bidifferential graded
Lie algebra `(ℒ, bracket, d₁, d₂)` if `2 • d₁ p₁ + bracket p₁ p₁ = 0`,
`2 • d₂ p₂ + bracket p₂ p₂ = 0`, and `d₁ p₂ + d₂ p₁ + bracket p₁ p₂ = 0`. -/
def IsBidiffMaurerCartan (ℒ : ℤ → Submodule R L) (bracket : L →ₗ[R] L →ₗ[R] L)
    (d₁ d₂ : L →ₗ[R] L) (p₁ p₂ : L) : Prop :=
  p₁ ∈ ℒ 1 ∧ p₂ ∈ ℒ 1 ∧
    (2 : ℕ) • d₁ p₁ + bracket p₁ p₁ = 0 ∧
    (2 : ℕ) • d₂ p₂ + bracket p₂ p₂ = 0 ∧
    d₁ p₂ + d₂ p₁ + bracket p₁ p₂ = 0

/-- Definitional unfolding of `IsBidiffMaurerCartan`. -/
theorem isBidiffMaurerCartan_def (ℒ : ℤ → Submodule R L) (bracket : L →ₗ[R] L →ₗ[R] L)
    (d₁ d₂ : L →ₗ[R] L) (p₁ p₂ : L) :
    IsBidiffMaurerCartan ℒ bracket d₁ d₂ p₁ p₂ ↔
      p₁ ∈ ℒ 1 ∧ p₂ ∈ ℒ 1 ∧
        (2 : ℕ) • d₁ p₁ + bracket p₁ p₁ = 0 ∧
        (2 : ℕ) • d₂ p₂ + bracket p₂ p₂ = 0 ∧
        d₁ p₂ + d₂ p₁ + bracket p₁ p₂ = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isBidiffMaurerCartan_iff {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L}
    {d₁ d₂ : L →ₗ[R] L} {p₁ p₂ : L} :
    IsBidiffMaurerCartan ℒ bracket d₁ d₂ p₁ p₂ ↔
      p₁ ∈ ℒ 1 ∧ p₂ ∈ ℒ 1 ∧
        (2 : ℕ) • d₁ p₁ + bracket p₁ p₁ = 0 ∧
        (2 : ℕ) • d₂ p₂ + bracket p₂ p₂ = 0 ∧
        d₁ p₂ + d₂ p₁ + bracket p₁ p₂ = 0 :=
  Iff.rfl

/-- The pair `(0, 0)` is a Maurer--Cartan element of every bidifferential graded Lie algebra. -/
theorem isBidiffMaurerCartan_zero (ℒ : ℤ → Submodule R L) (bracket : L →ₗ[R] L →ₗ[R] L)
    (d₁ d₂ : L →ₗ[R] L) : IsBidiffMaurerCartan ℒ bracket d₁ d₂ 0 0 := by
  simp

private lemma two_nsmul_add_eq_zero_iff_half (h2 : IsUnit (2 : R)) (u v : L) :
    (2 : ℕ) • u + v = 0 ↔ u + ((h2.unit⁻¹ : Rˣ) : R) • v = 0 := by
  have hinvL : ((h2.unit⁻¹ : Rˣ) : R) * (2 : R) = 1 :=
    (congrArg (((h2.unit⁻¹ : Rˣ) : R) * ·) h2.unit_spec.symm).trans
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
  have hinvR : (2 : R) * ((h2.unit⁻¹ : Rˣ) : R) = 1 :=
    (congrArg (· * ((h2.unit⁻¹ : Rˣ) : R)) h2.unit_spec.symm).trans
      (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (fun w : L ↦ ((h2.unit⁻¹ : Rˣ) : R) • w) h
    rw [smul_add, smul_zero, ← Nat.cast_smul_eq_nsmul R 2 u, Nat.cast_ofNat, smul_smul,
      hinvL, one_smul] at h'
    exact h'
  · have h' := congrArg (fun w : L ↦ (2 : R) • w) h
    rw [smul_add, smul_zero, smul_smul, hinvR, one_smul] at h'
    rwa [← Nat.cast_smul_eq_nsmul R 2 u, Nat.cast_ofNat]

/-- When `2` is invertible in `R` (`h2 : IsUnit (2 : R)`), `IsBidiffMaurerCartan` is equivalent
to the standard half-bracket Maurer--Cartan equations `d₁ p₁ + (h2.unit⁻¹ : Rˣ) • [p₁, p₁] = 0`,
`d₂ p₂ + (h2.unit⁻¹ : Rˣ) • [p₂, p₂] = 0`, and `d₁ p₂ + d₂ p₁ + [p₁, p₂] = 0`. -/
theorem isBidiffMaurerCartan_iff_half (h2 : IsUnit (2 : R))
    {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L}
    {d₁ d₂ : L →ₗ[R] L} {p₁ p₂ : L} :
    IsBidiffMaurerCartan ℒ bracket d₁ d₂ p₁ p₂ ↔
      p₁ ∈ ℒ 1 ∧ p₂ ∈ ℒ 1 ∧
        d₁ p₁ + ((h2.unit⁻¹ : Rˣ) : R) • bracket p₁ p₁ = 0 ∧
        d₂ p₂ + ((h2.unit⁻¹ : Rˣ) : R) • bracket p₂ p₂ = 0 ∧
        d₁ p₂ + d₂ p₁ + bracket p₁ p₂ = 0 := by
  simp only [isBidiffMaurerCartan_iff, two_nsmul_add_eq_zero_iff_half h2]

/-- For a degree-`0` graded Lie algebra, the sum `p₁ + p₂` of a bidifferential Maurer--Cartan
element `(p₁, p₂)` satisfies the Maurer--Cartan equation with respect to `d₁ + d₂`. -/
theorem IsBidiffMaurerCartan.add_isMaurerCartan {ℒ : ℤ → Submodule R L}
    {bracket : L →ₗ[R] L →ₗ[R] L} (hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket)
    {d₁ d₂ : L →ₗ[R] L} {p₁ p₂ : L} (h : IsBidiffMaurerCartan ℒ bracket d₁ d₂ p₁ p₂) :
    p₁ + p₂ ∈ ℒ 1 ∧
      (2 : ℕ) • (d₁ + d₂) (p₁ + p₂) + bracket (p₁ + p₂) (p₁ + p₂) = 0 := by
  rcases h with ⟨hp₁, hp₂, hmc₁, hmc₂, hmc₁₂⟩
  refine ⟨(ℒ 1).add_mem hp₁ hp₂, ?_⟩
  have hsymm : bracket p₂ p₁ = bracket p₁ p₂ := by
    have hsk := hL.skew hp₁ hp₂
    norm_num [Int.negOnePow] at hsk
    exact hsk
  simp only [LinearMap.add_apply, map_add, hsymm]
  calc
    (2 : ℕ) • (d₁ p₁ + d₂ p₁ + (d₁ p₂ + d₂ p₂)) +
        (bracket p₁ p₁ + bracket p₁ p₂ + (bracket p₁ p₂ + bracket p₂ p₂))
      = ((2 : ℕ) • d₁ p₁ + bracket p₁ p₁) + ((2 : ℕ) • d₂ p₂ + bracket p₂ p₂) +
          (2 : ℕ) • (d₁ p₂ + d₂ p₁ + bracket p₁ p₂) := by
        simp only [nsmul_add, two_nsmul]
        abel
    _ = 0 := by rw [hmc₁, hmc₂, hmc₁₂, nsmul_zero, add_zero, add_zero]

end BidiffDGLie

end Papers.arxiv_2302_07178
