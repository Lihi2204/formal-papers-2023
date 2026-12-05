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
public import Papers.arxiv_2302_07178.CompatiblePreLie

/-!
# Infinitesimal Deformations and Nijenhuis Operators on Compatible Pre-Lie Algebras

This module formalizes the theory of Nijenhuis operators, infinitesimal deformations, equivalence,
and triviality for compatible pre-Lie algebras over arbitrary commutative rings and infinite fields,
proving every result under standard Lean axioms:

1. **Nijenhuis operators on compatible pre-Lie algebras**: `IsPreLieNijenhuis`, `deform_nijenhuis`,
   `IsCompatibleNijenhuis`, the linear-pencil characterization
   `isCompatibleNijenhuis_iff_forall_linear_comb`, the deformed compatible pre-Lie structure and
   homomorphism property `IsCompatibleNijenhuis.deformedCompatiblePreLie` and
   `IsCompatibleNijenhuis.isCompatiblePreLieHom`, and bundled
   `CompatiblePreLieAlgebra.nijenhuisDeform`.
2. **Infinitesimal deformations and 2-cocycles**: `infinitesimalMul`, `IsInfinitesimalDeformation`,
   `IsCompatiblePreLieTwoCocycle`, `isInfinitesimalDeformation_iff_forall_linear_comb`,
   `IsInfinitesimalDeformation.isCompatiblePreLieTwoCocycle`, and the polynomial coefficient
   characterization `isInfinitesimalDeformation_iff_of_infinite` over any infinite field `𝕂`.
3. **Equivalence and triviality of infinitesimal deformations**: `IsEquivInfinitesimalDeformation`,
   `isEquivInfinitesimalDeformation_iff_of_infinite`, `IsCompatiblePreLieTwoCoboundary`,
   `IsEquivInfinitesimalDeformation.isCompatiblePreLieTwoCoboundary_sub`,
   `IsTrivialInfinitesimalDeformation`, `isTrivialInfinitesimalDeformation_iff_of_infinite`,
   `IsTrivialInfinitesimalDeformation.isCompatibleNijenhuis`, and
   `IsCompatibleNijenhuis.isTrivialInfinitesimalDeformation`, together with a concrete nontrivial
   Nijenhuis witness `isCompatibleNijenhuis_nonAssocLeftSymmMul` on `R × R`.

## Main declarations

- `Papers.arxiv_2302_07178.IsPreLieNijenhuis`,
  `Papers.arxiv_2302_07178.deform_nijenhuis`,
  `Papers.arxiv_2302_07178.IsCompatibleNijenhuis`,
  `Papers.arxiv_2302_07178.isCompatibleNijenhuis_iff_forall_linear_comb`,
  `Papers.arxiv_2302_07178.IsCompatibleNijenhuis.deformedCompatiblePreLie`,
  `Papers.arxiv_2302_07178.IsCompatibleNijenhuis.isCompatiblePreLieHom`,
  `Papers.arxiv_2302_07178.CompatiblePreLieAlgebra.nijenhuisDeform`,
  `Papers.arxiv_2302_07178.CompatiblePreLieAlgebra.nijenhuisHom`.
- `Papers.arxiv_2302_07178.infinitesimalMul`,
  `Papers.arxiv_2302_07178.IsInfinitesimalDeformation`,
  `Papers.arxiv_2302_07178.IsCompatiblePreLieTwoCocycle`,
  `Papers.arxiv_2302_07178.isInfinitesimalDeformation_iff_forall_linear_comb`,
  `Papers.arxiv_2302_07178.IsInfinitesimalDeformation.isCompatiblePreLieTwoCocycle`,
  `Papers.arxiv_2302_07178.isInfinitesimalDeformation_iff_of_infinite`.
- `Papers.arxiv_2302_07178.IsEquivInfinitesimalDeformation`,
  `Papers.arxiv_2302_07178.isEquivInfinitesimalDeformation_iff_of_infinite`,
  `Papers.arxiv_2302_07178.IsCompatiblePreLieTwoCoboundary`,
  `Papers.arxiv_2302_07178.IsEquivInfinitesimalDeformation.isCompatiblePreLieTwoCoboundary_sub`,
  `Papers.arxiv_2302_07178.IsTrivialInfinitesimalDeformation`,
  `Papers.arxiv_2302_07178.isTrivialInfinitesimalDeformation_iff_of_infinite`,
  `Papers.arxiv_2302_07178.IsTrivialInfinitesimalDeformation.isCompatibleNijenhuis`,
  `Papers.arxiv_2302_07178.IsCompatibleNijenhuis.isTrivialInfinitesimalDeformation`,
  `Papers.arxiv_2302_07178.isCompatibleNijenhuis_nonAssocLeftSymmMul`.

## Source correspondence

- `main.tex`, Section 3.2:
  - Infinitesimal deformation of a compatible pre-Lie algebra: `infinitesimalMul`,
    `IsInfinitesimalDeformation`, `isInfinitesimalDeformation_iff_forall_linear_comb`.
  - Deformation equations (`\eqref{deformation-1}`, `\eqref{deformation-2}`) and 2-cocycle
    property: `IsCompatiblePreLieTwoCocycle`, `isInfinitesimalDeformation_iff_of_infinite`,
    `IsInfinitesimalDeformation.isCompatiblePreLieTwoCocycle`.
  - Equivalent infinitesimal deformations
    (`\eqref{equi-deformation-1}`--`\eqref{equi-deformation-6}`) and cohomology class invariance:
    `IsEquivInfinitesimalDeformation`, `isEquivInfinitesimalDeformation_iff_of_infinite`,
    `IsCompatiblePreLieTwoCoboundary`,
    `IsEquivInfinitesimalDeformation.isCompatiblePreLieTwoCoboundary_sub`.
  - Nijenhuis operator on a pre-Lie algebra: `IsPreLieNijenhuis`,
    `deform_nijenhuis`.
  - Nijenhuis operator on a compatible pre-Lie algebra: `IsCompatibleNijenhuis`,
    `isCompatibleNijenhuis_iff_forall_linear_comb`,
    `IsCompatibleNijenhuis.deformedCompatiblePreLie`, `IsCompatibleNijenhuis.isCompatiblePreLieHom`.
  - Trivial infinitesimal deformations
    (`\eqref{trivial-deformation-1}`--`\eqref{trivial-deformation-4}`,
    `\eqref{trivial-deformation-generate-1}`, `\eqref{trivial-deformation-generate-2}`):
    `IsTrivialInfinitesimalDeformation`, `isTrivialInfinitesimalDeformation_iff_of_infinite`,
    `IsTrivialInfinitesimalDeformation.isCompatibleNijenhuis`,
    `IsCompatibleNijenhuis.isTrivialInfinitesimalDeformation`.
-/

public section

namespace Papers.arxiv_2302_07178

/-! ### 1. Nijenhuis Operators on Compatible Pre-Lie Algebras -/

section Nijenhuis
variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

/-- An `R`-linear endomorphism `N : Module.End R g` is a Nijenhuis operator on `(g, mul)` if
`mul (N x) (N y) = N (mul (N x) y + mul x (N y) - N (mul x y))` for all `x, y : g`. -/
def IsPreLieNijenhuis (mul : g →ₗ[R] g →ₗ[R] g) (N : Module.End R g) : Prop :=
  LinearMap.IsBilinNijenhuis mul N

/-- Definitional unfolding of `IsPreLieNijenhuis`. -/
theorem isPreLieNijenhuis_def (mul : g →ₗ[R] g →ₗ[R] g) (N : Module.End R g) :
    IsPreLieNijenhuis mul N ↔ LinearMap.IsBilinNijenhuis mul N :=
  Iff.rfl

@[simp, grind =]
theorem isPreLieNijenhuis_iff {mul : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g} :
    IsPreLieNijenhuis mul N ↔ LinearMap.IsBilinNijenhuis mul N :=
  Iff.rfl

/-- If `N` is a Nijenhuis operator on a pre-Lie algebra `(g, mul)`, then the deformed product
`LinearMap.nijenhuisBilin mul N` is left-symmetric and `N` is a pre-Lie homomorphism from
`(g, LinearMap.nijenhuisBilin mul N)` to `(g, mul)`. -/
theorem deform_nijenhuis {mul : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g}
    (hmul : LinearMap.IsLeftSymmetric mul) (hN : IsPreLieNijenhuis mul N) :
    LinearMap.IsLeftSymmetric (LinearMap.nijenhuisBilin mul N) ∧
      ∀ x y : g, N (LinearMap.nijenhuisBilin mul N x y) = mul (N x) (N y) :=
  ⟨(isPreLieNijenhuis_iff.mp hN).isLeftSymmetric_nijenhuisBilin hmul,
    (isPreLieNijenhuis_iff.mp hN).map_nijenhuisBilin⟩

/-- An `R`-linear endomorphism `N : Module.End R g` is a Nijenhuis operator on a compatible
pre-Lie algebra `(g, mul₁, mul₂)` if `N` is a Nijenhuis operator for both `mul₁` and `mul₂`. -/
def IsCompatibleNijenhuis (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g) (N : Module.End R g) : Prop :=
  LinearMap.IsBilinNijenhuis mul₁ N ∧ LinearMap.IsBilinNijenhuis mul₂ N

/-- Definitional unfolding of `IsCompatibleNijenhuis`. -/
theorem isCompatibleNijenhuis_def (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g) (N : Module.End R g) :
    IsCompatibleNijenhuis mul₁ mul₂ N ↔
      LinearMap.IsBilinNijenhuis mul₁ N ∧ LinearMap.IsBilinNijenhuis mul₂ N :=
  Iff.rfl

@[simp, grind =]
theorem isCompatibleNijenhuis_iff {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g} :
    IsCompatibleNijenhuis mul₁ mul₂ N ↔
      LinearMap.IsBilinNijenhuis mul₁ N ∧ LinearMap.IsBilinNijenhuis mul₂ N :=
  Iff.rfl

/-- First Nijenhuis condition in `IsCompatibleNijenhuis`. -/
theorem IsCompatibleNijenhuis.left {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g}
    (hN : IsCompatibleNijenhuis mul₁ mul₂ N) : LinearMap.IsBilinNijenhuis mul₁ N :=
  hN.1

/-- Second Nijenhuis condition in `IsCompatibleNijenhuis`. -/
theorem IsCompatibleNijenhuis.right {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g}
    (hN : IsCompatibleNijenhuis mul₁ mul₂ N) : LinearMap.IsBilinNijenhuis mul₂ N :=
  hN.2

/-- Symmetry of `IsCompatibleNijenhuis` in the two multiplications. -/
theorem IsCompatibleNijenhuis.symm {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g}
    (hN : IsCompatibleNijenhuis mul₁ mul₂ N) : IsCompatibleNijenhuis mul₂ mul₁ N :=
  ⟨hN.right, hN.left⟩

/-- **Linear-pencil characterization of compatible Nijenhuis operators**: `N` is a Nijenhuis
operator on `(mul₁, mul₂)` if and only if `N` is a Nijenhuis operator for every `R`-linear
combination `k₁ • mul₁ + k₂ • mul₂`. -/
theorem isCompatibleNijenhuis_iff_forall_linear_comb {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {N : Module.End R g} :
    IsCompatibleNijenhuis mul₁ mul₂ N ↔
      ∀ k₁ k₂ : R, LinearMap.IsBilinNijenhuis (k₁ • mul₁ + k₂ • mul₂) N :=
  LinearMap.isBilinNijenhuis_forall_linear_comb_iff.symm

/-- **Deformed compatible pre-Lie structure**: if `(mul₁, mul₂)` is a compatible pre-Lie pair
and `N` is a compatible Nijenhuis operator, then
`(LinearMap.nijenhuisBilin mul₁ N, LinearMap.nijenhuisBilin mul₂ N)` is a compatible pre-Lie
structure. -/
theorem IsCompatibleNijenhuis.deformedCompatiblePreLie {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {N : Module.End R g} (h : IsCompatiblePreLie mul₁ mul₂)
    (hN : IsCompatibleNijenhuis mul₁ mul₂ N) :
    IsCompatiblePreLie (LinearMap.nijenhuisBilin mul₁ N) (LinearMap.nijenhuisBilin mul₂ N) := by
  refine isCompatiblePreLie_iff_forall_linear_comb.mpr
    ⟨hN.left.isLeftSymmetric_nijenhuisBilin h.isLeftSymmetric_left,
      hN.right.isLeftSymmetric_nijenhuisBilin h.isLeftSymmetric_right, fun k₁ k₂ ↦ ?_⟩
  have hlin : k₁ • LinearMap.nijenhuisBilin mul₁ N + k₂ • LinearMap.nijenhuisBilin mul₂ N =
      LinearMap.nijenhuisBilin (k₁ • mul₁ + k₂ • mul₂) N := by
    rw [LinearMap.nijenhuisBilin_add_left, LinearMap.nijenhuisBilin_smul_left,
      LinearMap.nijenhuisBilin_smul_left]
  rw [hlin]
  exact ((isCompatibleNijenhuis_iff_forall_linear_comb.mp hN) k₁ k₂).isLeftSymmetric_nijenhuisBilin
    (h.isLeftSymmetric_smul_add_smul k₁ k₂)

/-- **Homomorphism property of compatible Nijenhuis operators**: if `N` is a compatible Nijenhuis
operator for `(mul₁, mul₂)`, then `N` is a compatible pre-Lie homomorphism from
`(LinearMap.nijenhuisBilin mul₁ N, LinearMap.nijenhuisBilin mul₂ N)` to `(mul₁, mul₂)`. -/
theorem IsCompatibleNijenhuis.isCompatiblePreLieHom {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {N : Module.End R g} (hN : IsCompatibleNijenhuis mul₁ mul₂ N) :
    IsCompatiblePreLieHom (LinearMap.nijenhuisBilin mul₁ N) (LinearMap.nijenhuisBilin mul₂ N)
      mul₁ mul₂ N :=
  isCompatiblePreLieHom_iff.mpr ⟨hN.left.map_nijenhuisBilin, hN.right.map_nijenhuisBilin⟩

/-- Bundled Nijenhuis-deformed compatible pre-Lie algebra associated to a compatible Nijenhuis
operator `N`. -/
def CompatiblePreLieAlgebra.nijenhuisDeform (A : CompatiblePreLieAlgebra R g)
    {N : Module.End R g} (hN : IsCompatibleNijenhuis A.mul₁ A.mul₂ N) :
    CompatiblePreLieAlgebra R g where
  mul₁ := LinearMap.nijenhuisBilin A.mul₁ N
  mul₂ := LinearMap.nijenhuisBilin A.mul₂ N
  isCompatiblePreLie := hN.deformedCompatiblePreLie A.isCompatiblePreLie

/-- Bundled compatible pre-Lie homomorphism `A.nijenhuisDeform hN → A` induced by `N`. -/
def CompatiblePreLieAlgebra.nijenhuisHom (A : CompatiblePreLieAlgebra R g)
    {N : Module.End R g} (hN : IsCompatibleNijenhuis A.mul₁ A.mul₂ N) :
    CompatiblePreLieHom (A.nijenhuisDeform hN) A where
  toLinearMap := N
  map_mul₁' := hN.left.map_nijenhuisBilin
  map_mul₂' := hN.right.map_nijenhuisBilin

end Nijenhuis

/-! ### 2. Infinitesimal Deformations and 2-Cocycles -/

section InfinitesimalDeformation
variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

/-- Infinitesimal deformation `mul + t • ω` of an `R`-bilinear multiplication `mul` along `ω` at
parameter `t : R`. -/
@[expose] def infinitesimalMul (mul ω : g →ₗ[R] g →ₗ[R] g) (t : R) : g →ₗ[R] g →ₗ[R] g :=
  mul + t • ω

/-- Definitional unfolding of `infinitesimalMul`. -/
theorem infinitesimalMul_def (mul ω : g →ₗ[R] g →ₗ[R] g) (t : R) :
    infinitesimalMul mul ω t = mul + t • ω :=
  rfl

@[simp, grind =]
theorem infinitesimalMul_apply (mul ω : g →ₗ[R] g →ₗ[R] g) (t : R) (x y : g) :
    infinitesimalMul mul ω t x y = mul x y + t • ω x y :=
  rfl

@[simp]
theorem infinitesimalMul_zero_right (mul : g →ₗ[R] g →ₗ[R] g) (t : R) :
    infinitesimalMul mul 0 t = mul := by
  ext x y; simp

@[simp]
theorem infinitesimalMul_zero_param (mul ω : g →ₗ[R] g →ₗ[R] g) :
    infinitesimalMul mul ω 0 = mul := by
  ext x y; simp

/-- A pair `(ω₁, ω₂)` of `R`-bilinear maps generates an **infinitesimal deformation** of
`(mul₁, mul₂)` if `(infinitesimalMul mul₁ ω₁ t, infinitesimalMul mul₂ ω₂ t)` is a compatible
pre-Lie structure for every `t : R`. -/
def IsInfinitesimalDeformation (mul₁ mul₂ ω₁ ω₂ : g →ₗ[R] g →ₗ[R] g) : Prop :=
  ∀ t : R, IsCompatiblePreLie (infinitesimalMul mul₁ ω₁ t) (infinitesimalMul mul₂ ω₂ t)

/-- Definitional unfolding of `IsInfinitesimalDeformation`. -/
theorem isInfinitesimalDeformation_def (mul₁ mul₂ ω₁ ω₂ : g →ₗ[R] g →ₗ[R] g) :
    IsInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂ ↔
      ∀ t : R, IsCompatiblePreLie (infinitesimalMul mul₁ ω₁ t) (infinitesimalMul mul₂ ω₂ t) :=
  Iff.rfl

@[simp, grind =]
theorem isInfinitesimalDeformation_iff {mul₁ mul₂ ω₁ ω₂ : g →ₗ[R] g →ₗ[R] g} :
    IsInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂ ↔
      ∀ t : R, IsCompatiblePreLie (infinitesimalMul mul₁ ω₁ t) (infinitesimalMul mul₂ ω₂ t) :=
  Iff.rfl

/-- Evaluating an infinitesimal deformation at `t = 0` recovers `IsCompatiblePreLie mul₁ mul₂`. -/
theorem IsInfinitesimalDeformation.isCompatiblePreLie_base
    {mul₁ mul₂ ω₁ ω₂ : g →ₗ[R] g →ₗ[R] g}
    (h : IsInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂) :
    IsCompatiblePreLie mul₁ mul₂ := by
  simpa only [infinitesimalMul_zero_param] using h 0

/-- Linear-pencil characterization of infinitesimal deformations: `(ω₁, ω₂)` generates an
infinitesimal deformation of `(mul₁, mul₂)` if and only if for every `t, k₁, k₂ : R`,
`infinitesimalMul mul₁ ω₁ t`, `infinitesimalMul mul₂ ω₂ t`, and
`infinitesimalMul (k₁ • mul₁ + k₂ • mul₂) (k₁ • ω₁ + k₂ • ω₂) t` are left-symmetric. -/
theorem isInfinitesimalDeformation_iff_forall_linear_comb
    {mul₁ mul₂ ω₁ ω₂ : g →ₗ[R] g →ₗ[R] g} :
    IsInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂ ↔
      (∀ t : R, LinearMap.IsLeftSymmetric (infinitesimalMul mul₁ ω₁ t)) ∧
        (∀ t : R, LinearMap.IsLeftSymmetric (infinitesimalMul mul₂ ω₂ t)) ∧
        ∀ k₁ k₂ t : R,
          LinearMap.IsLeftSymmetric
            (infinitesimalMul (k₁ • mul₁ + k₂ • mul₂) (k₁ • ω₁ + k₂ • ω₂) t) := by
  rw [isInfinitesimalDeformation_iff]
  simp only [isCompatiblePreLie_iff_forall_linear_comb]
  have hlin (k₁ k₂ t : R) :
      k₁ • infinitesimalMul mul₁ ω₁ t + k₂ • infinitesimalMul mul₂ ω₂ t =
        infinitesimalMul (k₁ • mul₁ + k₂ • mul₂) (k₁ • ω₁ + k₂ • ω₂) t := by
    ext x y
    simp only [infinitesimalMul_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_add,
      smul_smul, mul_comm k₂ t, mul_comm k₁ t]
    abel
  simp only [hlin]
  exact ⟨fun h ↦ ⟨fun t ↦ (h t).1, fun t ↦ (h t).2.1, fun k₁ k₂ t ↦ (h t).2.2 k₁ k₂⟩,
    fun ⟨h₁, h₂, h₃⟩ t ↦ ⟨h₁ t, h₂ t, fun k₁ k₂ ↦ h₃ k₁ k₂ t⟩⟩

/-- **2-cocycle condition** `δ(ω₁, ω₂) = 0` for a compatible pre-Lie structure `(mul₁, mul₂)`:
`[π₁, ω₁]^{MN} = 0`, `[π₂, ω₂]^{MN} = 0`, and `[π₁, ω₂]^{MN} + [π₂, ω₁]^{MN} = 0`. -/
def IsCompatiblePreLieTwoCocycle (mul₁ mul₂ ω₁ ω₂ : g →ₗ[R] g →ₗ[R] g) : Prop :=
  (∀ x y z : g,
    mul₁ (ω₁ x y) z + ω₁ (mul₁ x y) z - mul₁ x (ω₁ y z) - ω₁ x (mul₁ y z) -
      mul₁ (ω₁ y x) z - ω₁ (mul₁ y x) z + mul₁ y (ω₁ x z) + ω₁ y (mul₁ x z) = 0) ∧
  (∀ x y z : g,
    mul₂ (ω₂ x y) z + ω₂ (mul₂ x y) z - mul₂ x (ω₂ y z) - ω₂ x (mul₂ y z) -
      mul₂ (ω₂ y x) z - ω₂ (mul₂ y x) z + mul₂ y (ω₂ x z) + ω₂ y (mul₂ x z) = 0) ∧
  (∀ x y z : g,
    (mul₁ (ω₂ x y) z + ω₂ (mul₁ x y) z - mul₁ x (ω₂ y z) - ω₂ x (mul₁ y z) -
      mul₁ (ω₂ y x) z - ω₂ (mul₁ y x) z + mul₁ y (ω₂ x z) + ω₂ y (mul₁ x z)) +
    (mul₂ (ω₁ x y) z + ω₁ (mul₂ x y) z - mul₂ x (ω₁ y z) - ω₁ x (mul₂ y z) -
      mul₂ (ω₁ y x) z - ω₁ (mul₂ y x) z + mul₂ y (ω₁ x z) + ω₁ y (mul₂ x z)) = 0)

/-- Definitional unfolding of `IsCompatiblePreLieTwoCocycle`. -/
theorem isCompatiblePreLieTwoCocycle_def (mul₁ mul₂ ω₁ ω₂ : g →ₗ[R] g →ₗ[R] g) :
    IsCompatiblePreLieTwoCocycle mul₁ mul₂ ω₁ ω₂ ↔
      (∀ x y z : g,
        mul₁ (ω₁ x y) z + ω₁ (mul₁ x y) z - mul₁ x (ω₁ y z) - ω₁ x (mul₁ y z) -
          mul₁ (ω₁ y x) z - ω₁ (mul₁ y x) z + mul₁ y (ω₁ x z) + ω₁ y (mul₁ x z) = 0) ∧
      (∀ x y z : g,
        mul₂ (ω₂ x y) z + ω₂ (mul₂ x y) z - mul₂ x (ω₂ y z) - ω₂ x (mul₂ y z) -
          mul₂ (ω₂ y x) z - ω₂ (mul₂ y x) z + mul₂ y (ω₂ x z) + ω₂ y (mul₂ x z) = 0) ∧
      (∀ x y z : g,
        (mul₁ (ω₂ x y) z + ω₂ (mul₁ x y) z - mul₁ x (ω₂ y z) - ω₂ x (mul₁ y z) -
          mul₁ (ω₂ y x) z - ω₂ (mul₁ y x) z + mul₁ y (ω₂ x z) + ω₂ y (mul₁ x z)) +
        (mul₂ (ω₁ x y) z + ω₁ (mul₂ x y) z - mul₂ x (ω₁ y z) - ω₁ x (mul₂ y z) -
          mul₂ (ω₁ y x) z - ω₁ (mul₂ y x) z + mul₂ y (ω₁ x z) + ω₁ y (mul₂ x z)) = 0) :=
  Iff.rfl

@[simp, grind =]
theorem isCompatiblePreLieTwoCocycle_iff {mul₁ mul₂ ω₁ ω₂ : g →ₗ[R] g →ₗ[R] g} :
    IsCompatiblePreLieTwoCocycle mul₁ mul₂ ω₁ ω₂ ↔
      (∀ x y z : g,
        mul₁ (ω₁ x y) z + ω₁ (mul₁ x y) z - mul₁ x (ω₁ y z) - ω₁ x (mul₁ y z) -
          mul₁ (ω₁ y x) z - ω₁ (mul₁ y x) z + mul₁ y (ω₁ x z) + ω₁ y (mul₁ x z) = 0) ∧
      (∀ x y z : g,
        mul₂ (ω₂ x y) z + ω₂ (mul₂ x y) z - mul₂ x (ω₂ y z) - ω₂ x (mul₂ y z) -
          mul₂ (ω₂ y x) z - ω₂ (mul₂ y x) z + mul₂ y (ω₂ x z) + ω₂ y (mul₂ x z) = 0) ∧
      (∀ x y z : g,
        (mul₁ (ω₂ x y) z + ω₂ (mul₁ x y) z - mul₁ x (ω₂ y z) - ω₂ x (mul₁ y z) -
          mul₁ (ω₂ y x) z - ω₂ (mul₁ y x) z + mul₁ y (ω₂ x z) + ω₂ y (mul₁ x z)) +
        (mul₂ (ω₁ x y) z + ω₁ (mul₂ x y) z - mul₂ x (ω₁ y z) - ω₁ x (mul₂ y z) -
          mul₂ (ω₁ y x) z - ω₁ (mul₂ y x) z + mul₂ y (ω₁ x z) + ω₁ y (mul₂ x z)) = 0) :=
  Iff.rfl

end InfinitesimalDeformation

section PolynomialExtraction
variable {𝕂 M : Type*} [Field 𝕂] [Infinite 𝕂] [AddCommGroup M] [Module 𝕂 M]

private lemma cubic_eq_zero_coeffs {c₀ c₁ c₂ c₃ : M}
    (h : ∀ t : 𝕂, c₀ + t • c₁ + (t * t) • c₂ + (t * t * t) • c₃ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  classical
  have hc0 : c₀ = 0 := by
    have h0 := h 0
    simpa only [zero_mul, zero_smul, add_zero] using h0
  have h1 (t : 𝕂) (ht : t ≠ 0) : c₁ + t • c₂ + (t * t) • c₃ = 0 := by
    have ht0 := h t
    rw [hc0, zero_add] at ht0
    have hinv := congrArg (fun u : M ↦ t⁻¹ • u) ht0
    simp only [smul_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ ht, one_mul, one_smul,
      smul_zero] at hinv
    exact hinv
  obtain ⟨t₁, ht₁_mem⟩ := Infinite.exists_notMem_finset ({0} : Finset 𝕂)
  have ht₁ : t₁ ≠ 0 := by simpa only [Finset.mem_singleton] using ht₁_mem
  obtain ⟨t₂, ht₂_mem⟩ := Infinite.exists_notMem_finset ({0, t₁} : Finset 𝕂)
  have ht₂0 : t₂ ≠ 0 := fun h0 ↦ ht₂_mem (by simp [h0])
  have ht₂₁ : t₂ ≠ t₁ := fun h12 ↦ ht₂_mem (by simp [h12])
  obtain ⟨t₃, ht₃_mem⟩ := Infinite.exists_notMem_finset ({0, t₁, t₂} : Finset 𝕂)
  have ht₃0 : t₃ ≠ 0 := fun h0 ↦ ht₃_mem (by simp [h0])
  have ht₃₁ : t₃ ≠ t₁ := fun h13 ↦ ht₃_mem (by simp [h13])
  have ht₃₂ : t₃ ≠ t₂ := fun h23 ↦ ht₃_mem (by simp [h23])
  have h2 (s : 𝕂) (hs : s ≠ t₁) (hs0 : s ≠ 0) : c₂ + (s + t₁) • c₃ = 0 := by
    have hsub := congrArg₂ (· - ·) (h1 s hs0) (h1 t₁ ht₁)
    rw [sub_zero] at hsub
    have hlin : (c₁ + s • c₂ + (s * s) • c₃) - (c₁ + t₁ • c₂ + (t₁ * t₁) • c₃) =
        (s - t₁) • (c₂ + (s + t₁) • c₃) := by
      have hsq : s * s - t₁ * t₁ = (s - t₁) * (s + t₁) := by ring
      rw [smul_add, smul_smul, ← hsq, sub_smul, sub_smul]
      abel
    rw [hlin] at hsub
    have hinv := congrArg (fun u : M ↦ (s - t₁)⁻¹ • u) hsub
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hs), one_smul, smul_zero] at hinv
  have h32 := h2 t₂ ht₂₁ ht₂0
  have h33 := h2 t₃ ht₃₁ ht₃0
  have hc3 : c₃ = 0 := by
    have hsub := congrArg₂ (· - ·) h33 h32
    rw [sub_zero] at hsub
    have hlin : (c₂ + (t₃ + t₁) • c₃) - (c₂ + (t₂ + t₁) • c₃) = (t₃ - t₂) • c₃ := by
      have hd : t₃ + t₁ - (t₂ + t₁) = t₃ - t₂ := by ring
      have hdiff : (c₂ + (t₃ + t₁) • c₃) - (c₂ + (t₂ + t₁) • c₃) =
          ((t₃ + t₁) - (t₂ + t₁)) • c₃ := by
        rw [sub_smul]; abel
      rw [hdiff, hd]
    rw [hlin] at hsub
    have hinv := congrArg (fun u : M ↦ (t₃ - t₂)⁻¹ • u) hsub
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ht₃₂), one_smul, smul_zero] at hinv
  have hc2 : c₂ = 0 := by
    simpa only [hc3, smul_zero, add_zero] using h32
  have hc1 : c₁ = 0 := by
    simpa only [hc2, hc3, smul_zero, add_zero] using h1 t₁ ht₁
  exact ⟨hc0, hc1, hc2, hc3⟩

private lemma quadratic_eq_zero_coeffs {c₀ c₁ c₂ : M}
    (h : ∀ t : 𝕂, c₀ + t • c₁ + (t * t) • c₂ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have h' : ∀ t : 𝕂, c₀ + t • c₁ + (t * t) • c₂ + (t * t * t) • (0 : M) = 0 := fun t ↦ by
    simpa only [smul_zero, add_zero] using h t
  obtain ⟨hc0, hc1, hc2, _⟩ := cubic_eq_zero_coeffs h'
  exact ⟨hc0, hc1, hc2⟩

end PolynomialExtraction

section InfinitesimalDeformationInfinite
variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

private lemma expand_leftSymmetric_infinitesimalMul (mul ω : g →ₗ[R] g →ₗ[R] g)
    (t : R) (x y z : g) :
    LinearMap.mulAssociator (infinitesimalMul mul ω t) x y z -
        LinearMap.mulAssociator (infinitesimalMul mul ω t) y x z =
      (LinearMap.mulAssociator mul x y z - LinearMap.mulAssociator mul y x z) +
        t • (mul (ω x y) z + ω (mul x y) z - mul x (ω y z) - ω x (mul y z) -
          mul (ω y x) z - ω (mul y x) z + mul y (ω x z) + ω y (mul x z)) +
        (t * t) • (LinearMap.mulAssociator ω x y z - LinearMap.mulAssociator ω y x z) := by
  simp only [LinearMap.mulAssociator_apply, infinitesimalMul_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_sub, smul_smul]
  abel

private lemma expand_compat_infinitesimalMul (mul₁ mul₂ ω₁ ω₂ : g →ₗ[R] g →ₗ[R] g)
    (t : R) (x y z : g) :
    (infinitesimalMul mul₁ ω₁ t (infinitesimalMul mul₂ ω₂ t x y) z +
      infinitesimalMul mul₂ ω₂ t (infinitesimalMul mul₁ ω₁ t x y) z -
      infinitesimalMul mul₁ ω₁ t x (infinitesimalMul mul₂ ω₂ t y z) -
      infinitesimalMul mul₂ ω₂ t x (infinitesimalMul mul₁ ω₁ t y z) -
      infinitesimalMul mul₁ ω₁ t (infinitesimalMul mul₂ ω₂ t y x) z -
      infinitesimalMul mul₂ ω₂ t (infinitesimalMul mul₁ ω₁ t y x) z +
      infinitesimalMul mul₁ ω₁ t y (infinitesimalMul mul₂ ω₂ t x z) +
      infinitesimalMul mul₂ ω₂ t y (infinitesimalMul mul₁ ω₁ t x z)) =
    (mul₁ (mul₂ x y) z + mul₂ (mul₁ x y) z - mul₁ x (mul₂ y z) - mul₂ x (mul₁ y z) -
      mul₁ (mul₂ y x) z - mul₂ (mul₁ y x) z + mul₁ y (mul₂ x z) + mul₂ y (mul₁ x z)) +
    t • ((mul₁ (ω₂ x y) z + ω₂ (mul₁ x y) z - mul₁ x (ω₂ y z) - ω₂ x (mul₁ y z) -
        mul₁ (ω₂ y x) z - ω₂ (mul₁ y x) z + mul₁ y (ω₂ x z) + ω₂ y (mul₁ x z)) +
      (mul₂ (ω₁ x y) z + ω₁ (mul₂ x y) z - mul₂ x (ω₁ y z) - ω₁ x (mul₂ y z) -
        mul₂ (ω₁ y x) z - ω₁ (mul₂ y x) z + mul₂ y (ω₁ x z) + ω₁ y (mul₂ x z))) +
    (t * t) • (ω₁ (ω₂ x y) z + ω₂ (ω₁ x y) z - ω₁ x (ω₂ y z) - ω₂ x (ω₁ y z) -
      ω₁ (ω₂ y x) z - ω₂ (ω₁ y x) z + ω₁ y (ω₂ x z) + ω₂ y (ω₁ x z)) := by
  simp only [infinitesimalMul_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_add, smul_sub, smul_smul]
  abel

/-- **Infinitesimal deformation characterization over an infinite field**: `(ω₁, ω₂)` generates an
infinitesimal deformation of `(mul₁, mul₂)` over an infinite field `𝕂` if and only if
`(mul₁, mul₂)` is a compatible pre-Lie pair, `(ω₁, ω₂)` satisfies the 2-cocycle equations, and
`(ω₁, ω₂)` is itself a compatible pre-Lie pair. -/
theorem isInfinitesimalDeformation_iff_of_infinite {𝕂 : Type*} [Field 𝕂] [Infinite 𝕂]
    [Module 𝕂 g] {mul₁ mul₂ ω₁ ω₂ : g →ₗ[𝕂] g →ₗ[𝕂] g} :
    IsInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂ ↔
      IsCompatiblePreLie mul₁ mul₂ ∧ IsCompatiblePreLieTwoCocycle mul₁ mul₂ ω₁ ω₂ ∧
        IsCompatiblePreLie ω₁ ω₂ := by
  refine ⟨fun h ↦ ?_,
    fun ⟨hbase, ⟨hcoc₁, hcoc₂, hcoc₁₂⟩, hdef⟩ t ↦ isCompatiblePreLie_iff.mpr ?_⟩
  · refine ⟨h.isCompatiblePreLie_base, ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩,
      isCompatiblePreLie_iff.mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩⟩
    · have ht (t : 𝕂) :
          (LinearMap.mulAssociator mul₁ x y z - LinearMap.mulAssociator mul₁ y x z) +
            t • (mul₁ (ω₁ x y) z + ω₁ (mul₁ x y) z - mul₁ x (ω₁ y z) - ω₁ x (mul₁ y z) -
              mul₁ (ω₁ y x) z - ω₁ (mul₁ y x) z + mul₁ y (ω₁ x z) + ω₁ y (mul₁ x z)) +
            (t * t) • (LinearMap.mulAssociator ω₁ x y z -
              LinearMap.mulAssociator ω₁ y x z) = 0 := by
        rw [← expand_leftSymmetric_infinitesimalMul]
        exact sub_eq_zero.mpr ((h t).isLeftSymmetric_left x y z)
      exact (quadratic_eq_zero_coeffs ht).2.1
    · have ht (t : 𝕂) :
          (LinearMap.mulAssociator mul₂ x y z - LinearMap.mulAssociator mul₂ y x z) +
            t • (mul₂ (ω₂ x y) z + ω₂ (mul₂ x y) z - mul₂ x (ω₂ y z) - ω₂ x (mul₂ y z) -
              mul₂ (ω₂ y x) z - ω₂ (mul₂ y x) z + mul₂ y (ω₂ x z) + ω₂ y (mul₂ x z)) +
            (t * t) • (LinearMap.mulAssociator ω₂ x y z -
              LinearMap.mulAssociator ω₂ y x z) = 0 := by
        rw [← expand_leftSymmetric_infinitesimalMul]
        exact sub_eq_zero.mpr ((h t).isLeftSymmetric_right x y z)
      exact (quadratic_eq_zero_coeffs ht).2.1
    · have ht (t : 𝕂) :
          (mul₁ (mul₂ x y) z + mul₂ (mul₁ x y) z - mul₁ x (mul₂ y z) - mul₂ x (mul₁ y z) -
            mul₁ (mul₂ y x) z - mul₂ (mul₁ y x) z + mul₁ y (mul₂ x z) + mul₂ y (mul₁ x z)) +
          t • ((mul₁ (ω₂ x y) z + ω₂ (mul₁ x y) z - mul₁ x (ω₂ y z) - ω₂ x (mul₁ y z) -
              mul₁ (ω₂ y x) z - ω₂ (mul₁ y x) z + mul₁ y (ω₂ x z) + ω₂ y (mul₁ x z)) +
            (mul₂ (ω₁ x y) z + ω₁ (mul₂ x y) z - mul₂ x (ω₁ y z) - ω₁ x (mul₂ y z) -
              mul₂ (ω₁ y x) z - ω₁ (mul₂ y x) z + mul₂ y (ω₁ x z) + ω₁ y (mul₂ x z))) +
          (t * t) • (ω₁ (ω₂ x y) z + ω₂ (ω₁ x y) z - ω₁ x (ω₂ y z) - ω₂ x (ω₁ y z) -
            ω₁ (ω₂ y x) z - ω₂ (ω₁ y x) z + ω₁ y (ω₂ x z) + ω₂ y (ω₁ x z)) = 0 := by
        rw [← expand_compat_infinitesimalMul]
        exact (h t).compat_apply x y z
      exact (quadratic_eq_zero_coeffs ht).2.1
    · have ht (t : 𝕂) :
          (LinearMap.mulAssociator mul₁ x y z - LinearMap.mulAssociator mul₁ y x z) +
            t • (mul₁ (ω₁ x y) z + ω₁ (mul₁ x y) z - mul₁ x (ω₁ y z) - ω₁ x (mul₁ y z) -
              mul₁ (ω₁ y x) z - ω₁ (mul₁ y x) z + mul₁ y (ω₁ x z) + ω₁ y (mul₁ x z)) +
            (t * t) • (LinearMap.mulAssociator ω₁ x y z -
              LinearMap.mulAssociator ω₁ y x z) = 0 := by
        rw [← expand_leftSymmetric_infinitesimalMul]
        exact sub_eq_zero.mpr ((h t).isLeftSymmetric_left x y z)
      exact sub_eq_zero.mp (quadratic_eq_zero_coeffs ht).2.2
    · have ht (t : 𝕂) :
          (LinearMap.mulAssociator mul₂ x y z - LinearMap.mulAssociator mul₂ y x z) +
            t • (mul₂ (ω₂ x y) z + ω₂ (mul₂ x y) z - mul₂ x (ω₂ y z) - ω₂ x (mul₂ y z) -
              mul₂ (ω₂ y x) z - ω₂ (mul₂ y x) z + mul₂ y (ω₂ x z) + ω₂ y (mul₂ x z)) +
            (t * t) • (LinearMap.mulAssociator ω₂ x y z -
              LinearMap.mulAssociator ω₂ y x z) = 0 := by
        rw [← expand_leftSymmetric_infinitesimalMul]
        exact sub_eq_zero.mpr ((h t).isLeftSymmetric_right x y z)
      exact sub_eq_zero.mp (quadratic_eq_zero_coeffs ht).2.2
    · have ht (t : 𝕂) :
          (mul₁ (mul₂ x y) z + mul₂ (mul₁ x y) z - mul₁ x (mul₂ y z) - mul₂ x (mul₁ y z) -
            mul₁ (mul₂ y x) z - mul₂ (mul₁ y x) z + mul₁ y (mul₂ x z) + mul₂ y (mul₁ x z)) +
          t • ((mul₁ (ω₂ x y) z + ω₂ (mul₁ x y) z - mul₁ x (ω₂ y z) - ω₂ x (mul₁ y z) -
              mul₁ (ω₂ y x) z - ω₂ (mul₁ y x) z + mul₁ y (ω₂ x z) + ω₂ y (mul₁ x z)) +
            (mul₂ (ω₁ x y) z + ω₁ (mul₂ x y) z - mul₂ x (ω₁ y z) - ω₁ x (mul₂ y z) -
              mul₂ (ω₁ y x) z - ω₁ (mul₂ y x) z + mul₂ y (ω₁ x z) + ω₁ y (mul₂ x z))) +
          (t * t) • (ω₁ (ω₂ x y) z + ω₂ (ω₁ x y) z - ω₁ x (ω₂ y z) - ω₂ x (ω₁ y z) -
            ω₁ (ω₂ y x) z - ω₂ (ω₁ y x) z + ω₁ y (ω₂ x z) + ω₂ y (ω₁ x z)) = 0 := by
        rw [← expand_compat_infinitesimalMul]
        exact (h t).compat_apply x y z
      exact (quadratic_eq_zero_coeffs ht).2.2
  · refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · apply sub_eq_zero.mp
      rw [expand_leftSymmetric_infinitesimalMul,
        sub_eq_zero.mpr (hbase.isLeftSymmetric_left x y z), hcoc₁ x y z,
        sub_eq_zero.mpr (hdef.isLeftSymmetric_left x y z), smul_zero, smul_zero, add_zero,
        add_zero]
    · apply sub_eq_zero.mp
      rw [expand_leftSymmetric_infinitesimalMul,
        sub_eq_zero.mpr (hbase.isLeftSymmetric_right x y z), hcoc₂ x y z,
        sub_eq_zero.mpr (hdef.isLeftSymmetric_right x y z),
        smul_zero, smul_zero, add_zero, add_zero]
    · rw [expand_compat_infinitesimalMul, hbase.compat_apply x y z, hcoc₁₂ x y z,
        hdef.compat_apply x y z, smul_zero, smul_zero, add_zero, add_zero]

/-- Any generator `(ω₁, ω₂)` of an infinitesimal deformation over an infinite field `𝕂` is a
2-cocycle of `(mul₁, mul₂)`. -/
theorem IsInfinitesimalDeformation.isCompatiblePreLieTwoCocycle {𝕂 : Type*} [Field 𝕂]
    [Infinite 𝕂] [Module 𝕂 g] {mul₁ mul₂ ω₁ ω₂ : g →ₗ[𝕂] g →ₗ[𝕂] g}
    (h : IsInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂) :
    IsCompatiblePreLieTwoCocycle mul₁ mul₂ ω₁ ω₂ :=
  (isInfinitesimalDeformation_iff_of_infinite.mp h).2.1

end InfinitesimalDeformationInfinite

/-! ### 3. Equivalence and Triviality of Infinitesimal Deformations -/

section EquivAndTrivial
variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

/-- Two infinitesimal deformations `(mul₁ + t • ω₁, mul₂ + t • ω₂)` and
`(mul₁ + t • ω₁', mul₂ + t • ω₂')` of `(mul₁, mul₂)` are **equivalent** if there exists
`N : Module.End R g` such that `LinearMap.id + t • N` is a compatible pre-Lie homomorphism from
`(mul₁ + t • ω₁', mul₂ + t • ω₂')` to `(mul₁ + t • ω₁, mul₂ + t • ω₂)` for every `t : R`. -/
def IsEquivInfinitesimalDeformation (mul₁ mul₂ ω₁ ω₂ ω₁' ω₂' : g →ₗ[R] g →ₗ[R] g) : Prop :=
  ∃ N : Module.End R g, ∀ t : R,
    IsCompatiblePreLieHom (infinitesimalMul mul₁ ω₁' t) (infinitesimalMul mul₂ ω₂' t)
      (infinitesimalMul mul₁ ω₁ t) (infinitesimalMul mul₂ ω₂ t) (LinearMap.id + t • N)

/-- Definitional unfolding of `IsEquivInfinitesimalDeformation`. -/
theorem isEquivInfinitesimalDeformation_def (mul₁ mul₂ ω₁ ω₂ ω₁' ω₂' : g →ₗ[R] g →ₗ[R] g) :
    IsEquivInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂ ω₁' ω₂' ↔
      ∃ N : Module.End R g, ∀ t : R,
        IsCompatiblePreLieHom (infinitesimalMul mul₁ ω₁' t) (infinitesimalMul mul₂ ω₂' t)
          (infinitesimalMul mul₁ ω₁ t) (infinitesimalMul mul₂ ω₂ t) (LinearMap.id + t • N) :=
  Iff.rfl

@[simp, grind =]
theorem isEquivInfinitesimalDeformation_iff {mul₁ mul₂ ω₁ ω₂ ω₁' ω₂' : g →ₗ[R] g →ₗ[R] g} :
    IsEquivInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂ ω₁' ω₂' ↔
      ∃ N : Module.End R g, ∀ t : R,
        IsCompatiblePreLieHom (infinitesimalMul mul₁ ω₁' t) (infinitesimalMul mul₂ ω₂' t)
          (infinitesimalMul mul₁ ω₁ t) (infinitesimalMul mul₂ ω₂ t) (LinearMap.id + t • N) :=
  Iff.rfl

/-- Reflexivity of equivalence of infinitesimal deformations (witnessed by `N = 0`). -/
theorem isEquivInfinitesimalDeformation_refl (mul₁ mul₂ ω₁ ω₂ : g →ₗ[R] g →ₗ[R] g) :
    IsEquivInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂ ω₁ ω₂ :=
  ⟨0, fun t ↦ by simp⟩

private lemma expand_hom_infinitesimalMul (mul ω ω' : g →ₗ[R] g →ₗ[R] g)
    (N : Module.End R g) (t : R) (x y : g) :
    ((LinearMap.id : Module.End R g) + t • N) (infinitesimalMul mul ω' t x y) -
        infinitesimalMul mul ω t (((LinearMap.id : Module.End R g) + t • N) x)
          (((LinearMap.id : Module.End R g) + t • N) y) =
      0 +
        t • (ω' x y - ω x y - (mul (N x) y + mul x (N y) - N (mul x y))) +
        (t * t) • (N (ω' x y) - (ω x (N y) + ω (N x) y + mul (N x) (N y))) +
        (t * t * t) • (-ω (N x) (N y)) := by
  simp only [infinitesimalMul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, map_smul, smul_add, smul_sub, smul_neg, smul_smul, mul_assoc]
  abel

/-- **Equivalence characterization over an infinite field**: two infinitesimal deformations
`(ω₁, ω₂)` and `(ω₁', ω₂')` of `(mul₁, mul₂)` over an infinite field `𝕂` are equivalent if and
only if there exists `N : Module.End 𝕂 g` satisfying the six bilinear compatibility equations. -/
theorem isEquivInfinitesimalDeformation_iff_of_infinite {𝕂 : Type*} [Field 𝕂] [Infinite 𝕂]
    [Module 𝕂 g] {mul₁ mul₂ ω₁ ω₂ ω₁' ω₂' : g →ₗ[𝕂] g →ₗ[𝕂] g} :
    IsEquivInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂ ω₁' ω₂' ↔
      ∃ N : Module.End 𝕂 g,
        (∀ x y : g, ω₁' x y - ω₁ x y = mul₁ (N x) y + mul₁ x (N y) - N (mul₁ x y)) ∧
        (∀ x y : g, N (ω₁' x y) = ω₁ x (N y) + ω₁ (N x) y + mul₁ (N x) (N y)) ∧
        (∀ x y : g, ω₁ (N x) (N y) = 0) ∧
        (∀ x y : g, ω₂' x y - ω₂ x y = mul₂ (N x) y + mul₂ x (N y) - N (mul₂ x y)) ∧
        (∀ x y : g, N (ω₂' x y) = ω₂ x (N y) + ω₂ (N x) y + mul₂ (N x) (N y)) ∧
        (∀ x y : g, ω₂ (N x) (N y) = 0) := by
  rw [isEquivInfinitesimalDeformation_iff]
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_,
      fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩,
    fun ⟨N, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨N, fun t ↦ isCompatiblePreLieHom_iff.mpr
      ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩⟩⟩
  · have ht (t : 𝕂) :
        0 + t • (ω₁' x y - ω₁ x y - (mul₁ (N x) y + mul₁ x (N y) - N (mul₁ x y))) +
          (t * t) • (N (ω₁' x y) - (ω₁ x (N y) + ω₁ (N x) y + mul₁ (N x) (N y))) +
          (t * t * t) • (-ω₁ (N x) (N y)) = 0 := by
      rw [← expand_hom_infinitesimalMul]
      exact sub_eq_zero.mpr ((isCompatiblePreLieHom_iff.mp (hN t)).1 x y)
    exact sub_eq_zero.mp (cubic_eq_zero_coeffs ht).2.1
  · have ht (t : 𝕂) :
        0 + t • (ω₁' x y - ω₁ x y - (mul₁ (N x) y + mul₁ x (N y) - N (mul₁ x y))) +
          (t * t) • (N (ω₁' x y) - (ω₁ x (N y) + ω₁ (N x) y + mul₁ (N x) (N y))) +
          (t * t * t) • (-ω₁ (N x) (N y)) = 0 := by
      rw [← expand_hom_infinitesimalMul]
      exact sub_eq_zero.mpr ((isCompatiblePreLieHom_iff.mp (hN t)).1 x y)
    exact sub_eq_zero.mp (cubic_eq_zero_coeffs ht).2.2.1
  · have ht (t : 𝕂) :
        0 + t • (ω₁' x y - ω₁ x y - (mul₁ (N x) y + mul₁ x (N y) - N (mul₁ x y))) +
          (t * t) • (N (ω₁' x y) - (ω₁ x (N y) + ω₁ (N x) y + mul₁ (N x) (N y))) +
          (t * t * t) • (-ω₁ (N x) (N y)) = 0 := by
      rw [← expand_hom_infinitesimalMul]
      exact sub_eq_zero.mpr ((isCompatiblePreLieHom_iff.mp (hN t)).1 x y)
    exact neg_eq_zero.mp (cubic_eq_zero_coeffs ht).2.2.2
  · have ht (t : 𝕂) :
        0 + t • (ω₂' x y - ω₂ x y - (mul₂ (N x) y + mul₂ x (N y) - N (mul₂ x y))) +
          (t * t) • (N (ω₂' x y) - (ω₂ x (N y) + ω₂ (N x) y + mul₂ (N x) (N y))) +
          (t * t * t) • (-ω₂ (N x) (N y)) = 0 := by
      rw [← expand_hom_infinitesimalMul]
      exact sub_eq_zero.mpr ((isCompatiblePreLieHom_iff.mp (hN t)).2 x y)
    exact sub_eq_zero.mp (cubic_eq_zero_coeffs ht).2.1
  · have ht (t : 𝕂) :
        0 + t • (ω₂' x y - ω₂ x y - (mul₂ (N x) y + mul₂ x (N y) - N (mul₂ x y))) +
          (t * t) • (N (ω₂' x y) - (ω₂ x (N y) + ω₂ (N x) y + mul₂ (N x) (N y))) +
          (t * t * t) • (-ω₂ (N x) (N y)) = 0 := by
      rw [← expand_hom_infinitesimalMul]
      exact sub_eq_zero.mpr ((isCompatiblePreLieHom_iff.mp (hN t)).2 x y)
    exact sub_eq_zero.mp (cubic_eq_zero_coeffs ht).2.2.1
  · have ht (t : 𝕂) :
        0 + t • (ω₂' x y - ω₂ x y - (mul₂ (N x) y + mul₂ x (N y) - N (mul₂ x y))) +
          (t * t) • (N (ω₂' x y) - (ω₂ x (N y) + ω₂ (N x) y + mul₂ (N x) (N y))) +
          (t * t * t) • (-ω₂ (N x) (N y)) = 0 := by
      rw [← expand_hom_infinitesimalMul]
      exact sub_eq_zero.mpr ((isCompatiblePreLieHom_iff.mp (hN t)).2 x y)
    exact neg_eq_zero.mp (cubic_eq_zero_coeffs ht).2.2.2
  · have e1 : ω₁' x y - ω₁ x y - (mul₁ (N x) y + mul₁ x (N y) - N (mul₁ x y)) = 0 :=
      sub_eq_zero.mpr (h1 x y)
    have e2 : N (ω₁' x y) - (ω₁ x (N y) + ω₁ (N x) y + mul₁ (N x) (N y)) = 0 :=
      sub_eq_zero.mpr (h2 x y)
    apply sub_eq_zero.mp
    rw [expand_hom_infinitesimalMul, e1, e2, h3 x y, neg_zero]
    simp
  · have e4 : ω₂' x y - ω₂ x y - (mul₂ (N x) y + mul₂ x (N y) - N (mul₂ x y)) = 0 :=
      sub_eq_zero.mpr (h4 x y)
    have e5 : N (ω₂' x y) - (ω₂ x (N y) + ω₂ (N x) y + mul₂ (N x) (N y)) = 0 :=
      sub_eq_zero.mpr (h5 x y)
    apply sub_eq_zero.mp
    rw [expand_hom_infinitesimalMul, e4, e5, h6 x y, neg_zero]
    simp

/-- A pair `(η₁, η₂)` of `R`-bilinear maps is a **2-coboundary** `(η₁, η₂) = δ N` of
`(mul₁, mul₂)` if there exists `N : Module.End R g` such that `η₁ = LinearMap.nijenhuisBilin mul₁ N`
and `η₂ = LinearMap.nijenhuisBilin mul₂ N`. -/
def IsCompatiblePreLieTwoCoboundary (mul₁ mul₂ η₁ η₂ : g →ₗ[R] g →ₗ[R] g) : Prop :=
  ∃ N : Module.End R g,
    η₁ = LinearMap.nijenhuisBilin mul₁ N ∧ η₂ = LinearMap.nijenhuisBilin mul₂ N

/-- Definitional unfolding of `IsCompatiblePreLieTwoCoboundary`. -/
theorem isCompatiblePreLieTwoCoboundary_def (mul₁ mul₂ η₁ η₂ : g →ₗ[R] g →ₗ[R] g) :
    IsCompatiblePreLieTwoCoboundary mul₁ mul₂ η₁ η₂ ↔
      ∃ N : Module.End R g,
        η₁ = LinearMap.nijenhuisBilin mul₁ N ∧ η₂ = LinearMap.nijenhuisBilin mul₂ N :=
  Iff.rfl

@[simp, grind =]
theorem isCompatiblePreLieTwoCoboundary_iff {mul₁ mul₂ η₁ η₂ : g →ₗ[R] g →ₗ[R] g} :
    IsCompatiblePreLieTwoCoboundary mul₁ mul₂ η₁ η₂ ↔
      ∃ N : Module.End R g,
        η₁ = LinearMap.nijenhuisBilin mul₁ N ∧ η₂ = LinearMap.nijenhuisBilin mul₂ N :=
  Iff.rfl

/-- Every 2-coboundary `δ N` of a compatible pre-Lie pair `(mul₁, mul₂)` satisfies the 2-cocycle
condition `δ(δ N) = 0`. -/
theorem IsCompatiblePreLieTwoCoboundary.isCompatiblePreLieTwoCocycle
    {mul₁ mul₂ η₁ η₂ : g →ₗ[R] g →ₗ[R] g} (h : IsCompatiblePreLie mul₁ mul₂)
    (hcob : IsCompatiblePreLieTwoCoboundary mul₁ mul₂ η₁ η₂) :
    IsCompatiblePreLieTwoCocycle mul₁ mul₂ η₁ η₂ := by
  obtain ⟨N, rfl, rfl⟩ := hcob
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · have h1 := h.isLeftSymmetric_left (N x) y z
    have h2 := h.isLeftSymmetric_left x (N y) z
    have h3 := h.isLeftSymmetric_left x y (N z)
    have h4 := congrArg N (sub_eq_zero.mpr (h.isLeftSymmetric_left x y z))
    simp only [LinearMap.mulAssociator_apply, LinearMap.nijenhuisBilin_apply,
      LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub, map_zero] at h1 h2 h3 h4 ⊢
    have h1' := sub_eq_zero.mpr h1
    have h2' := sub_eq_zero.mpr h2
    have h3' := sub_eq_zero.mpr h3
    have hcomb := congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1' h2') h3') h4
    simp only [add_zero, sub_zero] at hcomb
    rw [← hcomb]; abel
  · have h1 := h.isLeftSymmetric_right (N x) y z
    have h2 := h.isLeftSymmetric_right x (N y) z
    have h3 := h.isLeftSymmetric_right x y (N z)
    have h4 := congrArg N (sub_eq_zero.mpr (h.isLeftSymmetric_right x y z))
    simp only [LinearMap.mulAssociator_apply, LinearMap.nijenhuisBilin_apply,
      LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub, map_zero] at h1 h2 h3 h4 ⊢
    have h1' := sub_eq_zero.mpr h1
    have h2' := sub_eq_zero.mpr h2
    have h3' := sub_eq_zero.mpr h3
    have hcomb := congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1' h2') h3') h4
    simp only [add_zero, sub_zero] at hcomb
    rw [← hcomb]; abel
  · have h1 := h.compat_apply (N x) y z
    have h2 := h.compat_apply x (N y) z
    have h3 := h.compat_apply x y (N z)
    have h4 := congrArg N (h.compat_apply x y z)
    simp only [LinearMap.nijenhuisBilin_apply, LinearMap.add_apply, LinearMap.sub_apply,
      map_add, map_sub, map_zero] at h4 ⊢
    have hcomb := congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3) h4
    simp only [add_zero, sub_zero] at hcomb
    rw [← hcomb]; abel

/-- **Cohomology class invariance of equivalent infinitesimal deformations**: if `(ω₁, ω₂)` and
`(ω₁', ω₂')` are equivalent infinitesimal deformations of `(mul₁, mul₂)` over an infinite field
`𝕂`, then `(ω₁' - ω₁, ω₂' - ω₂)` is a 2-coboundary. -/
theorem IsEquivInfinitesimalDeformation.isCompatiblePreLieTwoCoboundary_sub {𝕂 : Type*}
    [Field 𝕂] [Infinite 𝕂] [Module 𝕂 g] {mul₁ mul₂ ω₁ ω₂ ω₁' ω₂' : g →ₗ[𝕂] g →ₗ[𝕂] g}
    (heq : IsEquivInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂ ω₁' ω₂') :
    IsCompatiblePreLieTwoCoboundary mul₁ mul₂ (ω₁' - ω₁) (ω₂' - ω₂) := by
  obtain ⟨N, h1, _, _, h4, _, _⟩ := isEquivInfinitesimalDeformation_iff_of_infinite.mp heq
  refine ⟨N, ?_, ?_⟩
  · ext x y; exact h1 x y
  · ext x y; exact h4 x y

/-- An infinitesimal deformation `(mul₁ + t • ω₁, mul₂ + t • ω₂)` of `(mul₁, mul₂)` is **trivial**
if it is equivalent to the zero deformation `(mul₁, mul₂)`. -/
def IsTrivialInfinitesimalDeformation (mul₁ mul₂ ω₁ ω₂ : g →ₗ[R] g →ₗ[R] g) : Prop :=
  IsEquivInfinitesimalDeformation mul₁ mul₂ 0 0 ω₁ ω₂

/-- Definitional unfolding of `IsTrivialInfinitesimalDeformation`. -/
theorem isTrivialInfinitesimalDeformation_def (mul₁ mul₂ ω₁ ω₂ : g →ₗ[R] g →ₗ[R] g) :
    IsTrivialInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂ ↔
      IsEquivInfinitesimalDeformation mul₁ mul₂ 0 0 ω₁ ω₂ :=
  Iff.rfl

@[simp, grind =]
theorem isTrivialInfinitesimalDeformation_iff {mul₁ mul₂ ω₁ ω₂ : g →ₗ[R] g →ₗ[R] g} :
    IsTrivialInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂ ↔
      IsEquivInfinitesimalDeformation mul₁ mul₂ 0 0 ω₁ ω₂ :=
  Iff.rfl

/-- **Trivial infinitesimal deformation characterization over an infinite field**: `(ω₁, ω₂)` is a
trivial infinitesimal deformation of `(mul₁, mul₂)` over an infinite field `𝕂` if and only if
there exists `N : Module.End 𝕂 g` satisfying the four Nijenhuis-coboundary equations. -/
theorem isTrivialInfinitesimalDeformation_iff_of_infinite {𝕂 : Type*} [Field 𝕂] [Infinite 𝕂]
    [Module 𝕂 g] {mul₁ mul₂ ω₁ ω₂ : g →ₗ[𝕂] g →ₗ[𝕂] g} :
    IsTrivialInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂ ↔
      ∃ N : Module.End 𝕂 g,
        (∀ x y : g, ω₁ x y = mul₁ (N x) y + mul₁ x (N y) - N (mul₁ x y)) ∧
        (∀ x y : g, N (ω₁ x y) = mul₁ (N x) (N y)) ∧
        (∀ x y : g, ω₂ x y = mul₂ (N x) y + mul₂ x (N y) - N (mul₂ x y)) ∧
        (∀ x y : g, N (ω₂ x y) = mul₂ (N x) (N y)) := by
  rw [isTrivialInfinitesimalDeformation_iff, isEquivInfinitesimalDeformation_iff_of_infinite]
  simp only [sub_zero, LinearMap.zero_apply, zero_add, implies_true, true_and, and_true]

/-- **Trivial infinitesimal deformations yield Nijenhuis operators**: every trivial infinitesimal
deformation `(ω₁, ω₂)` of `(mul₁, mul₂)` over an infinite field `𝕂` arises from a compatible
Nijenhuis operator `N` via `ω₁ = LinearMap.nijenhuisBilin mul₁ N` and
`ω₂ = LinearMap.nijenhuisBilin mul₂ N`. -/
theorem IsTrivialInfinitesimalDeformation.isCompatibleNijenhuis {𝕂 : Type*} [Field 𝕂]
    [Infinite 𝕂] [Module 𝕂 g] {mul₁ mul₂ ω₁ ω₂ : g →ₗ[𝕂] g →ₗ[𝕂] g}
    (htriv : IsTrivialInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂) :
    ∃ N : Module.End 𝕂 g,
      IsCompatibleNijenhuis mul₁ mul₂ N ∧
        ω₁ = LinearMap.nijenhuisBilin mul₁ N ∧ ω₂ = LinearMap.nijenhuisBilin mul₂ N := by
  obtain ⟨N, h1, h2, h3, h4⟩ := isTrivialInfinitesimalDeformation_iff_of_infinite.mp htriv
  refine ⟨N, ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩, ?_, ?_⟩
  · rw [← h2 x y, h1 x y]
  · rw [← h4 x y, h3 x y]
  · ext x y; exact h1 x y
  · ext x y; exact h3 x y

private lemma nijenhuisBilin_id_add_smul (mul : g →ₗ[R] g →ₗ[R] g) (N : Module.End R g) (t : R) :
    LinearMap.nijenhuisBilin mul (LinearMap.id + t • N) =
      infinitesimalMul mul (LinearMap.nijenhuisBilin mul N) t := by
  ext x y
  simp only [LinearMap.nijenhuisBilin_apply, infinitesimalMul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul, smul_add, smul_sub]
  abel

private lemma isBilinNijenhuis_id_add_smul {mul : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g}
    (hN : LinearMap.IsBilinNijenhuis mul N) (t : R) :
    LinearMap.IsBilinNijenhuis mul (LinearMap.id + t • N) := by
  have heq : (LinearMap.id : Module.End R g) + t • N = t • N + (1 : R) • LinearMap.id := by
    rw [one_smul, add_comm]
  rw [heq]
  exact (LinearMap.isBilinNijenhuis_add_smul_id_iff (1 : R)).mpr (hN.smul t)

/-- **Nijenhuis operators generate trivial infinitesimal deformations**: over any commutative ring
`R`, if `N` is a compatible Nijenhuis operator on `(mul₁, mul₂)`, then
`(LinearMap.nijenhuisBilin mul₁ N, LinearMap.nijenhuisBilin mul₂ N)` generates a trivial
infinitesimal deformation of `(mul₁, mul₂)`. -/
theorem IsCompatibleNijenhuis.isTrivialInfinitesimalDeformation
    {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g}
    (h : IsCompatiblePreLie mul₁ mul₂) (hN : IsCompatibleNijenhuis mul₁ mul₂ N) :
    IsInfinitesimalDeformation mul₁ mul₂
      (LinearMap.nijenhuisBilin mul₁ N) (LinearMap.nijenhuisBilin mul₂ N) ∧
    IsTrivialInfinitesimalDeformation mul₁ mul₂
      (LinearMap.nijenhuisBilin mul₁ N) (LinearMap.nijenhuisBilin mul₂ N) := by
  have hNt (t : R) : IsCompatibleNijenhuis mul₁ mul₂ (LinearMap.id + t • N) :=
    ⟨isBilinNijenhuis_id_add_smul hN.left t, isBilinNijenhuis_id_add_smul hN.right t⟩
  refine ⟨fun t ↦ ?_, ⟨N, fun t ↦ ?_⟩⟩
  · rw [← nijenhuisBilin_id_add_smul, ← nijenhuisBilin_id_add_smul]
    exact (hNt t).deformedCompatiblePreLie h
  · rw [infinitesimalMul_zero_right, infinitesimalMul_zero_right,
      ← nijenhuisBilin_id_add_smul, ← nijenhuisBilin_id_add_smul]
    exact (hNt t).isCompatiblePreLieHom

end EquivAndTrivial

/-! ### 4. Nontrivial Concrete Nijenhuis Witness -/

section ConcreteWitness

/-- Over any commutative ring `R`, the non-scalar endomorphism
`LinearMap.nonScalarPreLieNijenhuis R : (x₁, x₂) ↦ (0, x₁)` is a compatible Nijenhuis operator on
the compatible pre-Lie pair
`(LinearMap.nonAssocLeftSymmMul R, LinearMap.nonAssocLeftSymmMul R)` on `R × R`. -/
theorem isCompatibleNijenhuis_nonAssocLeftSymmMul (R : Type*) [CommRing R] :
    IsCompatibleNijenhuis (LinearMap.nonAssocLeftSymmMul R) (LinearMap.nonAssocLeftSymmMul R)
      (LinearMap.nonScalarPreLieNijenhuis R) :=
  ⟨LinearMap.isBilinNijenhuis_nonScalarPreLieNijenhuis R,
    LinearMap.isBilinNijenhuis_nonScalarPreLieNijenhuis R⟩

end ConcreteWitness

end Papers.arxiv_2302_07178
