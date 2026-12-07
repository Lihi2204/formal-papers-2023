module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bravetti, S. Grillo, J. C. Marrero, E.
   Padron, "Kirillov structures and reduction of Hamiltonian systems by scaling and standard
   symmetries", arXiv:2307.04177 (v3), https://arxiv.org/abs/2307.04177. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04177.AnnihilatorEquivalence
public import Papers.arxiv_2307_04177.ExamplesCotangent
public import Papers.arxiv_2307_04177.ProjLieDual
public import TauCeti.Geometry.Symplectic.Coadjoint.LieGroup
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift

import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Arbitrary Lie Group Left-Trivialization for Global Lie–Kirillov Reduction

Formalizes the left-trivialization of the cotangent bundle `T*G` and slit cotangent bundle
`T*G \ 0_G` of an arbitrary finite-dimensional real Lie group `G`, together with the `ℝˣ`-scaling
and `G`-left-multiplication principal quotients connecting `T*G \ 0_G` to `SlitDual 𝔤` and
`ProjDual 𝔤` from `ProjLieDual.lean` (`arXiv:2307.04177v3`, Examples 3.3, 4.5, and 5.6).

## Main declarations

1. **`NormedGroupLieAlgebra IG G`**:
   - Diamond-free normed Lie algebra carrier for `GroupLieAlgebra IG G` equipped with
     `NormedGroupLieAlgebra.toModelCLE` and `NormedGroupLieAlgebra.lieEquiv`.
2. **Left-trivialization diffeomorphisms**:
   - `cotangentLieGroupDiffeo`, `slitCotangentLieGroupDiffeo`: `ℝˣ`- and `G`-equivariant
     diffeomorphisms `T*G ≃ₘ G × 𝔤*` and `T*G \ 0_G ≃ₘ G × SlitDual 𝔤`.
3. **Principal quotients and commuting double quotient**:
   - `prodSlitDualToProj`, `slitCotangentLieGroupToProj`, `prodSlitDualStdQuotient`,
     `slitCotangentLieGroupStdQuotient`, `prodProjDualStdQuotient`: global `ℝˣ`- and
     `G`-quotient identifications with `G × ProjDual 𝔤`, `SlitDual 𝔤`, and `ProjDual 𝔤`.
   - `mulInvariantVectorFieldSection`, `slitCotangentLinearFun_mulInvariant_eq`: matching of
     left-invariant linear Hamiltonians `Y^ℓ(g, α) = α(ξ)` with `slitLinearFun ξ`.
   - `slitCotangentLieGroup_commutingDoubleQuotient`: `CommutingDoubleQuotient` witness on
     `SlitCotangent IG G`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold Set TauCeti VectorField
open PaperLib (NormedLieRing NormedLieAlgebra)
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace Papers.arxiv_2307_04177

/-! ### Arbitrary Lie Group `G` Left-Trivialization and Lie–Kirillov Reduction -/

section LieGroupLeftTriv

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- Diamond-free normed Lie algebra carrier for `GroupLieAlgebra IG G`, wrapping
`GroupLieAlgebra IG G` and inheriting the norm from the model space `EG` via
`tangentSpaceCastModel IG (1 : G)` so no `TopologicalSpace` diamond arises with
`instTopologicalSpaceTangentSpace`. -/
@[ext]
structure NormedGroupLieAlgebra
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG) (G : Type*) [TopologicalSpace G] [ChartedSpace HG G]
    [Group G] where
  /-- Underlying vector in the tangent Lie algebra `GroupLieAlgebra IG G`. -/
  val : GroupLieAlgebra IG G

namespace NormedGroupLieAlgebra

section Basic

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]

theorem val_injective :
    Function.Injective
      (NormedGroupLieAlgebra.val : NormedGroupLieAlgebra IG G → GroupLieAlgebra IG G) :=
  fun _ _ h ↦ NormedGroupLieAlgebra.ext h

instance instAddCommGroup : AddCommGroup (NormedGroupLieAlgebra IG G) :=
  @Function.Injective.addCommGroup (NormedGroupLieAlgebra IG G) (GroupLieAlgebra IG G)
    ⟨fun x y ↦ ⟨x.val + y.val⟩⟩ ⟨⟨0⟩⟩ ⟨fun n x ↦ ⟨n • x.val⟩⟩
    ⟨fun x ↦ ⟨-x.val⟩⟩ ⟨fun x y ↦ ⟨x.val - y.val⟩⟩ ⟨fun n x ↦ ⟨n • x.val⟩⟩
    inferInstance NormedGroupLieAlgebra.val val_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (NormedGroupLieAlgebra IG G) :=
  @Function.Injective.module ℝ (GroupLieAlgebra IG G) (NormedGroupLieAlgebra IG G)
    _ _ _ _ ⟨fun r x ↦ ⟨r • x.val⟩⟩
    { toFun := NormedGroupLieAlgebra.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    val_injective (fun _ _ ↦ rfl)

/-- Underlying linear map `NormedGroupLieAlgebra IG G →ₗ[ℝ] EG`. -/
@[expose] def toModelLinearMap : NormedGroupLieAlgebra IG G →ₗ[ℝ] EG where
  toFun x := tangentSpaceCastModel IG (1 : G) x.val
  map_add' x y := (tangentSpaceCastModel IG (1 : G)).map_add x.val y.val
  map_smul' r x := (tangentSpaceCastModel IG (1 : G)).map_smul r x.val

theorem toModelLinearMap_injective :
    Function.Injective (toModelLinearMap (IG := IG) (G := G)) := by
  intro x y h
  exact NormedGroupLieAlgebra.ext ((tangentSpaceCastModel IG (1 : G)).injective h)

instance instNormedAddCommGroup : NormedAddCommGroup (NormedGroupLieAlgebra IG G) :=
  NormedAddCommGroup.induced (NormedGroupLieAlgebra IG G) EG
    (toModelLinearMap (IG := IG) (G := G)) toModelLinearMap_injective

instance instNormedSpace : NormedSpace ℝ (NormedGroupLieAlgebra IG G) :=
  NormedSpace.induced ℝ (NormedGroupLieAlgebra IG G) EG
    (toModelLinearMap (IG := IG) (G := G))

/-- Canonical continuous linear equivalence `NormedGroupLieAlgebra IG G ≃L[ℝ] EG`. -/
@[expose] def toModelCLE : NormedGroupLieAlgebra IG G ≃L[ℝ] EG where
  toLinearMap := toModelLinearMap
  invFun e := ⟨(tangentSpaceCastModel IG (1 : G)).symm e⟩
  left_inv x := by simp [toModelLinearMap]
  right_inv e := by simp [toModelLinearMap]
  continuous_toFun :=
    AddMonoidHomClass.continuous_of_bound (toModelLinearMap (IG := IG) (G := G)) 1 fun x ↦ by
      rw [one_mul]; rfl
  continuous_invFun :=
    AddMonoidHomClass.continuous_of_bound
      ({ toFun := fun e : EG ↦ (⟨(tangentSpaceCastModel IG (1 : G)).symm e⟩ :
            NormedGroupLieAlgebra IG G)
         map_add' := fun e₁ e₂ ↦ NormedGroupLieAlgebra.ext (map_add _ e₁ e₂)
         map_smul' := fun r e ↦ NormedGroupLieAlgebra.ext (map_smul _ r e) } :
          EG →ₗ[ℝ] NormedGroupLieAlgebra IG G) 1 fun e ↦ by
      rw [one_mul]
      change ‖(tangentSpaceCastModel IG (1 : G)) ((tangentSpaceCastModel IG (1 : G)).symm e)‖ ≤
        ‖e‖
      simp

instance instFiniteDimensional [FiniteDimensional ℝ EG] :
    FiniteDimensional ℝ (NormedGroupLieAlgebra IG G) :=
  toModelCLE.symm.toLinearEquiv.finiteDimensional

instance instNontrivial [Nontrivial EG] :
    Nontrivial (NormedGroupLieAlgebra IG G) :=
  toModelCLE.symm.injective.nontrivial

instance instBracket :
    Bracket (NormedGroupLieAlgebra IG G) (NormedGroupLieAlgebra IG G) where
  bracket x y := ⟨⁅x.val, y.val⁆⟩

@[simp] theorem val_add (x y : NormedGroupLieAlgebra IG G) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_zero : (0 : NormedGroupLieAlgebra IG G).val = 0 := rfl
@[simp] theorem val_neg (x : NormedGroupLieAlgebra IG G) : (-x).val = -x.val := rfl
@[simp] theorem val_smul (r : ℝ) (x : NormedGroupLieAlgebra IG G) : (r • x).val = r • x.val := rfl
@[simp] theorem val_lie (x y : NormedGroupLieAlgebra IG G) : ⁅x, y⁆.val = ⁅x.val, y.val⁆ := rfl

section LieStructure

variable [CompleteSpace EG] [LieGroup IG ∞ G]

instance instLieRing : LieRing (NormedGroupLieAlgebra IG G) where
  add_lie x y z := NormedGroupLieAlgebra.ext (add_lie x.val y.val z.val)
  lie_add x y z := NormedGroupLieAlgebra.ext (lie_add x.val y.val z.val)
  lie_self x := NormedGroupLieAlgebra.ext (lie_self x.val)
  leibniz_lie x y z := NormedGroupLieAlgebra.ext (leibniz_lie x.val y.val z.val)

instance instLieAlgebra : LieAlgebra ℝ (NormedGroupLieAlgebra IG G) where
  lie_smul r x y := NormedGroupLieAlgebra.ext (lie_smul r x.val y.val)

instance instNormedLieRing [FiniteDimensional ℝ EG] :
    NormedLieRing (NormedGroupLieAlgebra IG G) :=
  { (inferInstance : NormedAddCommGroup (NormedGroupLieAlgebra IG G)),
    (inferInstance : LieRing (NormedGroupLieAlgebra IG G)) with
    exists_norm_lie_le := by
      let B : NormedGroupLieAlgebra IG G →ₗ[ℝ]
          NormedGroupLieAlgebra IG G →ₗ[ℝ] NormedGroupLieAlgebra IG G :=
        { toFun := fun x ↦
            { toFun := fun y ↦ ⁅x, y⁆
              map_add' := lie_add x
              map_smul' := fun r y ↦ lie_smul r x y }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ add_lie x₁ x₂ y
          map_smul' := fun r x ↦ LinearMap.ext fun y ↦ smul_lie r x y }
      exact PaperLib.NormedLieRing.exists_norm_bilinear_le_of_finiteDimensional B }

instance instNormedLieAlgebra [FiniteDimensional ℝ EG] :
    NormedLieAlgebra ℝ (NormedGroupLieAlgebra IG G) :=
  { (inferInstance : NormedSpace ℝ (NormedGroupLieAlgebra IG G)),
    (inferInstance : LieAlgebra ℝ (NormedGroupLieAlgebra IG G)) with }

/-- Canonical Lie `ℝ`-algebra isomorphism
`NormedGroupLieAlgebra IG G ≃ₗ⁅ℝ⁆ GroupLieAlgebra IG G`. -/
@[expose] def lieEquiv : NormedGroupLieAlgebra IG G ≃ₗ⁅ℝ⁆ GroupLieAlgebra IG G where
  toFun := NormedGroupLieAlgebra.val
  invFun := NormedGroupLieAlgebra.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

end LieStructure

end Basic

end NormedGroupLieAlgebra

namespace LieGroupLeftTriv

/-- Cotangent-lifted left multiplication action of `G` on `SlitCotangent IG G`. -/
scoped instance instMulActionSlitCotangent
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] :
    MulAction G (SlitCotangent IG G) where
  smul h z :=
    ⟨h • z.val, fun h0 ↦ z.ne_zero ((Diffeomorph.constSmul IG ∞ h).cotangent_snd_eq_zero_iff.mp h0)⟩
  one_smul z := SlitCotangent.ext (one_smul G z.val)
  mul_smul h₁ h₂ z := SlitCotangent.ext (mul_smul h₁ h₂ z.val)

@[simp] theorem slitCotangent_std_smul_val
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
    (h : G) (z : SlitCotangent IG G) :
    (h • z).val = h • z.val := rfl

scoped instance instSMulCommClassSlitCotangent
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] :
    SMulCommClass G ℝˣ (SlitCotangent IG G) where
  smul_comm h s z := by
    apply SlitCotangent.ext
    rw [slitCotangent_std_smul_val, SlitCotangent.val_units_smul,
      SlitCotangent.val_units_smul, slitCotangent_std_smul_val,
      CotangentBundle.smul_def, CotangentBundle.smul_def]
    exact Diffeomorph.cotangent_mk_smul (Diffeomorph.constSmul IG ∞ h) z.val (s : ℝ)

scoped instance instContMDiffSMulSlitCotangent
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] :
    ContMDiffSMul IG (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) ∞ G (SlitCotangent IG G) where
  contMDiff_smul :=
    SlitCotangent.contMDiff_iff.mpr <|
      contMDiff_fst.smul (SlitCotangent.contMDiff_val.comp contMDiff_snd)

scoped instance instContMDiffConstSMulSlitCotangent
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] :
    ContMDiffConstSMul (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) ∞ G (SlitCotangent IG G) :=
  ⟨fun h ↦ ContMDiffSMul.contMDiff_const_smul (I := IG) h⟩

/-- Fiberwise scaling `ℝˣ`-action on `G × SlitDual L`. -/
scoped instance instMulActionUnitsProdSlitDual (G L : Type*)
    [NormedAddCommGroup L] [NormedSpace ℝ L] :
    MulAction ℝˣ (G × SlitDual L) where
  smul s p := (p.1, s • p.2)
  one_smul _ := Prod.ext rfl (one_smul ℝˣ _)
  mul_smul _ _ _ := Prod.ext rfl (mul_smul _ _ _)

@[simp] theorem prodSlitDual_units_smul {G L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    (s : ℝˣ) (p : G × SlitDual L) : s • p = (p.1, s • p.2) := rfl

scoped instance instContMDiffSMulUnitsProdSlitDual
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG) (G : Type*) [TopologicalSpace G] [ChartedSpace HG G]
    (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] :
    ContMDiffSMul 𝓘(ℝ, ℝ) (IG.prod 𝓘(ℝ, L →L[ℝ] ℝ)) ∞ ℝˣ (G × SlitDual L) where
  contMDiff_smul :=
    (contMDiff_fst.comp contMDiff_snd).prodMk
      (contMDiff_fst.smul (contMDiff_snd.comp contMDiff_snd))

scoped instance instContMDiffConstSMulUnitsProdSlitDual
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG) (G : Type*) [TopologicalSpace G] [ChartedSpace HG G]
    (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] :
    ContMDiffConstSMul (IG.prod 𝓘(ℝ, L →L[ℝ] ℝ)) ∞ ℝˣ (G × SlitDual L) :=
  ⟨fun s ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) s⟩

/-- Left-multiplication `G`-action `h • (g, α) = (h * g, α)` on `G × SlitDual L`. -/
scoped instance instMulActionProdSlitDual (G L : Type*) [Monoid G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] :
    MulAction G (G × SlitDual L) where
  smul h p := (h * p.1, p.2)
  one_smul _ := Prod.ext (one_mul _) rfl
  mul_smul _ _ _ := Prod.ext (mul_assoc _ _ _) rfl

@[simp] theorem prodSlitDual_std_smul {G L : Type*} [Monoid G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (h : G) (p : G × SlitDual L) :
    h • p = (h * p.1, p.2) := rfl

scoped instance instContMDiffSMulProdSlitDual
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG) (G : Type*) [TopologicalSpace G] [ChartedSpace HG G]
    [Group G] [ContMDiffMul IG ∞ G] (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] :
    ContMDiffSMul IG (IG.prod 𝓘(ℝ, L →L[ℝ] ℝ)) ∞ G (G × SlitDual L) where
  contMDiff_smul :=
    (contMDiff_fst.mul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)

scoped instance instContMDiffConstSMulProdSlitDual
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG) (G : Type*) [TopologicalSpace G] [ChartedSpace HG G]
    [Group G] [ContMDiffMul IG ∞ G] (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] :
    ContMDiffConstSMul (IG.prod 𝓘(ℝ, L →L[ℝ] ℝ)) ∞ G (G × SlitDual L) :=
  ⟨fun h ↦ ContMDiffSMul.contMDiff_const_smul (I := IG) h⟩

/-- Left-multiplication `G`-action `h • (g, p) = (h * g, p)` on `G × ProjDual L`. -/
scoped instance instMulActionProdProjDual (G L : Type*) [Monoid G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] :
    MulAction G (G × ProjDual L) where
  smul h q := (h * q.1, q.2)
  one_smul _ := Prod.ext (one_mul _) rfl
  mul_smul _ _ _ := Prod.ext (mul_assoc _ _ _) rfl

@[simp] theorem prodProjDual_std_smul {G L : Type*} [Monoid G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (h : G) (q : G × ProjDual L) :
    h • q = (h * q.1, q.2) := rfl

scoped instance instContMDiffSMulProdProjDual
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG) (G : Type*) [TopologicalSpace G] [ChartedSpace HG G]
    [Group G] [ContMDiffMul IG ∞ G] (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] [Nontrivial L] :
    ContMDiffSMul IG (IG.prod 𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ)) ∞
      G (G × ProjDual L) where
  contMDiff_smul :=
    (contMDiff_fst.mul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)

scoped instance instContMDiffConstSMulProdProjDual
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG) (G : Type*) [TopologicalSpace G] [ChartedSpace HG G]
    [Group G] [ContMDiffMul IG ∞ G] (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] [Nontrivial L] :
    ContMDiffConstSMul (IG.prod 𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ)) ∞
      G (G × ProjDual L) :=
  ⟨fun h ↦ ContMDiffSMul.contMDiff_const_smul (I := IG) h⟩

end LieGroupLeftTriv

open scoped LieGroupLeftTriv

/-- Helper to construct a global `SmoothPrincipalQuotient` from a global smooth section `σ` and
equivariance map `τ`. -/
@[expose] def mkLieGlobalQuotient
    {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
    [MulAction G P]
    (proj : P → K) (hproj : ContMDiff IP IK ∞ proj)
    (hproj_smul : ∀ (g : G) (x : P), proj (g • x) = proj x)
    (hfree : ∀ {g₁ g₂ : G} {x : P}, g₁ • x = g₂ • x → g₁ = g₂)
    (σ : K → P) (hσ : ContMDiff IK IP ∞ σ) (hproj_σ : ∀ k : K, proj (σ k) = k)
    (τ : P → G) (hτ : ContMDiff IP IG ∞ τ) (hτ_mul : ∀ x : P, τ x • σ (proj x) = x) :
    SmoothPrincipalQuotient IG G IP P IK K where
  proj := proj
  contMDiff_proj := hproj
  surjective_proj k := ⟨σ k, hproj_σ k⟩
  proj_smul := hproj_smul
  exists_smul_eq {x y} h :=
    ⟨τ y * (τ x)⁻¹, by rw [mul_smul, inv_smul_eq_iff.mpr (hτ_mul x).symm, h, hτ_mul y]⟩
  smul_injective := hfree
  exists_local_section k₀ :=
    ⟨Set.univ, σ, isOpen_univ, Set.mem_univ k₀, hσ.contMDiffOn, fun k _ ↦ hproj_σ k,
      τ, hτ.contMDiffOn, fun x _ ↦ hτ_mul x⟩

/-- Continuous linear map identifying `(EG →L[ℝ] ℝ)` with the dual of
`NormedGroupLieAlgebra IG G`. -/
@[expose] def dualModelToLieDual
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG) (G : Type*) [TopologicalSpace G] [ChartedSpace HG G]
    [Group G] :
    (EG →L[ℝ] ℝ) →L[ℝ] (NormedGroupLieAlgebra IG G →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (NormedGroupLieAlgebra IG G) EG ℝ).flip
    (NormedGroupLieAlgebra.toModelCLE (IG := IG) (G := G)).toContinuousLinearMap

private lemma dualModelToLieDual_apply
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG) (G : Type*) [TopologicalSpace G] [ChartedSpace HG G]
    [Group G] (ν : EG →L[ℝ] ℝ) (ξ : NormedGroupLieAlgebra IG G) :
    dualModelToLieDual IG G ν ξ = ν (NormedGroupLieAlgebra.toModelCLE ξ) := rfl

section LeftTrivializationDiffeo

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]

omit [FiniteDimensional ℝ EG] in
private lemma contMDiff_mk_one :
    ContMDiff 𝓘(ℝ, EG →L[ℝ] ℝ) (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) ∞
      (fun ν : EG →L[ℝ] ℝ ↦
        (TotalSpace.mk' (EG →L[ℝ] ℝ) (1 : G)
          (ν ∘L (tangentSpaceCastModel IG (1 : G)).toContinuousLinearMap) :
          CotangentBundle IG G)) := by
  intro ν₀
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_const, ?_⟩
  have heq : (fun ν : EG →L[ℝ] ℝ ↦
      (trivializationAt (EG →L[ℝ] ℝ) (fun x : G ↦ TangentSpace IG x →L[ℝ] ℝ) (1 : G)
        (TotalSpace.mk' (EG →L[ℝ] ℝ) (1 : G)
          (ν ∘L (tangentSpaceCastModel IG (1 : G)).toContinuousLinearMap))).2) = id := by
    funext ν
    rw [CotangentBundle.trivializationAt_mk_snd]
    ext v
    simp only [ContinuousLinearMap.comp_apply, TauCeti.Manifold.symmL_trivializationAt_self,
      id_eq]
    rfl
  rw [heq]
  exact contMDiffAt_id

/-- Left-trivialization covector map sending `α_g ∈ T*_g G` to `α_g ∘ d(L_g)_1 ∈ 𝔤*`. -/
@[expose] def leftTrivCovectorMap (z : CotangentBundle IG G) :
    NormedGroupLieAlgebra IG G →L[ℝ] ℝ :=
  { toFun := fun ξ ↦ z.2 (mfderiv IG IG (z.proj * ·) (1 : G) ξ.val)
    map_add' := fun ξ₁ ξ₂ ↦ by
      let A : TangentSpace IG z.proj := mfderiv IG IG (z.proj * ·) (1 : G) ξ₁.val
      let B : TangentSpace IG z.proj := mfderiv IG IG (z.proj * ·) (1 : G) ξ₂.val
      have h1 : mfderiv IG IG (z.proj * ·) (1 : G) (ξ₁.val + ξ₂.val) = A + B :=
        map_add _ _ _
      change z.2 (mfderiv IG IG (z.proj * ·) (1 : G) (ξ₁.val + ξ₂.val)) = z.2 A + z.2 B
      rw [h1, map_add]
    map_smul' := fun r ξ ↦ by
      let A : TangentSpace IG z.proj := mfderiv IG IG (z.proj * ·) (1 : G) ξ.val
      have h1 : mfderiv IG IG (z.proj * ·) (1 : G) (r • ξ.val) = r • A :=
        map_smul _ _ _
      change z.2 (mfderiv IG IG (z.proj * ·) (1 : G) (r • ξ.val)) = r * z.2 A
      rw [h1, map_smul, smul_eq_mul]
    cont := LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun ξ : NormedGroupLieAlgebra IG G ↦
            z.2 (mfderiv IG IG (z.proj * ·) (1 : G) ξ.val)
         map_add' := fun ξ₁ ξ₂ ↦ by
           let A : TangentSpace IG z.proj := mfderiv IG IG (z.proj * ·) (1 : G) ξ₁.val
           let B : TangentSpace IG z.proj := mfderiv IG IG (z.proj * ·) (1 : G) ξ₂.val
           have h1 : mfderiv IG IG (z.proj * ·) (1 : G) (ξ₁.val + ξ₂.val) = A + B :=
             map_add _ _ _
           change z.2 (mfderiv IG IG (z.proj * ·) (1 : G) (ξ₁.val + ξ₂.val)) = z.2 A + z.2 B
           rw [h1, map_add]
         map_smul' := fun r ξ ↦ by
           let A : TangentSpace IG z.proj := mfderiv IG IG (z.proj * ·) (1 : G) ξ.val
           have h1 : mfderiv IG IG (z.proj * ·) (1 : G) (r • ξ.val) = r • A :=
             map_smul _ _ _
           change z.2 (mfderiv IG IG (z.proj * ·) (1 : G) (r • ξ.val)) = r * z.2 A
           rw [h1, map_smul, smul_eq_mul] } :
          NormedGroupLieAlgebra IG G →ₗ[ℝ] ℝ) }

theorem contMDiff_leftTriv_snd :
    ContMDiff (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) 𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ) ∞
      (leftTrivCovectorMap (IG := IG) (G := G)) := by
  let ψ : CotangentBundle IG G → CotangentBundle IG G := fun z ↦
    (TotalSpace.mk' (EG →L[ℝ] ℝ) (1 : G) (z.2 ∘L mfderiv IG IG (z.proj * ·) (1 : G)) :
      CotangentBundle IG G)
  have hψ : ContMDiff (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) ∞ ψ := by
    intro z₀
    have hmul : ContMDiff ((IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)).prod IG) IG ∞
        (Function.uncurry fun (z : CotangentBundle IG G) (h : G) ↦ z.proj * h) :=
      (contMDiff_proj _ |>.comp contMDiff_fst).mul contMDiff_snd
    simpa [ψ] using CotangentBundle.contMDiffAt_mk_comp_mfderiv_uncurry
      (X := CotangentBundle IG G) (Ψ := id) (g := fun _ ↦ (1 : G))
      (f := fun z h ↦ z.proj * h) (fun z ↦ (mul_one z.proj).symm) contMDiffAt_id
      contMDiffAt_const (hmul (z₀, 1)) (le_rfl)
  have heq : (leftTrivCovectorMap (IG := IG) (G := G)) =
      fun z ↦ dualModelToLieDual IG G
        ((trivializationAt (EG →L[ℝ] ℝ) (fun x : G ↦ TangentSpace IG x →L[ℝ] ℝ) (1 : G)
          (ψ z)).2) := by
    ext z ξ
    rw [CotangentBundle.trivializationAt_mk_snd]
    simp only [dualModelToLieDual_apply, leftTrivCovectorMap,
      NormedGroupLieAlgebra.toModelCLE, NormedGroupLieAlgebra.toModelLinearMap,
      ContinuousLinearMap.comp_apply, TauCeti.Manifold.symmL_trivializationAt_self]
    rfl
  rw [heq]
  intro z₀
  have htriv : ContMDiffAt (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) 𝓘(ℝ, EG →L[ℝ] ℝ) ∞
      (fun z ↦ (trivializationAt (EG →L[ℝ] ℝ) (fun x : G ↦ TangentSpace IG x →L[ℝ] ℝ) (1 : G)
        (ψ z)).2) z₀ :=
    (Bundle.contMDiffAt_totalSpace_iff.mp (hψ z₀)).2
  exact (dualModelToLieDual IG G).contDiff.contMDiff.contMDiffAt.comp z₀ htriv

/-- Identify a continuous linear functional `ν : NormedGroupLieAlgebra IG G →L[ℝ] ℝ` with an
element of `Module.Dual ℝ (GroupLieAlgebra IG G)`. -/
@[expose] def toDualGroupLie (ν : NormedGroupLieAlgebra IG G →L[ℝ] ℝ) :
    Module.Dual ℝ (GroupLieAlgebra IG G) where
  toFun x := ν ⟨x⟩
  map_add' x y := by
    change ν (⟨x⟩ + ⟨y⟩) = ν ⟨x⟩ + ν ⟨y⟩
    exact map_add ν ⟨x⟩ ⟨y⟩
  map_smul' r x := by
    change ν (r • ⟨x⟩) = r • ν ⟨x⟩
    exact map_smul ν r ⟨x⟩

variable (IG G) in
/-- Smooth **left-trivialization diffeomorphism** `T*G ≃ₘ G × 𝔤*` sending `α_g` to
`(g, α_g ∘ d(L_g)_1)` with inverse `(g, ν) ↦ ν.leftInvariantCovector g = g • ν`. -/
@[expose] def cotangentLieGroupDiffeo :
    CotangentBundle IG G ≃ₘ⟮IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ),
        IG.prod 𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ)⟯
      (G × (NormedGroupLieAlgebra IG G →L[ℝ] ℝ)) where
  toFun z := (z.proj, leftTrivCovectorMap z)
  invFun p := (toDualGroupLie p.2).leftInvariantCovector p.1
  left_inv z := by
    dsimp only
    apply CotangentBundle.ext (Module.Dual.proj_leftInvariantCovector _ z.proj)
    intro v
    let v' : TangentSpace IG z.proj := v
    change ((toDualGroupLie (leftTrivCovectorMap z)).leftInvariantCovector z.proj).2 v' =
      z.2 v'
    rw [Module.Dual.leftInvariantCovector_snd_apply]
    let ξ : GroupLieAlgebra IG G := mfderiv IG IG (z.proj⁻¹ * ·) z.proj v'
    change z.2 (mfderiv IG IG (z.proj * ·) 1 ξ) = z.2 v'
    rw [← GroupLieAlgebra.mulInvariantVectorField_apply]
    exact congrArg z.2 (TauCeti.mulInvariantVectorField_mfderiv_inv_mul v')
  right_inv p := by
    dsimp only
    refine Prod.ext (Module.Dual.proj_leftInvariantCovector _ p.1) ?_
    ext ξ
    change ((toDualGroupLie p.2).leftInvariantCovector p.1).2
      (mfderiv IG IG (((toDualGroupLie p.2).leftInvariantCovector p.1).proj * ·) 1 ξ.val) = p.2 ξ
    have h1 := Module.Dual.leftInvariantCovector_snd_apply (toDualGroupLie p.2) p.1
      (mulInvariantVectorField ξ.val p.1)
    rw [TauCeti.mfderiv_inv_mul_mulInvariantVectorField] at h1
    refine Eq.trans (congrArg (((toDualGroupLie p.2).leftInvariantCovector p.1).2) ?_) h1
    rw [← GroupLieAlgebra.mulInvariantVectorField_apply]
    exact eq_of_heq (by rw [Module.Dual.proj_leftInvariantCovector])
  contMDiff_toFun := (contMDiff_proj _).prodMk contMDiff_leftTriv_snd
  contMDiff_invFun := by
    let invL : (NormedGroupLieAlgebra IG G →L[ℝ] ℝ) →L[ℝ] (EG →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ EG (NormedGroupLieAlgebra IG G) ℝ).flip
        NormedGroupLieAlgebra.toModelCLE.symm.toContinuousLinearMap
    let Ψ : G × (NormedGroupLieAlgebra IG G →L[ℝ] ℝ) → CotangentBundle IG G := fun p ↦
      TotalSpace.mk' (EG →L[ℝ] ℝ) (1 : G)
        ((invL p.2) ∘L (tangentSpaceCastModel IG (1 : G)).toContinuousLinearMap)
    have hΨ : ContMDiff (IG.prod 𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ))
        (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) ∞ Ψ :=
      contMDiff_mk_one.comp (invL.contDiff.contMDiff.comp contMDiff_snd)
    have heq : (fun p : G × (NormedGroupLieAlgebra IG G →L[ℝ] ℝ) ↦
        (toDualGroupLie p.2).leftInvariantCovector p.1) =
        fun p ↦ (TotalSpace.mk' (EG →L[ℝ] ℝ) p.1
          ((Ψ p).2 ∘L mfderiv IG IG (p.1⁻¹ * ·) p.1) : CotangentBundle IG G) := by
      funext p
      refine CotangentBundle.ext (Module.Dual.proj_leftInvariantCovector _ p.1) fun v ↦ ?_
      let v' : TangentSpace IG p.1 := v
      change ((toDualGroupLie p.2).leftInvariantCovector p.1).2 v' =
        (Ψ p).2 (mfderiv IG IG (p.1⁻¹ * ·) p.1 v')
      rw [Module.Dual.leftInvariantCovector_snd_apply]
      rfl
    intro p₀
    change ContMDiffAt (IG.prod 𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ))
      (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) ∞
      (fun p ↦ (toDualGroupLie p.2).leftInvariantCovector p.1) p₀
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (Filter.Eventually.of_forall fun p ↦
      congrFun heq p)
    have hmul : ContMDiff ((IG.prod 𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ)).prod IG) IG ∞
        (Function.uncurry fun (p : G × (NormedGroupLieAlgebra IG G →L[ℝ] ℝ)) (h : G) ↦
          p.1⁻¹ * h) :=
      ((contMDiff_inv IG ∞).comp (contMDiff_fst.comp contMDiff_fst)).mul contMDiff_snd
    exact CotangentBundle.contMDiffAt_mk_comp_mfderiv_uncurry
      (X := G × (NormedGroupLieAlgebra IG G →L[ℝ] ℝ)) (Ψ := Ψ) (g := Prod.fst)
      (f := fun p h ↦ p.1⁻¹ * h) (fun p ↦ (inv_mul_cancel p.1).symm) (hΨ p₀)
      (contMDiff_fst p₀) (hmul (p₀, p₀.1)) le_rfl

@[simp] theorem cotangentLieGroupDiffeo_apply_fst (z : CotangentBundle IG G) :
    (cotangentLieGroupDiffeo IG G z).1 = z.proj := rfl

@[simp] theorem cotangentLieGroupDiffeo_apply_snd (z : CotangentBundle IG G)
    (ξ : NormedGroupLieAlgebra IG G) :
    (cotangentLieGroupDiffeo IG G z).2 ξ = z.2 (mfderiv IG IG (z.proj * ·) (1 : G) ξ.val) := rfl

theorem leftTriv_snd_ne_zero_iff (z : CotangentBundle IG G) :
    leftTrivCovectorMap z ≠ 0 ↔ z.2 ≠ 0 := by
  constructor
  · intro h hz
    apply h
    ext ξ
    change z.2 (mfderiv IG IG (z.proj * ·) (1 : G) ξ.val) = 0
    rw [hz]
    rfl
  · intro hz h0
    apply hz
    have hlinv := (cotangentLieGroupDiffeo IG G).left_inv z
    have hz_eq : z = (0 : Module.Dual ℝ (GroupLieAlgebra IG G)).leftInvariantCovector z.proj := by
      have h1 : (cotangentLieGroupDiffeo IG G z).2 = 0 := h0
      have h2 : (cotangentLieGroupDiffeo IG G).symm (z.proj, 0) = z := by
        rw [← h1]; exact hlinv
      conv_lhs => rw [← h2]
      change (toDualGroupLie (0 : NormedGroupLieAlgebra IG G →L[ℝ] ℝ)).leftInvariantCovector
          z.proj = _
      have heq : toDualGroupLie (0 : NormedGroupLieAlgebra IG G →L[ℝ] ℝ) = 0 := by
        ext x; rfl
      rw [heq]
    ext v
    let v' : TangentSpace IG z.proj := v
    change z.2 v' = 0
    rw [hz_eq]
    rw [Module.Dual.leftInvariantCovector_snd_apply]
    rfl

theorem leftInvariantCovector_snd_ne_zero {g : G}
    {α : SlitDual (NormedGroupLieAlgebra IG G)} :
    ((toDualGroupLie α.val).leftInvariantCovector g).2 ≠ 0 := by
  intro h0
  apply α.ne_zero
  ext ξ
  let v : TangentSpace IG g := mulInvariantVectorField ξ.val g
  have h1 : ((toDualGroupLie α.val).leftInvariantCovector g).2 v = 0 :=
    DFunLike.congr_fun h0 v
  rw [Module.Dual.leftInvariantCovector_snd_apply,
    TauCeti.mfderiv_inv_mul_mulInvariantVectorField] at h1
  simpa [toDualGroupLie] using h1

variable (IG G) in
/-- Smooth **`ℝˣ`-equivariant and `G`-equivariant left-trivialization diffeomorphism**
`SlitCotangent IG G ≃ₘ G × SlitDual (NormedGroupLieAlgebra IG G)` sending `α_g` to
`(g, α_g ∘ d(L_g)_1)`. -/
@[expose] def slitCotangentLieGroupDiffeo :
    SlitCotangent IG G ≃ₘ⟮IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ),
        IG.prod 𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ)⟯
      (G × SlitDual (NormedGroupLieAlgebra IG G)) where
  toFun z :=
    (z.val.proj, ⟨leftTrivCovectorMap z.val, (leftTriv_snd_ne_zero_iff z.val).mpr z.ne_zero⟩)
  invFun p :=
    ⟨(toDualGroupLie p.2.val).leftInvariantCovector p.1, leftInvariantCovector_snd_ne_zero⟩
  left_inv z := SlitCotangent.ext ((cotangentLieGroupDiffeo IG G).left_inv z.val)
  right_inv p := by
    ext1
    · exact Module.Dual.proj_leftInvariantCovector _ p.1
    · apply SlitDual.ext
      exact congrArg Prod.snd ((cotangentLieGroupDiffeo IG G).right_inv (p.1, p.2.val))
  contMDiff_toFun :=
    (contMDiff_proj _ |>.comp SlitCotangent.contMDiff_val).prodMk
      (SlitDual.contMDiff_iff.mpr (contMDiff_leftTriv_snd.comp SlitCotangent.contMDiff_val))
  contMDiff_invFun := by
    refine SlitCotangent.contMDiff_iff.mpr ?_
    change ContMDiff (IG.prod 𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ))
      (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) ∞
      ((cotangentLieGroupDiffeo IG G).symm ∘ (fun p : G × SlitDual (NormedGroupLieAlgebra IG G) ↦
        (p.1, p.2.val)))
    exact (cotangentLieGroupDiffeo IG G).symm.contMDiff.comp
      (contMDiff_fst.prodMk (SlitDual.contMDiff_val.comp contMDiff_snd))

@[simp] theorem slitCotangentLieGroupDiffeo_apply_fst (z : SlitCotangent IG G) :
    (slitCotangentLieGroupDiffeo IG G z).1 = z.val.proj := rfl

@[simp] theorem slitCotangentLieGroupDiffeo_apply_snd_apply (z : SlitCotangent IG G)
    (ξ : NormedGroupLieAlgebra IG G) :
    (slitCotangentLieGroupDiffeo IG G z).2.val ξ =
      z.val.2 (mfderiv IG IG (z.val.proj * ·) (1 : G) ξ.val) := rfl

@[simp] theorem slitCotangentLieGroupDiffeo_units_smul (s : ℝˣ) (z : SlitCotangent IG G) :
    slitCotangentLieGroupDiffeo IG G (s • z) = s • slitCotangentLieGroupDiffeo IG G z := by
  ext1
  · simp [SlitCotangent.val_units_smul]
  · apply SlitDual.ext; ext ξ
    simp only [LieGroupLeftTriv.prodSlitDual_units_smul, SlitDual.val_smul, smul_apply,
      smul_eq_mul, slitCotangentLieGroupDiffeo_apply_snd_apply]
    rfl

@[simp] theorem slitCotangentLieGroupDiffeo_std_smul (h : G) (z : SlitCotangent IG G) :
    slitCotangentLieGroupDiffeo IG G (h • z) = h • slitCotangentLieGroupDiffeo IG G z := by
  let p := slitCotangentLieGroupDiffeo IG G z
  have hz : z = (slitCotangentLieGroupDiffeo IG G).symm p :=
    ((slitCotangentLieGroupDiffeo IG G).left_inv z).symm
  have hsmul : h • z = (slitCotangentLieGroupDiffeo IG G).symm (h * p.1, p.2) := by
    apply SlitCotangent.ext
    rw [LieGroupLeftTriv.slitCotangent_std_smul_val, hz]
    change h • (toDualGroupLie p.2.val).leftInvariantCovector p.1 =
      (toDualGroupLie p.2.val).leftInvariantCovector (h * p.1)
    exact (Module.Dual.leftInvariantCovector_mul (toDualGroupLie p.2.val) h p.1).symm
  rw [hsmul, Diffeomorph.apply_symm_apply]
  rfl

end LeftTrivializationDiffeo

section LeftTrivializationReduction

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [FiniteDimensional ℝ EG] [Nontrivial EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]

variable (IG G) in
/-- Smooth principal `ℝˣ`-quotient `(G × SlitDual 𝔤) → (G × ProjDual 𝔤)`. -/
@[expose] def prodSlitDualToProj :
    SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ
      (IG.prod 𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ))
      (G × SlitDual (NormedGroupLieAlgebra IG G))
      (IG.prod 𝓘(ℝ, Fin (Module.finrank ℝ (NormedGroupLieAlgebra IG G →L[ℝ] ℝ) - 1) → ℝ))
      (G × ProjDual (NormedGroupLieAlgebra IG G)) where
  proj p := (p.1, (projDualQuotient (NormedGroupLieAlgebra IG G)).proj p.2)
  contMDiff_proj :=
    contMDiff_fst.prodMk
      ((projDualQuotient (NormedGroupLieAlgebra IG G)).contMDiff_proj.comp contMDiff_snd)
  surjective_proj q := by
    obtain ⟨α, hα⟩ := (projDualQuotient (NormedGroupLieAlgebra IG G)).surjective_proj q.2
    exact ⟨(q.1, α), Prod.ext rfl hα⟩
  proj_smul s p :=
    Prod.ext rfl ((projDualQuotient (NormedGroupLieAlgebra IG G)).proj_smul s p.2)
  exists_smul_eq {p₁ p₂} h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨s, hs⟩ := (projDualQuotient (NormedGroupLieAlgebra IG G)).exists_smul_eq h2
    exact ⟨s, Prod.ext h1 hs⟩
  smul_injective {s₁ s₂ p} h :=
    (projDualQuotient (NormedGroupLieAlgebra IG G)).smul_injective (Prod.mk.inj h).2
  exists_local_section q₀ := by
    let qP := projDualQuotient (NormedGroupLieAlgebra IG G)
    obtain ⟨U₂, σ₂, hU₂, hq₀₂, hσ₂, hproj_σ₂, τ₂, hτ₂, hτ₂_mul⟩ :=
      qP.exists_local_section q₀.2
    refine ⟨Set.univ ×ˢ U₂, fun q ↦ (q.1, σ₂ q.2), isOpen_univ.prod hU₂, ⟨trivial, hq₀₂⟩,
      ?_, ?_, fun p ↦ τ₂ p.2, ?_, ?_⟩
    · intro q hq
      exact (contMDiffAt_fst.prodMk ((hσ₂ q.2 hq.2).contMDiffAt
        (hU₂.mem_nhds hq.2) |>.comp q contMDiffAt_snd)).contMDiffWithinAt
    · intro q hq
      exact Prod.ext rfl (hproj_σ₂ q.2 hq.2)
    · exact hτ₂.comp contMDiff_snd.contMDiffOn (fun _ hp ↦ hp.2)
    · intro p hp
      exact Prod.ext rfl (hτ₂_mul p.2 hp.2)

omit [LieGroup IG ∞ G] in
@[simp] theorem prodSlitDualToProj_proj (p : G × SlitDual (NormedGroupLieAlgebra IG G)) :
    (prodSlitDualToProj IG G).proj p =
      (p.1, (projDualQuotient (NormedGroupLieAlgebra IG G)).proj p.2) := rfl

variable (IG G) in
/-- Global projective cotangent scaling quotient `SlitCotangent IG G → G × ProjDual 𝔤` induced
by `slitCotangentLieGroupDiffeo`. -/
@[expose] def slitCotangentLieGroupToProj :
    SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ
      (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) (SlitCotangent IG G)
      (IG.prod 𝓘(ℝ, Fin (Module.finrank ℝ (NormedGroupLieAlgebra IG G →L[ℝ] ℝ) - 1) → ℝ))
      (G × ProjDual (NormedGroupLieAlgebra IG G)) where
  proj z := (prodSlitDualToProj IG G).proj (slitCotangentLieGroupDiffeo IG G z)
  contMDiff_proj :=
    (prodSlitDualToProj IG G).contMDiff_proj.comp (slitCotangentLieGroupDiffeo IG G).contMDiff
  surjective_proj q := by
    obtain ⟨p, hp⟩ := (prodSlitDualToProj IG G).surjective_proj q
    refine ⟨(slitCotangentLieGroupDiffeo IG G).symm p, ?_⟩
    dsimp only
    rw [Diffeomorph.apply_symm_apply, hp]
  proj_smul s z := by
    rw [slitCotangentLieGroupDiffeo_units_smul, (prodSlitDualToProj IG G).proj_smul]
  exists_smul_eq {z₁ z₂} h := by
    obtain ⟨s, hs⟩ := (prodSlitDualToProj IG G).exists_smul_eq h
    refine ⟨s, (slitCotangentLieGroupDiffeo IG G).injective ?_⟩
    change slitCotangentLieGroupDiffeo IG G (s • z₁) = slitCotangentLieGroupDiffeo IG G z₂
    rw [slitCotangentLieGroupDiffeo_units_smul, hs]
  smul_injective {s₁ s₂ z} h := by
    have h1 :
        s₁ • slitCotangentLieGroupDiffeo IG G z = s₂ • slitCotangentLieGroupDiffeo IG G z := by
      rw [← slitCotangentLieGroupDiffeo_units_smul, ← slitCotangentLieGroupDiffeo_units_smul]
      exact congrArg (slitCotangentLieGroupDiffeo IG G) h
    exact (prodSlitDualToProj IG G).smul_injective h1
  exists_local_section q₀ := by
    obtain ⟨U, σ, hU, hq₀, hσ, hproj_σ, τ, hτ, hτ_mul⟩ :=
      (prodSlitDualToProj IG G).exists_local_section q₀
    refine ⟨U, (slitCotangentLieGroupDiffeo IG G).symm ∘ σ, hU, hq₀,
      (slitCotangentLieGroupDiffeo IG G).symm.contMDiff.comp_contMDiffOn hσ,
      fun q hq ↦ ?_, τ ∘ slitCotangentLieGroupDiffeo IG G,
      hτ.comp (slitCotangentLieGroupDiffeo IG G).contMDiff.contMDiffOn (fun _ hx ↦ hx),
      fun z hz ↦ ?_⟩
    · dsimp only [Function.comp_apply]
      rw [Diffeomorph.apply_symm_apply]
      exact hproj_σ q hq
    · apply (slitCotangentLieGroupDiffeo IG G).injective
      change slitCotangentLieGroupDiffeo IG G
          (τ (slitCotangentLieGroupDiffeo IG G z) •
            (slitCotangentLieGroupDiffeo IG G).symm
              (σ ((prodSlitDualToProj IG G).proj (slitCotangentLieGroupDiffeo IG G z)))) =
        slitCotangentLieGroupDiffeo IG G z
      rw [slitCotangentLieGroupDiffeo_units_smul, Diffeomorph.apply_symm_apply]
      exact hτ_mul _ hz

@[simp] theorem slitCotangentLieGroupToProj_proj (z : SlitCotangent IG G) :
    (slitCotangentLieGroupToProj IG G).proj z =
      (z.val.proj, (projDualQuotient (NormedGroupLieAlgebra IG G)).proj
        (slitCotangentLieGroupDiffeo IG G z).2) := rfl

omit [Nontrivial EG] in
variable (IG G) in
/-- Smooth principal `G`-quotient `(G × SlitDual 𝔤) → SlitDual 𝔤` via `Prod.snd`. -/
@[expose] def prodSlitDualStdQuotient :
    SmoothPrincipalQuotient IG G
      (IG.prod 𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ))
      (G × SlitDual (NormedGroupLieAlgebra IG G))
      𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ) (SlitDual (NormedGroupLieAlgebra IG G)) :=
  mkLieGlobalQuotient Prod.snd contMDiff_snd (fun _ _ ↦ rfl)
    (fun {_ _ _} h ↦ mul_right_cancel (Prod.mk.inj h).1)
    (fun α ↦ (1, α)) (contMDiff_const.prodMk contMDiff_id) (fun _ ↦ rfl)
    Prod.fst contMDiff_fst (fun p ↦ Prod.ext (mul_one p.1) rfl)

omit [FiniteDimensional ℝ EG] [Nontrivial EG] [LieGroup IG ∞ G] in
@[simp] theorem prodSlitDualStdQuotient_proj (p : G × SlitDual (NormedGroupLieAlgebra IG G)) :
    (prodSlitDualStdQuotient IG G).proj p = p.2 := rfl

omit [Nontrivial EG] in
variable (IG G) in
/-- Global standard `G`-quotient `SlitCotangent IG G → SlitDual 𝔤` sending
`α_g ↦ α_g ∘ d(L_g)_1`. -/
@[expose] def slitCotangentLieGroupStdQuotient :
    SmoothPrincipalQuotient IG G
      (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) (SlitCotangent IG G)
      𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ) (SlitDual (NormedGroupLieAlgebra IG G)) where
  proj z := (slitCotangentLieGroupDiffeo IG G z).2
  contMDiff_proj := contMDiff_snd.comp (slitCotangentLieGroupDiffeo IG G).contMDiff
  surjective_proj α := ⟨(slitCotangentLieGroupDiffeo IG G).symm (1, α),
    congrArg Prod.snd (Diffeomorph.apply_symm_apply _ (1, α))⟩
  proj_smul h z := by rw [slitCotangentLieGroupDiffeo_std_smul]; rfl
  exists_smul_eq {z₁ z₂} h := by
    let p₁ := slitCotangentLieGroupDiffeo IG G z₁
    let p₂ := slitCotangentLieGroupDiffeo IG G z₂
    refine ⟨p₂.1 * p₁.1⁻¹, (slitCotangentLieGroupDiffeo IG G).injective ?_⟩
    change slitCotangentLieGroupDiffeo IG G ((p₂.1 * p₁.1⁻¹) • z₁) = p₂
    rw [slitCotangentLieGroupDiffeo_std_smul]
    exact Prod.ext (inv_mul_cancel_right p₂.1 p₁.1) h
  smul_injective {h₁ h₂ z} h := by
    have heq :
        h₁ • slitCotangentLieGroupDiffeo IG G z = h₂ • slitCotangentLieGroupDiffeo IG G z := by
      rw [← slitCotangentLieGroupDiffeo_std_smul, ← slitCotangentLieGroupDiffeo_std_smul]
      exact congrArg (slitCotangentLieGroupDiffeo IG G) h
    exact mul_right_cancel (Prod.mk.inj heq).1
  exists_local_section α₀ := by
    let σ : SlitDual (NormedGroupLieAlgebra IG G) → SlitCotangent IG G :=
      fun α ↦ (slitCotangentLieGroupDiffeo IG G).symm (1, α)
    let τ : SlitCotangent IG G → G := fun z ↦ z.val.proj
    refine ⟨Set.univ, σ, isOpen_univ, Set.mem_univ α₀,
      ((slitCotangentLieGroupDiffeo IG G).symm.contMDiff.comp
        (contMDiff_const.prodMk contMDiff_id)).contMDiffOn,
      fun α _ ↦ congrArg Prod.snd (Diffeomorph.apply_symm_apply _ (1, α)), τ,
      (contMDiff_proj _ |>.comp SlitCotangent.contMDiff_val).contMDiffOn, fun z _ ↦ ?_⟩
    apply (slitCotangentLieGroupDiffeo IG G).injective
    change slitCotangentLieGroupDiffeo IG G
        (z.val.proj • (slitCotangentLieGroupDiffeo IG G).symm
          (1, (slitCotangentLieGroupDiffeo IG G z).2)) =
      slitCotangentLieGroupDiffeo IG G z
    rw [slitCotangentLieGroupDiffeo_std_smul, Diffeomorph.apply_symm_apply]
    exact Prod.ext (by simp [mul_one]) rfl

omit [Nontrivial EG] in
@[simp] theorem slitCotangentLieGroupStdQuotient_proj (z : SlitCotangent IG G) :
    (slitCotangentLieGroupStdQuotient IG G).proj z =
      (slitCotangentLieGroupDiffeo IG G z).2 := rfl

variable (IG G) in
/-- Smooth principal `G`-quotient `(G × ProjDual 𝔤) → ProjDual 𝔤` via `Prod.snd`. -/
@[expose] def prodProjDualStdQuotient :
    SmoothPrincipalQuotient IG G
      (IG.prod 𝓘(ℝ, Fin (Module.finrank ℝ (NormedGroupLieAlgebra IG G →L[ℝ] ℝ) - 1) → ℝ))
      (G × ProjDual (NormedGroupLieAlgebra IG G))
      𝓘(ℝ, Fin (Module.finrank ℝ (NormedGroupLieAlgebra IG G →L[ℝ] ℝ) - 1) → ℝ)
      (ProjDual (NormedGroupLieAlgebra IG G)) :=
  mkLieGlobalQuotient Prod.snd contMDiff_snd (fun _ _ ↦ rfl)
    (fun {_ _ _} h ↦ mul_right_cancel (Prod.mk.inj h).1)
    (fun p ↦ (1, p)) (contMDiff_const.prodMk contMDiff_id) (fun _ ↦ rfl)
    Prod.fst contMDiff_fst (fun q ↦ Prod.ext (mul_one q.1) rfl)

omit [LieGroup IG ∞ G] in
@[simp] theorem prodProjDualStdQuotient_proj
    (q : G × ProjDual (NormedGroupLieAlgebra IG G)) :
    (prodProjDualStdQuotient IG G).proj q = q.2 := rfl

omit [Nontrivial EG] in
variable (IG G) in
/-- Set-theoretic orbit quotient equivalence `(G × SlitDual 𝔤) / G ≃ SlitDual 𝔤`. -/
def orbitQuotientProdSlitDualEquiv :
    Quotient (MulAction.orbitRel G (G × SlitDual (NormedGroupLieAlgebra IG G))) ≃
      SlitDual (NormedGroupLieAlgebra IG G) where
  toFun := Quotient.lift Prod.snd fun _ _ ⟨_, hh⟩ ↦ hh ▸ rfl
  invFun α := ⟦(1, α)⟧
  left_inv := Quotient.ind fun p ↦ Quotient.sound ⟨p.1⁻¹, Prod.ext (inv_mul_cancel p.1) rfl⟩
  right_inv _ := rfl

variable (IG G) in
/-- Set-theoretic orbit quotient equivalence `(G × ProjDual 𝔤) / G ≃ ProjDual 𝔤`. -/
def orbitQuotientProdProjDualEquiv :
    Quotient (MulAction.orbitRel G (G × ProjDual (NormedGroupLieAlgebra IG G))) ≃
      ProjDual (NormedGroupLieAlgebra IG G) where
  toFun := Quotient.lift Prod.snd fun _ _ ⟨_, hh⟩ ↦ hh ▸ rfl
  invFun p := ⟦(1, p)⟧
  left_inv := Quotient.ind fun q ↦ Quotient.sound ⟨q.1⁻¹, Prod.ext (inv_mul_cancel q.1) rfl⟩
  right_inv _ := rfl

omit [FiniteDimensional ℝ EG] [Nontrivial EG] in
/-- Left-invariant vector field `Y(g) = d(L_g)_1 ξ` on `G` as a smooth vector field section. -/
@[expose] def mulInvariantVectorFieldSection (ξ : NormedGroupLieAlgebra IG G) :
    Cₛ^∞⟮IG; EG, (TangentSpace IG : G → Type _)⟯ where
  toFun := mulInvariantVectorField ξ.val
  contMDiff_toFun := contMDiff_mulInvariantVectorField_infty ξ.val

omit [FiniteDimensional ℝ EG] [Nontrivial EG] in
@[simp] theorem mulInvariantVectorFieldSection_apply (ξ : NormedGroupLieAlgebra IG G) (g : G) :
    mulInvariantVectorFieldSection ξ g = mulInvariantVectorField ξ.val g := rfl

omit [Nontrivial EG] in
/-- On `SlitCotangent IG G`, the fiberwise-linear Hamiltonian `Y^ℓ` of the left-invariant vector
field `Y(g) = d(L_g)_1 ξ` equals `ξ^ℓ` composed with the left-trivialization dual projection:
`Y^ℓ(g, α) = α(ξ)`. -/
theorem slitCotangentLinearFun_mulInvariant_eq (ξ : NormedGroupLieAlgebra IG G)
    (z : SlitCotangent IG G) :
    slitCotangentLinearFun (mulInvariantVectorFieldSection (IG := IG) (G := G) ξ) z =
      slitLinearFun ξ ((slitCotangentLieGroupStdQuotient IG G).proj z) := by
  simp [slitCotangentLinearFun_apply, slitLinearFun_apply,
    GroupLieAlgebra.mulInvariantVectorField_apply]

/-- **Commuting double quotient diagram** on `SlitCotangent IG G` with `G`-left-multiplication and
`ℝˣ`-scaling (`Equivalence.lean`, Section 6). -/
theorem slitCotangentLieGroup_commutingDoubleQuotient :
    CommutingDoubleQuotient
      (slitCotangentLieGroupStdQuotient IG G)
      (slitCotangentLieGroupToProj IG G)
      (projDualQuotient (NormedGroupLieAlgebra IG G))
      (prodProjDualStdQuotient IG G) where
  proj_std_smul_scale s z := by
    simp [slitCotangentLieGroupStdQuotient_proj, slitCotangentLieGroupDiffeo_units_smul]
  proj_scale_smul_std h z := by
    simp [slitCotangentLieGroupToProj_proj, slitCotangentLieGroupDiffeo_std_smul]

end LeftTrivializationReduction

section GlobalLieKirillovReduction

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [FiniteDimensional ℝ EG] [Nontrivial EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]

attribute [local instance] ContMDiffMul.boundarylessManifold

omit [FiniteDimensional ℝ EG] [Nontrivial EG] in
/-- Left-multiplication cotangent lift on `SlitCotangent IG G` preserves the canonical symplectic
form `slitCotangentSymplecticForm IG G`. -/
theorem mpullback_std_slitCotangentSymplecticForm (h : G) :
    SmoothForm.mpullback (fun z : SlitCotangent IG G ↦ h • z) (contMDiff_const_smul h)
        (slitCotangentSymplecticForm IG G) =
      slitCotangentSymplecticForm IG G := by
  rw [slitCotangentSymplecticForm_eq_mpullback,
    SmoothForm.mpullback_mpullback_of_comp_eq (contMDiff_const_smul h) SlitCotangent.contMDiff_val
      SlitCotangent.contMDiff_val (contMDiff_const_smul h) rfl,
    TauCeti.CotangentBundle.mpullback_smul_symplecticForm]

omit [Nontrivial EG] in
/-- Left-invariance of `Y^ℓ` for `Y = mulInvariantVectorFieldSection ξ` under cotangent-lifted
left multiplication on `SlitCotangent IG G`. -/
theorem slitCotangentLinearFun_mulInvariant_std_invariant
    (ξ : NormedGroupLieAlgebra IG G) (h : G) (z : SlitCotangent IG G) :
    slitCotangentLinearFun (mulInvariantVectorFieldSection (IG := IG) (G := G) ξ) (h • z) =
      slitCotangentLinearFun (mulInvariantVectorFieldSection (IG := IG) (G := G) ξ) z := by
  rw [slitCotangentLinearFun_mulInvariant_eq, slitCotangentLinearFun_mulInvariant_eq,
    slitCotangentLieGroupStdQuotient_proj, slitCotangentLieGroupStdQuotient_proj,
    slitCotangentLieGroupDiffeo_std_smul, LieGroupLeftTriv.prodSlitDual_std_smul]

/-- Symplectic `ℝˣ`-scaling action on `SlitCotangent IG G → G × ProjDual 𝔤` with left-invariant
linear Hamiltonian `Y^ℓ` (`main.tex:687-734`). -/
theorem isSymplecticScalingAction_slitCotangentLieGroup (ξ : NormedGroupLieAlgebra IG G) :
    let _ : T2Space G := IG.t2Space_of_lieGroup ∞
    IsSymplecticScalingAction (slitCotangentLieGroupToProj IG G) unitsRealCharacter
      (slitCotangentSymplecticForm IG G)
      (slitCotangentLinearFun (mulInvariantVectorFieldSection (IG := IG) (G := G) ξ)) where
  isSymplectic := isSymplectic_slitCotangentSymplecticForm IG G
  mpullback_symplectic s := by
    rw [unitsRealCharacter_eval]
    exact mpullback_units_slitCotangentSymplecticForm IG G s
  hamiltonian_mem := slitCotangentLinearFun_mem_units_homogeneousFunctions _

/-- Compatible `ℝˣ`-scaling and `G`-left-multiplication symmetries on `SlitCotangent IG G` for any
left-invariant linear Hamiltonian `Y^ℓ` (Examples 4.5, 5.6). -/
theorem compatibleSymmetries_slitCotangentLieGroup (ξ : NormedGroupLieAlgebra IG G) :
    let _ : T2Space G := IG.t2Space_of_lieGroup ∞
    CompatibleSymmetries (slitCotangentLieGroupStdQuotient IG G)
      (slitCotangentLieGroupToProj IG G) unitsRealCharacter
      (slitCotangentSymplecticForm IG G)
      (slitCotangentLinearFun (mulInvariantVectorFieldSection (IG := IG) (G := G) ξ)) where
  symplecticScaling := isSymplecticScalingAction_slitCotangentLieGroup ξ
  mpullback_std_symplectic := mpullback_std_slitCotangentSymplecticForm
  hamiltonian_std_invariant := slitCotangentLinearFun_mulInvariant_std_invariant ξ
  smul_comm h s z := smul_comm h s z

omit [Nontrivial EG] in
/-- The Lie bracket of two left-invariant vector fields on `G` is the left-invariant vector field
of their Lie bracket in `NormedGroupLieAlgebra IG G`. -/
theorem mlieBracketSection_mulInvariant (ξ₁ ξ₂ : NormedGroupLieAlgebra IG G) :
    mlieBracketSection (mulInvariantVectorFieldSection (IG := IG) (G := G) ξ₁)
        (mulInvariantVectorFieldSection (IG := IG) (G := G) ξ₂) =
      mulInvariantVectorFieldSection (IG := IG) (G := G) ⁅ξ₁, ξ₂⁆ := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  ext g
  change mlieBracket IG (mulInvariantVectorField ξ₁.val) (mulInvariantVectorField ξ₂.val) g =
    mulInvariantVectorField ⁅ξ₁.val, ξ₂.val⁆ g
  rw [← mulInvariantVector_mlieBracket, ← GroupLieAlgebra.bracket_def]

omit [Nontrivial EG] in
private lemma mvfderiv_slitDual_eq_slitLinearFun
    (f : C^∞⟮𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ),
      SlitDual (NormedGroupLieAlgebra IG G); ℝ⟯)
    (α : SlitDual (NormedGroupLieAlgebra IG G)) :
    mvfderiv 𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ) f α =
      mvfderiv 𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ) (slitLinearFun (slitDualGrad f α)) α := by
  ext v
  let ν := tangentSpaceCastModel 𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ) α v
  have hv : v = (tangentSpaceCastModel 𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ) α).symm ν :=
    ((tangentSpaceCastModel 𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ) α).symm_apply_apply v).symm
  rw [hv, ← apply_slitDualGrad f α ν, ← apply_slitDualGrad (slitLinearFun (slitDualGrad f α)) α ν,
    slitDualGrad_slitLinearFun]

omit [Nontrivial EG] in
/-- **Identification of the Marsden–Ratiu reduced Poisson bracket on `T*G / G ≅ 𝔤*` with the
Lie–Poisson bracket `slitLiePoissonBracket`** (`main.tex:699-717`, Eq. (20)):
`reducedSymplecticPoissonBracket (slitCotangentLieGroupStdQuotient IG G) = slitLiePoissonBracket`.
-/
theorem reducedSymplecticPoissonBracket_slitCotangentLieGroup_eq_slitLiePoissonBracket :
    reducedSymplecticPoissonBracket (slitCotangentLieGroupStdQuotient IG G)
        (slitCotangentSymplecticForm IG G)
        (isSymplectic_slitCotangentSymplecticForm IG G).isNondegenerate
        mpullback_std_slitCotangentSymplecticForm =
      slitLiePoissonBracket (NormedGroupLieAlgebra IG G) := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let q_std := slitCotangentLieGroupStdQuotient IG G
  let sig := slitCotangentSymplecticForm IG G
  let hsig := isSymplectic_slitCotangentSymplecticForm IG G
  let L := NormedGroupLieAlgebra IG G
  ext f g α
  obtain ⟨z, rfl⟩ := q_std.surjective_proj α
  rw [reducedSymplecticPoissonBracket_proj (q_std := q_std) (sig := sig)
    (hsig_nd := hsig.isNondegenerate) (hsig_inv := mpullback_std_slitCotangentSymplecticForm)
    f g z]
  let ξ₁ := slitDualGrad f (q_std.proj z)
  let ξ₂ := slitDualGrad g (q_std.proj z)
  let Y₁ := mulInvariantVectorFieldSection (IG := IG) (G := G) ξ₁
  let Y₂ := mulInvariantVectorFieldSection (IG := IG) (G := G) ξ₂
  have hlin₁ : (slitLinearFun ξ₁).comp q_std.projMap = slitCotangentLinearFun Y₁ :=
    ContMDiffMap.ext fun w ↦ by
      rw [ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply]
      exact (slitCotangentLinearFun_mulInvariant_eq ξ₁ w).symm
  have hlin₂ : (slitLinearFun ξ₂).comp q_std.projMap = slitCotangentLinearFun Y₂ :=
    ContMDiffMap.ext fun w ↦ by
      rw [ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply]
      exact (slitCotangentLinearFun_mulInvariant_eq ξ₂ w).symm
  have hmd_f : mvfderiv (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) (f.comp q_std.projMap) z =
      mvfderiv (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) (slitCotangentLinearFun Y₁) z := by
    rw [← hlin₁]
    ext v
    change mvfderiv (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) (f ∘ q_std.projMap) z v =
      mvfderiv (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) (slitLinearFun ξ₁ ∘ q_std.projMap) z v
    rw [mvfderiv_comp_apply z ((f.contMDiff.mdifferentiable (by simp)) (q_std.projMap z))
        ((q_std.projMap.contMDiff.mdifferentiable (by simp)) z),
      mvfderiv_comp_apply z
        (((slitLinearFun ξ₁).contMDiff.mdifferentiable (by simp)) (q_std.projMap z))
        ((q_std.projMap.contMDiff.mdifferentiable (by simp)) z),
      SmoothPrincipalQuotient.projMap_apply, mvfderiv_slitDual_eq_slitLinearFun f (q_std.proj z)]
  have hmd_g : mvfderiv (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) (g.comp q_std.projMap) z =
      mvfderiv (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) (slitCotangentLinearFun Y₂) z := by
    rw [← hlin₂]
    ext v
    change mvfderiv (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) (g ∘ q_std.projMap) z v =
      mvfderiv (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) (slitLinearFun ξ₂ ∘ q_std.projMap) z v
    rw [mvfderiv_comp_apply z ((g.contMDiff.mdifferentiable (by simp)) (q_std.projMap z))
        ((q_std.projMap.contMDiff.mdifferentiable (by simp)) z),
      mvfderiv_comp_apply z
        (((slitLinearFun ξ₂).contMDiff.mdifferentiable (by simp)) (q_std.projMap z))
        ((q_std.projMap.contMDiff.mdifferentiable (by simp)) z),
      SmoothPrincipalQuotient.projMap_apply, mvfderiv_slitDual_eq_slitLinearFun g (q_std.proj z)]
  have hX₁ : sig.hamiltonianVectorField (f.comp q_std.projMap) z =
      sig.hamiltonianVectorField (slitCotangentLinearFun Y₁) z := by
    apply (hsig.isNondegenerate.isInvertible_flat z).injective
    rw [hsig.isNondegenerate.flat_hamiltonianVectorField,
      hsig.isNondegenerate.flat_hamiltonianVectorField, hmd_f]
  have hX₂ : sig.hamiltonianVectorField (g.comp q_std.projMap) z =
      sig.hamiltonianVectorField (slitCotangentLinearFun Y₂) z := by
    apply (hsig.isNondegenerate.isInvertible_flat z).injective
    rw [hsig.isNondegenerate.flat_hamiltonianVectorField,
      hsig.isNondegenerate.flat_hamiltonianVectorField, hmd_g]
  rw [SmoothTwoForm.symplecticPoissonBracket_apply, SmoothTwoForm.poissonBracket_def, hX₁, hX₂,
    ← SmoothTwoForm.poissonBracket_def, poissonBracket_slitCotangentLinearFun,
    mlieBracketSection_mulInvariant, slitCotangentLinearFun_mulInvariant_eq,
    slitLinearFun_apply, slitLiePoissonBracket_apply]

/-- **Global `SymplecticScalingBundleData`** for `SlitCotangent IG G → G × ProjDual 𝔤` with
left-invariant linear Hamiltonian `Y^ℓ`. -/
@[expose] def slitCotangentLieGroupBundleData (ξ : NormedGroupLieAlgebra IG G) :
    SymplecticScalingBundleData
      (S_grp := ℝˣ)
      (IM := IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ))
      (S := SlitCotangent IG G)
      (IC := IG.prod 𝓘(ℝ, Fin (Module.finrank ℝ (NormedGroupLieAlgebra IG G →L[ℝ] ℝ) - 1) → ℝ))
      (C := G × ProjDual (NormedGroupLieAlgebra IG G)) :=
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  { qS := slitCotangentLieGroupToProj IG G
    χ := unitsRealCharacter
    sig := slitCotangentSymplecticForm IG G
    H := slitCotangentLinearFun (mulInvariantVectorFieldSection (IG := IG) (G := G) ξ)
    hSymp := isSymplecticScalingAction_slitCotangentLieGroup ξ
    ξ := unitsLieOne
    hξ := (one_ne_zero : (1 : ℝ) ≠ 0)
    hΔ_scale := fun s x ↦ mfderiv_smul_fundamental_eq s unitsLieOne x }

omit [Nontrivial EG] in
/-- **Left-trivialized Hamiltonian vector field** (`main.tex:711`):
under `slitCotangentLieGroupDiffeo IG G : T*G \ 0_G ≃ₘ G × SlitDual 𝔤`, `X_{Y^ℓ}^{ω_G}` projects
in the second (`SlitDual 𝔤`) factor to the Lie–Poisson Hamiltonian vector field
`X_{ξ^ℓ}^{\{·,·\}_𝔤*}`. -/
theorem slitCotangentLieGroup_leftTriv_hamiltonianVectorField [IG.Boundaryless]
    (ξ : NormedGroupLieAlgebra IG G) (z : SlitCotangent IG G) :
    mfderiv (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) 𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ)
        (Prod.snd ∘ slitCotangentLieGroupDiffeo IG G) z
        ((slitCotangentSymplecticForm IG G).hamiltonianVectorField
          (slitCotangentLinearFun (mulInvariantVectorFieldSection (IG := IG) (G := G) ξ)) z) =
      poissonHamiltonianRight (isPoissonBracket_slitLiePoissonBracket (NormedGroupLieAlgebra IG G))
        (slitLinearFun ξ) (slitCotangentLieGroupDiffeo IG G z).2 := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have hproj := mfderiv_proj_symplecticHamiltonian_eq_reduced
    (slitCotangentLieGroupStdQuotient IG G)
    (slitCotangentSymplecticForm IG G)
    (isSymplectic_slitCotangentSymplecticForm IG G)
    mpullback_std_slitCotangentSymplecticForm
    (slitCotangentLinearFun (mulInvariantVectorFieldSection (IG := IG) (G := G) ξ))
    (slitCotangentLinearFun_mulInvariant_std_invariant ξ) z
  have hdesc : descendInvariantFun (slitCotangentLieGroupStdQuotient IG G)
      (slitCotangentLinearFun (mulInvariantVectorFieldSection (IG := IG) (G := G) ξ))
      (slitCotangentLinearFun_mulInvariant_std_invariant ξ) = slitLinearFun ξ := by
    ext α
    obtain ⟨w, rfl⟩ := (slitCotangentLieGroupStdQuotient IG G).surjective_proj α
    rw [descendInvariantFun_proj]
    exact slitCotangentLinearFun_mulInvariant_eq ξ w
  change mfderiv (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) 𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ)
      (slitCotangentLieGroupStdQuotient IG G).proj z _ =
    poissonHamiltonianRight (isPoissonBracket_slitLiePoissonBracket (NormedGroupLieAlgebra IG G))
      (slitLinearFun ξ) ((slitCotangentLieGroupStdQuotient IG G).proj z)
  rw [hproj, hdesc]
  have h_eq : ∀ {B₁ B₂ :
      C^∞⟮𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ),
          SlitDual (NormedGroupLieAlgebra IG G); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ),
          SlitDual (NormedGroupLieAlgebra IG G); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ),
          SlitDual (NormedGroupLieAlgebra IG G); ℝ⟯}
      (h₁ : B₁.IsPoissonBracket) (h₂ : B₂.IsPoissonBracket)
      (f : C^∞⟮𝓘(ℝ, NormedGroupLieAlgebra IG G →L[ℝ] ℝ),
        SlitDual (NormedGroupLieAlgebra IG G); ℝ⟯)
      (x : SlitDual (NormedGroupLieAlgebra IG G)),
      B₁ = B₂ → poissonHamiltonianRight h₁ f x = poissonHamiltonianRight h₂ f x := by
    rintro B _ h₁ h₂ f x rfl
    rfl
  exact h_eq _ _ _ _ reducedSymplecticPoissonBracket_slitCotangentLieGroup_eq_slitLiePoissonBracket

/-- **Global Lie–Kirillov double reduction suite (Theorems 4.3, 5.4, 6.1, and direct
annihilator quotients `𝒟⁰ / G` and `(𝒟⁰)* / G`) for an arbitrary Lie group `G`** (`main.tex:687-734,
1202-1246, 1712-1746`): for any `ξ ∈ 𝔤` with left-invariant vector field `Y(g) = d(L_g)_1 ξ`,
instantiates standard-then-scaling onto `ℙ(𝔤*)`, scaling-then-standard onto `(G × ℙ(𝔤*))/G`, and
the smooth Kirillov equivalences `L* ≅ (𝒟⁰)* / G` and `L ≅ 𝒟⁰ / G` covering
`baseDiffeomorph : ℙ(𝔤*) ≃ₘ (G × ℙ(𝔤*))/G`. -/
theorem slitCotangentLieGroup_doubleQuotient_reduction_suite [IG.Boundaryless]
    (ξ : NormedGroupLieAlgebra IG G) :
    let _ : T2Space G := IG.t2Space_of_lieGroup ∞
    let dq := slitCotangentLieGroup_commutingDoubleQuotient (IG := IG) (G := G)
    let hComp := compatibleSymmetries_slitCotangentLieGroup ξ
    let d := slitCotangentLieGroupBundleData ξ
    let hsig_inv : ∀ h : G,
        SmoothForm.mpullback (fun x : SlitCotangent IG G ↦ h • x) (contMDiff_const_smul h)
          d.sig = d.sig :=
      mpullback_std_slitCotangentSymplecticForm
    let hΔ_inv : ∀ (h : G) (x : SlitCotangent IG G),
        mfderiv (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ))
            (fun y ↦ h • y) x (fundamentalVectorField _ d.ξ x) =
          fundamentalVectorField _ d.ξ (h • x) :=
      fun h x ↦ mfderiv_smul_fundamental_of_comm h d.ξ x
    (∀ z : SlitCotangent IG G,
      mfderiv (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ))
          𝓘(ℝ, Fin (Module.finrank ℝ (NormedGroupLieAlgebra IG G →L[ℝ] ℝ) - 1) → ℝ)
          ((projDualQuotient (NormedGroupLieAlgebra IG G)).proj ∘
            (slitCotangentLieGroupStdQuotient IG G).proj) z
          (d.sig.hamiltonianVectorField d.H z) =
        (isPoissonScalingAction_reducedP (projDualQuotient (NormedGroupLieAlgebra IG G))
            dq.proj_std_smul_scale hComp).isKirillovBracket_paperKirillovBracket.symbolVectorField
          (isPoissonScalingAction_reducedP (projDualQuotient (NormedGroupLieAlgebra IG G))
            dq.proj_std_smul_scale hComp).reducedSection
          ((projDualQuotient (NormedGroupLieAlgebra IG G)).proj
            ((slitCotangentLieGroupStdQuotient IG G).proj z))) ∧
    (∀ z : SlitCotangent IG G,
      mfderiv (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ))
          𝓘(ℝ, Fin (Module.finrank ℝ (NormedGroupLieAlgebra IG G →L[ℝ] ℝ) - 1) → ℝ)
          ((prodProjDualStdQuotient IG G).proj ∘ (slitCotangentLieGroupToProj IG G).proj) z
          (d.sig.hamiltonianVectorField d.H z) =
        (d.isKirillovBracket_annihilatorQuotientKirillovBracket (prodProjDualStdQuotient IG G)
            dq.proj_scale_smul_std hsig_inv hΔ_inv).symbolVectorField
          (d.annihilatorQuotientReducedSection (prodProjDualStdQuotient IG G)
            dq.proj_scale_smul_std hsig_inv hΔ_inv hComp.hamiltonian_std_invariant)
          ((prodProjDualStdQuotient IG G).proj ((slitCotangentLieGroupToProj IG G).proj z))) ∧
    ((d.annihilatorDualLineBundleEquiv (prodProjDualStdQuotient IG G) hsig_inv hΔ_inv
        dq).IsKirillovEquiv
        (isPoissonScalingAction_reducedP (projDualQuotient (NormedGroupLieAlgebra IG G))
          dq.proj_std_smul_scale hComp).paperKirillovBracket
        (d.annihilatorQuotientKirillovBracket (prodProjDualStdQuotient IG G)
          dq.proj_scale_smul_std hsig_inv hΔ_inv) ∧
      ∀ k₁ : ProjDual (NormedGroupLieAlgebra IG G),
        mfderiv
            𝓘(ℝ, Fin (Module.finrank ℝ (NormedGroupLieAlgebra IG G →L[ℝ] ℝ) - 1) → ℝ)
            𝓘(ℝ, Fin (Module.finrank ℝ (NormedGroupLieAlgebra IG G →L[ℝ] ℝ) - 1) → ℝ)
            dq.baseDiffeomorph k₁
            ((isPoissonScalingAction_reducedP (projDualQuotient (NormedGroupLieAlgebra IG G))
                dq.proj_std_smul_scale hComp).isKirillovBracket_paperKirillovBracket
              |>.symbolVectorField
              (isPoissonScalingAction_reducedP (projDualQuotient (NormedGroupLieAlgebra IG G))
                dq.proj_std_smul_scale hComp).reducedSection k₁) =
          (d.isKirillovBracket_annihilatorQuotientKirillovBracket (prodProjDualStdQuotient IG G)
              dq.proj_scale_smul_std hsig_inv hΔ_inv).symbolVectorField
            (d.annihilatorQuotientReducedSection (prodProjDualStdQuotient IG G)
              dq.proj_scale_smul_std hsig_inv hΔ_inv hComp.hamiltonian_std_invariant)
            (dq.baseDiffeomorph k₁)) := by
  intro _ dq hComp d hsig_inv hΔ_inv
  exact ⟨fun z ↦ mfderiv_comp_stdThenScaling (projDualQuotient (NormedGroupLieAlgebra IG G))
      dq.proj_std_smul_scale hComp z,
    fun z ↦ d.mfderiv_comp_scalingThenStd_annihilator (prodProjDualStdQuotient IG G)
      dq.proj_scale_smul_std hsig_inv hΔ_inv hComp.hamiltonian_std_invariant z,
    d.isKirillovEquiv_annihilatorQuotient (prodProjDualStdQuotient IG G)
      hsig_inv hΔ_inv dq hComp,
    fun k₁ ↦ d.mfderiv_baseDiffeomorph_reducedHamiltonian_annihilator
      (prodProjDualStdQuotient IG G) hsig_inv hΔ_inv dq hComp k₁⟩

end GlobalLieKirillovReduction

end LieGroupLeftTriv

end Papers.arxiv_2307_04177
