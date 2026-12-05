module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kurniadi Angdinata, Junyan Xu, "An
   Elementary Formal Proof of the Group Law on Weierstrass Elliptic Curves in any
   Characteristic", arXiv:2302.10640 (v1), https://arxiv.org/abs/2302.10640. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.CoordinateRing
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ProjModel
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.PolynomialQuotient
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.AlgebraicGeometry.Scheme.Place.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
public import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Equation
public import Papers.arxiv_2302_10640.GroupLaw
public import Papers.arxiv_2302_10640.WeierstrassEquations

import PaperLib.AlgebraicGeometry.Variety.GeometricallyIntegral
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Birational.AlgHom
import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Curves.Genus.ConstantExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Singular
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.FieldTheory.FunctionField.Elliptic.Nonsingular
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Model

/-!
# Projective Weierstrass Model of an Elliptic Curve

This module formalizes Section 2 (`\label{sec:weierstrass}`, Proposition 1
`\label{prop:weierstrass}`) of Angdinata and Xu, establishing that over an arbitrary field `F` of
any characteristic, every smooth projective curve `E` of dimension `1` and genus `1` equipped with
an `F`-rational base point `O_E` admits rational functions `x, y ∈ F(E)` defining an isomorphism
over `F` onto the projective Weierstrass cubic
`Y²Z + a₁XYZ + a₃YZ² = X³ + a₂X²Z + a₄XZ² + a₆Z³` in `ℙ²_F` (with `Δ_W ≠ 0`) sending `O_E` to
`[0 : 1 : 0]`, and conversely that any projective Weierstrass curve in `ℙ²_F` with `Δ_W ≠ 0` is an
elliptic curve over `F` with base point `[0 : 1 : 0]`.

## Main declarations

* `Papers.arxiv_2302_10640.projModelGradedHom`,
  `Papers.arxiv_2302_10640.projModelGradedHom_surjective`,
  `Papers.arxiv_2302_10640.ker_projModelGradedHom`: surjective graded quotient homomorphism from
  the homogeneous coordinate ring of `ℙ²_R` onto `R[X, Y, Z] ⧸ ⟨W(X, Y, Z)⟩`.
* `Papers.arxiv_2302_10640.projModelClosedImmersion`,
  `Papers.arxiv_2302_10640.instIsClosedImmersionProjModelClosedImmersion`,
  `Papers.arxiv_2302_10640.instIsOverProjModelClosedImmersion`: canonical closed immersion
  `W.projModel ⟶ projectiveSpace R 2` over `Spec R`.
* `Papers.arxiv_2302_10640.IsEllipticCurveOver`: geometric definition of an elliptic curve
  `(E, O_E)` over a field `F` as a smooth projective variety of dimension `1` and genus `1` over
  `F` equipped with an `F`-rational point `O_E : Spec F ⟶ E`.
* `Papers.arxiv_2302_10640.prop_weierstrass_converse`,
  `Papers.arxiv_2302_10640.isEllipticCurveOver_projModel_iff_Δ_ne_zero`: converse of Proposition 1
  and the exact discriminant criterion `IsEllipticCurveOver F W.projModel W.projModelZero ↔ W.Δ ≠ 0`
  in arbitrary characteristic.
* `Papers.arxiv_2302_10640.prop_weierstrass_forward`,
  `Papers.arxiv_2302_10640.prop_weierstrass`: forward direction and full biconditional statement
  of Proposition 1 over an arbitrary field `F` of any characteristic.
* `Papers.arxiv_2302_10640.charTwoWitnessCurve_isEllipticCurveOver`,
  `Papers.arxiv_2302_10640.charThreeWitnessCurve_isEllipticCurveOver`,
  `Papers.arxiv_2302_10640.rationalWitnessCurve_isEllipticCurveOver`,
  `Papers.arxiv_2302_10640.singularWitnessCurve_not_isEllipticCurveOver`: non-vacuity and
  sharpness witnesses in characteristics `2`, `3`, and `0`.

## Source correspondence

Formalizes Section 2 (`main.tex` lines 96–120) of David Kurniadi Angdinata and Junyan Xu,
*An Elementary Formal Proof of the Group Law on Weierstrass Elliptic Curves in any Characteristic*,
`arXiv:2302.10640v1`:

* Geometric definition of an elliptic curve (`main.tex` lines 99–100): `IsEllipticCurveOver` and
  its accessors `IsEllipticCurveOver.isSmoothProjectiveVarietyOver`,
  `IsEllipticCurveOver.varietyDim_eq_one`, `IsEllipticCurveOver.genus_eq_one`,
  `IsEllipticCurveOver.section_comp_over`.
* Embedding of the projective Weierstrass cubic in `ℙ²_F` (`main.tex` lines 103–105):
  `projModelGradedHom`, `ker_projModelGradedHom`, `projModelClosedImmersion`.
* Proposition 1 (`\label{prop:weierstrass}`, `main.tex` lines 101–115):
  `prop_weierstrass_forward`, `prop_weierstrass_converse`, `prop_weierstrass`.
* Discriminant smoothness criterion (`main.tex` lines 117–120):
  `isEllipticCurveOver_projModel_iff_Δ_ne_zero`.

## Formalization Notes

None.
-/

public section

open CategoryTheory AlgebraicGeometry MvPolynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Papers.arxiv_2302_10640

universe u

local notation3 "botHomIdeal" K:arg n:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))

section ClosedImmersion

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-- Surjective graded `R`-algebra quotient map from the homogeneous coordinate ring of `ℙ²_R` onto
the homogeneous coordinate ring `R[X, Y, Z] ⧸ ⟨W(X, Y, Z)⟩` of `W.projModel`. -/
noncomputable def projModelGradedHom :
    (botHomIdeal R 2).quotientGrading →+*ᵍ W.toProjective.grading where
  toRingHom :=
    (Ideal.Quotient.factorₐ R (bot_le : (botHomIdeal R 2).toIdeal ≤
      W.toProjective.homogeneousIdeal.toIdeal)).toRingHom
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    exact W.toProjective.mk_mem_grading hp

/-- `projModelGradedHom W` is surjective. -/
theorem projModelGradedHom_surjective : Function.Surjective (projModelGradedHom W) :=
  Ideal.Quotient.factor_surjective
    (bot_le : (botHomIdeal R 2).toIdeal ≤ W.toProjective.homogeneousIdeal.toIdeal)

/-- The kernel of `projModelGradedHom W` is the principal ideal generated by the class of the
homogeneous Weierstrass polynomial `W.toProjective.polynomial`. -/
theorem ker_projModelGradedHom :
    RingHom.ker (projModelGradedHom W).toRingHom =
      Ideal.span {Ideal.Quotient.mk (botHomIdeal R 2).toIdeal W.toProjective.polynomial} := by
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk W.toProjective.homogeneousIdeal.toIdeal p = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, W.toProjective.toIdeal_homogeneousIdeal]
  constructor
  · intro hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · intro hp
    obtain ⟨q₀, hq₀⟩ := Ideal.mem_span_singleton'.mp hp
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q₀
    rw [← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hq₀
    have hbot : (botHomIdeal R 2).toIdeal = ⊥ := rfl
    rw [hbot, Submodule.mem_bot, sub_eq_zero] at hq₀
    rw [← hq₀]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

/-- Canonical closed immersion `W.projModel ⟶ projectiveSpace R 2` over `Spec R` identifying the
projective Weierstrass model with the plane cubic `Y²Z + a₁XYZ + a₃YZ² = X³ + a₂X²Z + a₄XZ² + a₆Z³`
in `ℙ²_R`. -/
noncomputable def projModelClosedImmersion : W.projModel ⟶ projectiveSpace R 2 :=
  Proj.map (projModelGradedHom W)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (projModelGradedHom_surjective W))

/-- `projModelClosedImmersion W` is a closed immersion of schemes. -/
instance instIsClosedImmersionProjModelClosedImmersion :
    IsClosedImmersion (projModelClosedImmersion W) :=
  Proj.isClosedImmersion_map _ _ (projModelGradedHom_surjective W)

private theorem projModelOver_eq_toSpecCoeff :
    W.projModelOver = Proj.toSpecCoeff W.toProjective.grading := by
  refine (Proj.affineOpenCover W.toProjective.grading).openCover.hom_ext _ _ fun ⟨i, f, hf⟩ ↦ ?_
  change Proj.awayι W.toProjective.grading f hf i.2 ≫ W.projModelOver =
    Proj.awayι W.toProjective.grading f hf i.2 ≫ Proj.toSpecCoeff W.toProjective.grading
  rw [W.awayι_projModelOver hf i.2, Proj.awayι_toSpecCoeff W.toProjective.grading hf i.2]

/-- `projModelClosedImmersion W` is a morphism over `Spec R`. -/
instance instIsOverProjModelClosedImmersion :
    (projModelClosedImmersion W).IsOver (Spec (.of R)) where
  comp_over := by
    rw [over_projectiveSpace, W.over_projModel, projModelOver_eq_toSpecCoeff]
    refine Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext ?_
    exact AlgHom.commutes
      (Ideal.Quotient.factorₐ R (bot_le : (botHomIdeal R 2).toIdeal ≤
        W.toProjective.homogeneousIdeal.toIdeal)) r

end ClosedImmersion

section EllipticCurveDef

/-- An **elliptic curve** `(E, O_E)` over a field `F`: a smooth projective variety `E` of dimension
`1` and genus `1` over `F` equipped with an `F`-rational base point `O_E : Spec F ⟶ E`
(`main.tex` lines 99–100). -/
structure IsEllipticCurveOver (F : Type u) [Field F] (E : Scheme.{u})
    [E.Over (Spec (.of F))] (O_E : Spec (.of F) ⟶ E) : Prop where
  /-- An elliptic curve over `F` is a smooth projective variety over `F`. -/
  isSmoothProjectiveVarietyOver : E.IsSmoothProjectiveVarietyOver F
  /-- An elliptic curve over `F` has algebraic dimension `1`. -/
  varietyDim_eq_one :
    have : IsIntegral E := isSmoothProjectiveVarietyOver.toIsIntegral
    E.varietyDim F = 1
  /-- An elliptic curve over `F` has cohomological genus `1`. -/
  genus_eq_one' :
    have : IsIntegral E := isSmoothProjectiveVarietyOver.toIsIntegral
    have : IsProper (E ↘ Spec (.of F)) := isSmoothProjectiveVarietyOver.toIsProjectiveOver.isProper
    have : SmoothOfRelativeDimension 1 (E ↘ Spec (.of F)) :=
      varietyDim_eq_one ▸ isSmoothProjectiveVarietyOver.smoothOfRelativeDimension
    have : FiniteDimensional F
        (Scheme.Modules.Cohomology (InvertibleSheaf.trivial E).obj 1) :=
      finiteDimensional_cohomology_one_trivial_of_smooth F E
    E.genus F = 1
  /-- The base point `O_E` of an elliptic curve over `F` is a section of `E ⟶ Spec F`. -/
  section_comp_over : O_E ≫ (E ↘ Spec (.of F)) = 𝟙 (Spec (.of F))

attribute [reassoc] IsEllipticCurveOver.section_comp_over

variable {F : Type u} [Field F] {E : Scheme.{u}} [E.Over (Spec (.of F))]
  {O_E : Spec (.of F) ⟶ E}

/-- An elliptic curve over `F` has cohomological genus `1`. -/
theorem IsEllipticCurveOver.genus_eq_one
    (hE : IsEllipticCurveOver F E O_E)
    [FiniteDimensional F (Scheme.Modules.Cohomology (InvertibleSheaf.trivial E).obj 1)] :
    E.genus F = 1 :=
  hE.genus_eq_one'

/-- The local ring `𝒪_{E, O_E}` at the base point of an elliptic curve over `F` is a discrete
valuation ring. -/
theorem IsEllipticCurveOver.isDiscreteValuationRing_stalk_basePoint
    (hE : IsEllipticCurveOver F E O_E) :
    have : IsIntegral E := hE.isSmoothProjectiveVarietyOver.toIsIntegral
    IsDiscreteValuationRing (E.presheaf.stalk (O_E (IsLocalRing.closedPoint F))) := by
  have : IsIntegral E := hE.isSmoothProjectiveVarietyOver.toIsIntegral
  rcases hE with ⟨hSmooth, hDim, _, hsec⟩
  have : E.IsSmoothVarietyOver F := hSmooth.toIsSmoothVarietyOver
  have : IsProper (E ↘ Spec (.of F)) := hSmooth.toIsProjectiveOver.isProper
  have : E.IsCurveOver F :=
    (E.isProperVarietyOver_and_varietyDim_eq_one_iff_isCurveOver_of_isIntegral F).mp
      ⟨hSmooth.toIsProjectiveVarietyOver.toIsProperVarietyOver, hDim⟩
  have : IsRegularLocalRing (E.presheaf.stalk (O_E (IsLocalRing.closedPoint F))) :=
    Scheme.IsSmoothVarietyOver.isRegularLocalRing_stalk F (O_E (IsLocalRing.closedPoint F))
  have hcoheight : Order.coheight (O_E (IsLocalRing.closedPoint F)) = 1 :=
    Scheme.IsCurveOver.coheight_section_eq_one F hsec
  exact TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr
    (by rw [ringKrullDim_stalk_eq_coheight]; exact_mod_cast hcoheight)

/-- Equivalence characterizing `IsEllipticCurveOver` when finiteness of `H¹(E, 𝒪_E)` is in
context. -/
theorem isEllipticCurveOver_iff
    [FiniteDimensional F (Scheme.Modules.Cohomology (InvertibleSheaf.trivial E).obj 1)] :
    IsEllipticCurveOver F E O_E ↔
      E.IsSmoothProjectiveVarietyOver F ∧
        (∃ _ : IsIntegral E, E.varietyDim F = 1) ∧
        E.genus F = 1 ∧
        O_E ≫ (E ↘ Spec (.of F)) = 𝟙 (Spec (.of F)) := by
  constructor
  · intro hE
    rcases hE with ⟨hSmooth, hDim, hg, hsec⟩
    exact ⟨hSmooth, ⟨hSmooth.toIsIntegral, hDim⟩, hg, hsec⟩
  · rintro ⟨hSmooth, ⟨_, hDim⟩, hg, hsec⟩
    exact ⟨hSmooth, hDim, hg, hsec⟩

end EllipticCurveDef

section PropositionOne

attribute [local instance high] Scheme.functionFieldBaseAlgebra

variable {F : Type u} [Field F]

@[instance_reducible]
private noncomputable def baseChangeFunctionFieldAlgebra (W : WeierstrassCurve F) :
    Algebra W.toAffine.FunctionField
      (W.baseChange (AlgebraicClosure F)).toAffine.FunctionField :=
  (WeierstrassCurve.Affine.FunctionField.map W.toAffine
    (algebraMap F (AlgebraicClosure F))).toAlgebra

attribute [local instance] baseChangeFunctionFieldAlgebra

private theorem varietyDim_projModel (W : WeierstrassCurve F) [W.IsElliptic] :
    W.projModel.varietyDim F = 1 := by
  have : (projectiveSpace F 2).IsSmoothProjectiveVarietyOver F :=
    (Scheme.isSmoothProjectiveVarietyOver_iff_of_iso F
      (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun F (Fin 3)))).mp inferInstance
  have : W.projModel.IsVarietyOver F :=
    Scheme.IsVarietyOver.of_isClosedImmersion F (projModelClosedImmersion W)
  exact_mod_cast (Scheme.topologicalKrullDim_eq_varietyDim F).symm.trans
    W.topologicalKrullDim_projModel

private theorem genus_functionField_baseChange_algClosure_eq
    {X : Scheme.{u}} [X.Over (Spec (.of F))] [IsIntegral X] [IsProper (X ↘ Spec (.of F))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of F))]
    [GeometricallyIntegral (X ↘ Spec (.of F))]
    [FiniteDimensional F (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (W : WeierstrassCurve F)
    (e₀ : W.toAffine.FunctionField ≃ₐ[F] X.functionField) :
    genus (AlgebraicClosure F) (W.baseChange (AlgebraicClosure F)).toAffine.FunctionField =
      X.genus F := by
  let φ : W.toAffine.FunctionField →+* (W.baseChange (AlgebraicClosure F)).toAffine.FunctionField :=
    WeierstrassCurve.Affine.FunctionField.map W.toAffine (algebraMap F (AlgebraicClosure F))
  have htower₁ :
      IsScalarTower F W.toAffine.FunctionField
        (W.baseChange (AlgebraicClosure F)).toAffine.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      change algebraMap (AlgebraicClosure F)
          (W.baseChange (AlgebraicClosure F)).toAffine.FunctionField
          (algebraMap F (AlgebraicClosure F) c) =
        φ (algebraMap F W.toAffine.FunctionField c)
      exact (WeierstrassCurve.Affine.FunctionField.map_algebraMap W.toAffine
        (algebraMap F (AlgebraicClosure F)) c).symm
  have htower₂ :
      IsScalarTower F (AlgebraicClosure F)
        (W.baseChange (AlgebraicClosure F)).toAffine.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hcomp :
      constantCompositum W.toAffine.FunctionField (AlgebraicClosure F)
        (W.baseChange (AlgebraicClosure F)).toAffine.FunctionField = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hgen := (Place.isWeierstrassCoordinates_infinity
      (W.baseChange (AlgebraicClosure F)).toAffine).adjoin_eq_top
      (W.baseChange (AlgebraicClosure F)).toAffine.isFunctionField Place.degree_infinity
    have hz : z ∈ (AlgebraicClosure F)⟮(W.baseChange (AlgebraicClosure F)).toAffine.genericX,
        (W.baseChange (AlgebraicClosure F)).toAffine.genericY⟯ := by
      rw [hgen]; trivial
    let C := constantCompositum W.toAffine.FunctionField (AlgebraicClosure F)
      (W.baseChange (AlgebraicClosure F)).toAffine.FunctionField
    let C' : IntermediateField (AlgebraicClosure F)
        (W.baseChange (AlgebraicClosure F)).toAffine.FunctionField :=
      C.toSubfield.toIntermediateField fun c ↦
        algebraMap_mem_constantCompositum W.toAffine.FunctionField (AlgebraicClosure F)
          (W.baseChange (AlgebraicClosure F)).toAffine.FunctionField c
    have hsub : (AlgebraicClosure F)⟮(W.baseChange (AlgebraicClosure F)).toAffine.genericX,
        (W.baseChange (AlgebraicClosure F)).toAffine.genericY⟯ ≤ C' := by
      refine IntermediateField.adjoin_le_iff.mpr fun u hu ↦ ?_
      rcases hu with rfl | rfl
      · change (W.toAffine.map (algebraMap F (AlgebraicClosure F))).genericX ∈ C
        rw [← WeierstrassCurve.Affine.FunctionField.map_genericX]
        exact C.algebraMap_mem W.toAffine.genericX
      · change (W.toAffine.map (algebraMap F (AlgebraicClosure F))).genericY ∈ C
        rw [← WeierstrassCurve.Affine.FunctionField.map_genericY]
        exact C.algebraMap_mem W.toAffine.genericY
    exact hsub hz
  have hgf := genus_eq_genus_of_constantCompositum_eq_top_of_algEquiv e₀ hcomp
  rw [X.genus_eq_genus_functionField_of_smooth (k := F)]
  exact hgf.trans (genus_eq_of_ringEquiv (RingEquiv.refl F) e₀.toRingEquiv e₀.commutes).symm

/-- **Converse of Proposition 1 (`\label{prop:weierstrass}`, `main.tex:105-111`)**: any projective
Weierstrass curve `W` over `F` with nonzero discriminant `Δ_W ≠ 0` is an elliptic curve over `F`
with base point `[0 : 1 : 0]`. -/
theorem prop_weierstrass_converse (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    IsEllipticCurveOver F W.projModel W.projModelZero := by
  have : W.IsElliptic := (isElliptic_iff_Δ_ne_zero W).mpr hΔ
  have : (projectiveSpace F 2).IsSmoothProjectiveVarietyOver F :=
    (Scheme.isSmoothProjectiveVarietyOver_iff_of_iso F
      (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun F (Fin 3)))).mp inferInstance
  have hProj : W.projModel.IsProjectiveOver F :=
    Scheme.IsProjectiveOver.of_isClosedImmersion F (projModelClosedImmersion W)
  have hVar : W.projModel.IsVarietyOver F :=
    Scheme.IsVarietyOver.of_isClosedImmersion F (projModelClosedImmersion W)
  have hSmoothMor : Smooth (W.projModel ↘ Spec (.of F)) := by
    rw [W.over_projModel]
    infer_instance
  have hSmoothVar : W.projModel.IsSmoothVarietyOver F :=
    (Scheme.isSmoothVarietyOver_iff F).mpr ⟨hVar, hSmoothMor⟩
  have hSmoothProj : W.projModel.IsSmoothProjectiveVarietyOver F :=
    (Scheme.isSmoothProjectiveVarietyOver_iff F).mpr ⟨hSmoothVar, hProj⟩
  have hDim : W.projModel.varietyDim F = 1 := varietyDim_projModel W
  refine ⟨hSmoothProj, hDim, ?_, W.projModelZero_projModelOver⟩
  dsimp only
  have : GeometricallyIntegral (W.projModel ↘ Spec (.of F)) := by
    rw [W.over_projModel]; infer_instance
  rw [W.projModel.genus_eq_genus_functionField_of_smooth (k := F)]
  exact (genus_eq_of_ringEquiv (RingEquiv.refl F)
    W.projModelFunctionFieldBaseAlgEquiv.toRingEquiv
    W.projModelFunctionFieldBaseAlgEquiv.commutes).symm.trans W.toAffine.genus_functionField

/-- **Discriminant criterion for smoothness and genus one (`main.tex:117-120`)**: the projective
Weierstrass model `W.projModel` with base point `[0 : 1 : 0]` is an elliptic curve over `F` if
and only if `W.Δ ≠ 0`. -/
theorem isEllipticCurveOver_projModel_iff_Δ_ne_zero (W : WeierstrassCurve F) :
    IsEllipticCurveOver F W.projModel W.projModelZero ↔ W.Δ ≠ 0 := by
  refine ⟨fun hE hΔ ↦ ?_, prop_weierstrass_converse W⟩
  rcases hE with ⟨hSmooth, hDim, hg, hsec⟩
  have : IsIntegral W.projModel := hSmooth.toIsIntegral
  have : IsProper (W.projModel ↘ Spec (.of F)) := hSmooth.toIsProjectiveOver.isProper
  have : SmoothOfRelativeDimension 1 (W.projModel ↘ Spec (.of F)) :=
    hDim ▸ hSmooth.smoothOfRelativeDimension
  have : GeometricallyIntegral (W.projModel ↘ Spec (.of F)) :=
    (hSmooth.toIsSmoothVarietyOver.isGeometricallyIntegralVarietyOver_of_section F
      hsec).toGeometricallyIntegral
  have : FiniteDimensional F
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial W.projModel).obj 1) :=
    finiteDimensional_cohomology_one_trivial_of_smooth F W.projModel
  have hgK :
      genus (AlgebraicClosure F) (W.baseChange (AlgebraicClosure F)).toAffine.FunctionField = 1 :=
    (genus_functionField_baseChange_algClosure_eq
      W W.projModelFunctionFieldBaseAlgEquiv.symm).trans hg
  have hΔK : (W.baseChange (AlgebraicClosure F)).Δ = 0 := by
    simp [WeierstrassCurve.baseChange, hΔ]
  obtain ⟨x₀, y₀, heq₀, hns₀⟩ :=
    exists_singular_of_Δ_eq_zero (W.baseChange (AlgebraicClosure F)) hΔK
  have hsing : (W.baseChange (AlgebraicClosure F)).toAffine.IsSingular x₀ y₀ :=
    WeierstrassCurve.Affine.isSingular_iff_equation_and_not_nonsingular.mpr ⟨heq₀, hns₀⟩
  have hg₀ :
      genus (AlgebraicClosure F) (W.baseChange (AlgebraicClosure F)).toAffine.FunctionField = 0 :=
    (Place.isWeierstrassCoordinates_infinity
      (W.baseChange (AlgebraicClosure F)).toAffine).genus_eq_zero_of_isSingular
      (W.baseChange (AlgebraicClosure F)).toAffine.isFunctionField
      Place.degree_infinity hsing
  omega

/-- **Forward direction of Proposition 1 (`\label{prop:weierstrass}`, `main.tex:103-105`)**: if
`(E, O_E)` is an elliptic curve over an arbitrary field `F`, then there exist a Weierstrass curve
`W` over `F` with `W.Δ ≠ 0`, rational functions `x, y ∈ F(E)`, and an isomorphism of `F`-varieties
`e : E ≅ W.projModel` such that:
1. `e` sends the base point `O_E` to `[0 : 1 : 0]` (`O_E ≫ e.hom = W.projModelZero`, hence the
   closed immersion `e.hom ≫ projModelClosedImmersion W : E ⟶ ℙ²_F` maps `O_E` to `[0 : 1 : 0]`),
2. `x` and `y` are the pullbacks along `e` of the inhomogeneous coordinate functions `X / Z` and
   `Y / Z` on `W.projModel` (so `e.hom ≫ projModelClosedImmersion W` is `[x : y : 1]`), and
3. `(x, y)` are Weierstrass coordinates for `E` at `O_E`, satisfying the affine Weierstrass
   equation `Y² + a₁XY + a₃Y = X³ + a₂X² + a₄X + a₆` in `F(E)`. -/
theorem prop_weierstrass_forward {E : Scheme.{u}} [E.Over (Spec (.of F))]
    {O_E : Spec (.of F) ⟶ E} (hE : IsEllipticCurveOver F E O_E) :
    have : IsIntegral E := hE.isSmoothProjectiveVarietyOver.toIsIntegral
    have : IsDiscreteValuationRing (E.presheaf.stalk (O_E (IsLocalRing.closedPoint F))) :=
      hE.isDiscreteValuationRing_stalk_basePoint
    ∃ (W : WeierstrassCurve F) (x y : E.functionField) (e : E ≅ W.projModel),
      W.Δ ≠ 0 ∧
      e.hom.IsOver (Spec (.of F)) ∧
      O_E ≫ e.hom = W.projModelZero ∧
      e.hom.functionFieldMap (W.projModelFunctionFieldEquiv.symm W.toAffine.genericX) = x ∧
      e.hom.functionFieldMap (W.projModelFunctionFieldEquiv.symm W.toAffine.genericY) = y ∧
      (E.toPlace (k := F) (O_E (IsLocalRing.closedPoint F))).IsWeierstrassCoordinates W x y := by
  have : IsIntegral E := hE.isSmoothProjectiveVarietyOver.toIsIntegral
  have hDVR₀ : IsDiscreteValuationRing (E.presheaf.stalk (O_E (IsLocalRing.closedPoint F))) :=
    hE.isDiscreteValuationRing_stalk_basePoint
  rcases hE with ⟨hSmooth, hDim, hg, hsec⟩
  have : E.IsSmoothVarietyOver F := hSmooth.toIsSmoothVarietyOver
  have : IsProper (E ↘ Spec (.of F)) := hSmooth.toIsProjectiveOver.isProper
  have : SmoothOfRelativeDimension 1 (E ↘ Spec (.of F)) :=
    hDim ▸ hSmooth.smoothOfRelativeDimension
  have : GeometricallyIntegral (E ↘ Spec (.of F)) :=
    (hSmooth.toIsSmoothVarietyOver.isGeometricallyIntegralVarietyOver_of_section F
      hsec).toGeometricallyIntegral
  have : FiniteDimensional F
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial E).obj 1) :=
    finiteDimensional_cohomology_one_trivial_of_smooth F E
  have : E.IsCurveOver F :=
    (E.isProperVarietyOver_and_varietyDim_eq_one_iff_isCurveOver_of_isIntegral F).mp
      ⟨hSmooth.toIsProjectiveVarietyOver.toIsProperVarietyOver, hDim⟩
  have : ∀ y : CodimensionOnePoint E, IsDiscreteValuationRing (E.presheaf.stalk (y : E)) :=
    fun y ↦ have := Scheme.IsSmoothVarietyOver.isRegularLocalRing_stalk F (y : E); inferInstance
  let p₀ : E := O_E (IsLocalRing.closedPoint F)
  have : IsDiscreteValuationRing (E.presheaf.stalk p₀) := hDVR₀
  let P : Place F E.functionField := E.toPlace (k := F) p₀
  have hPdeg : P.degree = 1 :=
    (E.toPlace_degree_eq_residueDegree (k := F) p₀).trans (residueDegree_eq_one_of_section hsec _)
  have hIC : IsIntegrallyClosedIn F E.functionField :=
    E.isIntegrallyClosedIn_functionField_of_section (k := F) (x := p₀) hsec rfl
  have hFunc : IsFunctionField F E.functionField := Scheme.IsCurveOver.isFunctionField
  have hgF : genus F E.functionField = 1 := by
    rw [← E.genus_eq_genus_functionField_of_smooth (k := F)]
    exact hg
  obtain ⟨W, x, y, hW⟩ := Place.exists_isWeierstrassCoordinates_of_genus_eq_one hFunc hIC hgF hPdeg
  let e₀ : W.toAffine.FunctionField ≃ₐ[F] E.functionField :=
    W.toAffine.functionFieldEquivOfAdjoinEqTop hW.equation hW.transcendental_x
      (hW.adjoin_eq_top hFunc hPdeg)
  have hΔ : W.Δ ≠ 0 := by
    intro hΔ0
    have hgK :
        genus (AlgebraicClosure F) (W.baseChange (AlgebraicClosure F)).toAffine.FunctionField = 1 :=
      (genus_functionField_baseChange_algClosure_eq W e₀).trans hg
    have hΔK : (W.baseChange (AlgebraicClosure F)).Δ = 0 := by
      simp [WeierstrassCurve.baseChange, hΔ0]
    obtain ⟨x₀, y₀, heq₀, hns₀⟩ :=
      exists_singular_of_Δ_eq_zero (W.baseChange (AlgebraicClosure F)) hΔK
    have hsing : (W.baseChange (AlgebraicClosure F)).toAffine.IsSingular x₀ y₀ :=
      WeierstrassCurve.Affine.isSingular_iff_equation_and_not_nonsingular.mpr ⟨heq₀, hns₀⟩
    have hg₀ :
        genus (AlgebraicClosure F) (W.baseChange (AlgebraicClosure F)).toAffine.FunctionField = 0 :=
      (Place.isWeierstrassCoordinates_infinity
        (W.baseChange (AlgebraicClosure F)).toAffine).genus_eq_zero_of_isSingular
        (W.baseChange (AlgebraicClosure F)).toAffine.isFunctionField
        Place.degree_infinity hsing
    omega
  have : W.IsElliptic := (isElliptic_iff_Δ_ne_zero W).mpr hΔ
  let ψ : W.projModel.functionField ≃ₐ[F] E.functionField :=
    W.projModelFunctionFieldBaseAlgEquiv.trans e₀
  let e : E ≅ W.projModel :=
    E.isoOfFunctionFieldAlgEquiv (Scheme.IsCurveOver.valuationRing_stalk F E)
      (Scheme.IsCurveOver.valuationRing_stalk F W.projModel) ψ
  have he_over : e.hom.IsOver (Spec (.of F)) := by
    dsimp only [e]
    infer_instance
  have he_algHom : e.hom.functionFieldAlgHom F = ψ := by
    ext a
    simp [e]
  have hx_pull :
      e.hom.functionFieldMap (W.projModelFunctionFieldEquiv.symm W.toAffine.genericX) = x := by
    rw [← Scheme.Hom.functionFieldAlgHom_apply F e.hom,
      ← W.projModelFunctionFieldBaseAlgEquiv_symm_apply, he_algHom]
    simp [ψ, e₀, WeierstrassCurve.Affine.functionFieldLift_genericX]
  have hy_pull :
      e.hom.functionFieldMap (W.projModelFunctionFieldEquiv.symm W.toAffine.genericY) = y := by
    rw [← Scheme.Hom.functionFieldAlgHom_apply F e.hom,
      ← W.projModelFunctionFieldBaseAlgEquiv_symm_apply, he_algHom]
    simp [ψ, e₀, WeierstrassCurve.Affine.functionFieldLift_genericY]
  have hzero : O_E ≫ e.hom = W.projModelZero := by
    let s : Spec (.of F) ⟶ W.projModel := O_E ≫ e.hom
    have hs : s ≫ W.projModelOver = 𝟙 (Spec (.of F)) := by
      rw [← W.over_projModel, Category.assoc, comp_over, hsec]
    cases hpt : W.projModelPointsEquiv ⟨s, hs⟩ with
    | zero =>
      have hinj := W.projModelPointsEquiv.injective
        (hpt.trans W.projModelPointsEquiv_projModelZero.symm)
      exact congrArg Subtype.val hinj
    | some x₀ y₀ h₀ =>
      exfalso
      have hs_eq : s = (W.projModelPointsEquiv.symm (.some x₀ y₀ h₀)).1 :=
        (congrArg Subtype.val (W.projModelPointsEquiv.symm_apply_apply ⟨s, hs⟩)).symm.trans
          (congrArg (fun q ↦ (W.projModelPointsEquiv.symm q).1) hpt)
      rw [W.projModelPointsEquiv_symm_some h₀] at hs_eq
      let U : W.projModel.Opens :=
        Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2)
      have hp₀U : p₀ ∈ e.hom ⁻¹ᵁ U := by
        change e.hom (O_E (IsLocalRing.closedPoint F)) ∈ U
        change s (IsLocalRing.closedPoint F) ∈ U
        rw [hs_eq]
        dsimp only [U]
        rw [← Proj.opensRange_awayι _ _ (W.toProjective.coord_mem_grading 2) one_pos]
        exact ⟨_, rfl⟩
      let s_X : Γ(W.projModel, U) :=
        Proj.awayToSection W.toProjective.grading (W.toProjective.coord 2)
          (HomogeneousLocalization.Away.mk W.toProjective.grading
            (W.toProjective.coord_mem_grading 2) 1 (W.toProjective.coord 0)
            (by simpa using W.toProjective.coord_mem_grading 0))
      have hs_X_germ :
          W.projModelFunctionFieldBaseAlgEquiv (W.projModel.germToFunctionField U s_X) =
            W.toAffine.genericX := by
        rw [W.projModelFunctionFieldBaseAlgEquiv_apply]
        refine (W.projModelFunctionFieldEquiv_germToFunctionField_awayToSection_mk (n := 1)
          (p := MvPolynomial.X 0) (by simpa using W.toProjective.coord_mem_grading 0)).trans ?_
        simp [WeierstrassCurve.Affine.genericX_def]
      have hx_germ : E.germToFunctionField (e.hom ⁻¹ᵁ U) (e.hom.app U s_X) = x := by
        have hdom : IsDominant e.hom := inferInstance
        have hnat := e.hom.germToFunctionField_functionFieldMap U
        have hcomp_app := congrArg (fun f ↦ f s_X) hnat
        simp only [ConcreteCategory.comp_apply] at hcomp_app
        rw [← hcomp_app, ← Scheme.Hom.functionFieldAlgHom_apply F e.hom, he_algHom]
        simp [ψ, e₀, hs_X_germ, WeierstrassCurve.Affine.functionFieldLift_genericX]
      have hx_int : x ∈ P.integers := by
        rw [E.mem_toPlace_integers_iff_exists_stalk]
        refine ⟨E.presheaf.germ (e.hom ⁻¹ᵁ U) p₀ hp₀U (e.hom.app U s_X), ?_⟩
        rw [E.algebraMap_germ_eq_germToFunctionField hp₀U, hx_germ]
      have hord2 := hW.ord_x
      by_cases hx0 : x = 0
      · rw [hx0, P.ord_zero] at hord2
        omega
      · have hval : P.valuation x ≤ 1 := P.mem_integers_iff.mp hx_int
        rw [P.valuation_eq_exp_neg_ord hx0] at hval
        have hle : WithZero.exp (-P.ord x) ≤ WithZero.exp (0 : ℤ) := by simpa using hval
        have hneg : -P.ord x ≤ 0 := WithZero.exp_le_exp.mp hle
        omega
  exact ⟨W, x, y, e, hΔ, he_over, hzero, hx_pull, hy_pull, hW⟩

/-- **Proposition 1 (`\label{prop:weierstrass}`, `main.tex:101-111`)**: full characterization of
elliptic curves over an arbitrary field `F` in terms of projective Weierstrass models in `ℙ²_F`. -/
theorem prop_weierstrass :
    (∀ {E : Scheme.{u}} [E.Over (Spec (.of F))] {O_E : Spec (.of F) ⟶ E}
      (hE : IsEllipticCurveOver F E O_E),
      have : IsIntegral E := hE.isSmoothProjectiveVarietyOver.toIsIntegral
      have : IsDiscreteValuationRing (E.presheaf.stalk (O_E (IsLocalRing.closedPoint F))) :=
        hE.isDiscreteValuationRing_stalk_basePoint
      ∃ (W : WeierstrassCurve F) (x y : E.functionField) (e : E ≅ W.projModel),
        W.Δ ≠ 0 ∧
        e.hom.IsOver (Spec (.of F)) ∧
        O_E ≫ e.hom = W.projModelZero ∧
        e.hom.functionFieldMap (W.projModelFunctionFieldEquiv.symm W.toAffine.genericX) = x ∧
        e.hom.functionFieldMap (W.projModelFunctionFieldEquiv.symm W.toAffine.genericY) = y ∧
        (E.toPlace (k := F) (O_E (IsLocalRing.closedPoint F))).IsWeierstrassCoordinates W x y) ∧
    (∀ W : WeierstrassCurve F, W.Δ ≠ 0 → IsEllipticCurveOver F W.projModel W.projModelZero) :=
  ⟨fun hE ↦ prop_weierstrass_forward hE, prop_weierstrass_converse⟩

end PropositionOne

section Witnesses

/-- Non-vacuity witness in characteristic `2`: `Y² + Y = X³ + X` over `ZMod 2` defines a smooth
projective elliptic curve in `ℙ²` with base point `[0 : 1 : 0]`. -/
theorem charTwoWitnessCurve_isEllipticCurveOver :
    IsEllipticCurveOver (ZMod 2) charTwoWitnessCurve.projModel charTwoWitnessCurve.projModelZero :=
  prop_weierstrass_converse charTwoWitnessCurve (by
    rw [Δ_eq_expanded, charTwoWitnessCurve_def]
    decide)

/-- Non-vacuity witness in characteristic `3`: `Y² + Y = X³ - X` over `ZMod 3` defines a smooth
projective elliptic curve in `ℙ²` with base point `[0 : 1 : 0]`. -/
theorem charThreeWitnessCurve_isEllipticCurveOver :
    IsEllipticCurveOver (ZMod 3) charThreeWitnessCurve.projModel
      charThreeWitnessCurve.projModelZero :=
  prop_weierstrass_converse charThreeWitnessCurve (by
    rw [Δ_eq_expanded, charThreeWitnessCurve_def]
    decide)

/-- Non-vacuity witness in characteristic `0`: `Y² + Y = X³ - X` over `ℚ` defines a smooth
projective elliptic curve in `ℙ²` with base point `[0 : 1 : 0]`. -/
theorem rationalWitnessCurve_isEllipticCurveOver :
    IsEllipticCurveOver ℚ rationalWitnessCurve.projModel rationalWitnessCurve.projModelZero :=
  prop_weierstrass_converse rationalWitnessCurve (by
    rw [Δ_eq_expanded, rationalWitnessCurve_def]
    norm_num)

/-- Cuspidal singular Weierstrass curve `Y² = X³` over `ℚ` (`Δ = 0`), illustrating sharpness of
the nonzero-discriminant hypothesis in Proposition 1. -/
def singularWitnessCurve : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, 0, 0⟩

/-- Explicit definition of `singularWitnessCurve`. -/
theorem singularWitnessCurve_def :
    singularWitnessCurve = (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve ℚ) := by
  rfl

/-- Sharpness witness for Proposition 1: the cuspidal cubic `Y² = X³` over `ℚ` has `Δ = 0` and is
not an elliptic curve over `ℚ`. -/
theorem singularWitnessCurve_not_isEllipticCurveOver :
    singularWitnessCurve.Δ = 0 ∧
      ¬ IsEllipticCurveOver ℚ singularWitnessCurve.projModel
        singularWitnessCurve.projModelZero := by
  have hΔ : singularWitnessCurve.Δ = 0 := by
    rw [Δ_eq_expanded]
    simp [singularWitnessCurve]
  refine ⟨hΔ, fun hE ↦ ?_⟩
  exact (isEllipticCurveOver_projModel_iff_Δ_ne_zero singularWitnessCurve).mp hE hΔ

end Witnesses

end Papers.arxiv_2302_10640
