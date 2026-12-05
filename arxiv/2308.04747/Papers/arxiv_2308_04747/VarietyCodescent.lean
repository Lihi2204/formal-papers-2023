module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guram Samsonadze, Dali Zangurashvili,
   "Descent in the dual category of ternary rings", arXiv:2308.04747 (v1),
   https://arxiv.org/abs/2308.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04747.Codescent
public import Papers.arxiv_2308_04747.VarietyRewriting

import Mathlib.Logic.Small.Basic
import TauCeti.ModelTheory.Term.Substitution

/-!
# Codescent and Effective Codescent Morphisms in Varieties of Universal Algebras

This module formalizes Zangurashvili's congruence-extension and `0`-ideal-extension criteria for
codescent morphisms under strong amalgamation and the Samsonadze–Zangurashvili effective-codescent
criterion for convergent rewriting varieties from Section 2 of Guram Samsonadze and Dali
Zangurashvili, *Descent in the dual category of ternary rings* (`arXiv:2308.04747v1`), in Lean with
standard axioms.

## Main declarations

- `Papers.«arxiv-2308.04747».SatisfiesCongruenceExtension`,
  `Papers.«arxiv-2308.04747».SatisfiesZeroIdealExtension`,
  `Papers.«arxiv-2308.04747».hasCongruenceExtension_iff_forall`,
  `Papers.«arxiv-2308.04747».hasZeroIdealExtension_iff_forall`,
  `Papers.«arxiv-2308.04747».satisfiesCongruenceExtension_iff_satisfiesZeroIdealExtension`:
  per-morphism congruence extension and `0`-ideal extension properties in `VarietyAlg K` and their
  equivalence in `0`-ideal-determined varieties.
- `Papers.«arxiv-2308.04747».isCodescentMorphism_iff_satisfiesCongruenceExtension`,
  `Papers.«arxiv-2308.04747».isCodescentMorphism_iff_satisfiesZeroIdealExtension`,
  `Papers.«arxiv-2308.04747».isCodescentMorphism_tfae`: three-way equivalence between codescent,
  congruence extension, and `0`-ideal extension under strong amalgamation and `0`-ideal
  determination.
- `Papers.«arxiv-2308.04747».isCodescentMorphism_map_iff_of_isEquivalence`,
  `Papers.«arxiv-2308.04747».isEffectiveCodescentMorphism_map_iff_of_isEquivalence`:
  invariance of codescent and effective codescent morphisms under equivalences of categories with
  pushouts and equalizers.
- `Papers.«arxiv-2308.04747».isEffectiveCodescentMorphism_of_isCodescentMorphism_trsVariety`,
  `Papers.«arxiv-2308.04747».isEffectiveCodescentMorphism_iff_isCodescentMorphism_trsVariety`:
  every codescent morphism in a convergent rewriting variety satisfying `(*)`, `(**)`, and `(***)`
  is an effective codescent morphism.

## Source correspondence

- `main.tex`, lines 181–199.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_04747

open CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language

universe u w

/-! ### Per-Morphism Congruence Extension, `0`-Ideal Extension, and Codescent Criterion -/

section PerMorphismExtension

variable {L : FirstOrder.Language.{u, 0}} {K : Set (Bundled.{max u w} L.Structure)}

/-- A morphism `p : B ⟶ E` in `VarietyAlg K` satisfies the congruence extension property if every
congruence on `B` is the pullback `θE.comap p` of some congruence `θE` on `E`. -/
def SatisfiesCongruenceExtension {B E : VarietyAlg K} (p : B ⟶ E) : Prop :=
  ∀ θB : L.Congruence B, ∃ θE : L.Congruence E, θE.comap p = θB
/-- Definitional expansion of `SatisfiesCongruenceExtension`. -/
theorem satisfiesCongruenceExtension_def {B E : VarietyAlg K} (p : B ⟶ E) :
    SatisfiesCongruenceExtension p =
      (∀ θB : L.Congruence B, ∃ θE : L.Congruence E, θE.comap p = θB) := rfl
/-- Characterization of `SatisfiesCongruenceExtension`. -/
@[simp, grind =] theorem satisfiesCongruenceExtension_iff {B E : VarietyAlg K} (p : B ⟶ E) :
    SatisfiesCongruenceExtension p ↔
      ∀ θB : L.Congruence B, ∃ θE : L.Congruence E, θE.comap p = θB := Iff.rfl

/-- Variety-wide `HasCongruenceExtension K` holds iff every injective morphism in `VarietyAlg K`
satisfies `SatisfiesCongruenceExtension`. -/
theorem hasCongruenceExtension_iff_forall :
    HasCongruenceExtension K ↔
      ∀ ⦃B E : VarietyAlg K⦄ (p : B ⟶ E), Function.Injective p →
        SatisfiesCongruenceExtension p := Iff.rfl

/-- A morphism `p : B ⟶ E` in `VarietyAlg K` satisfies the `0`-ideal extension property relative to
`z : L.Constants` if every `0`-ideal `IB` of `B` equals `p ⁻¹' IE` for some `0`-ideal `IE` of
`E`. -/
def SatisfiesZeroIdealExtension (z : L.Constants) {B E : VarietyAlg K} (p : B ⟶ E) : Prop :=
  ∀ IB : Set B, IsZeroIdeal K z IB → ∃ IE : Set E, IsZeroIdeal K z IE ∧ p ⁻¹' IE = IB
/-- Definitional expansion of `SatisfiesZeroIdealExtension`. -/
theorem satisfiesZeroIdealExtension_def (z : L.Constants) {B E : VarietyAlg K} (p : B ⟶ E) :
    SatisfiesZeroIdealExtension z p =
      (∀ IB : Set B, IsZeroIdeal K z IB → ∃ IE : Set E, IsZeroIdeal K z IE ∧ p ⁻¹' IE = IB) := rfl
/-- Characterization of `SatisfiesZeroIdealExtension`. -/
@[simp, grind =] theorem satisfiesZeroIdealExtension_iff (z : L.Constants) {B E : VarietyAlg K}
    (p : B ⟶ E) :
    SatisfiesZeroIdealExtension z p ↔
      ∀ IB : Set B, IsZeroIdeal K z IB → ∃ IE : Set E, IsZeroIdeal K z IE ∧ p ⁻¹' IE = IB :=
  Iff.rfl

/-- Variety-wide `HasZeroIdealExtension K z` holds iff every injective morphism in `VarietyAlg K`
satisfies `SatisfiesZeroIdealExtension z`. -/
theorem hasZeroIdealExtension_iff_forall (z : L.Constants) :
    HasZeroIdealExtension K z ↔
      ∀ ⦃B E : VarietyAlg K⦄ (p : B ⟶ E), Function.Injective p →
        SatisfiesZeroIdealExtension z p := Iff.rfl

/-- In any `0`-ideal-determined variety `(K, z)`, an arbitrary morphism `p : B ⟶ E` in
`VarietyAlg K` satisfies the congruence extension property iff it satisfies the `0`-ideal extension
property. -/
theorem satisfiesCongruenceExtension_iff_satisfiesZeroIdealExtension {z : L.Constants}
    (hdet : IsZeroIdealDetermined K z) {B E : VarietyAlg K} (p : B ⟶ E) :
    SatisfiesCongruenceExtension p ↔ SatisfiesZeroIdealExtension z p := by
  refine ⟨fun hCEP IB hIB ↦ ?_, fun hIEP θB ↦ ?_⟩
  · obtain ⟨θB, rfl⟩ := (hdet B).2 IB hIB
    obtain ⟨θE, hθE⟩ := hCEP θB
    refine ⟨zeroClass z θE, isZeroIdeal_zeroClass K z E θE, ?_⟩
    rw [← zeroClass_comap, hθE]
  · obtain ⟨IE, hIE, hpre⟩ := hIEP (zeroClass z θB) (isZeroIdeal_zeroClass K z B θB)
    obtain ⟨θE, rfl⟩ := (hdet E).2 IE hIE
    refine ⟨θE, (hdet B).1 _ _ ?_⟩
    rw [zeroClass_comap, hpre]

/-- Every morphism in `VarietyAlg K` satisfying `SatisfiesCongruenceExtension` is injective. -/
theorem SatisfiesCongruenceExtension.injective {B E : VarietyAlg K} {p : B ⟶ E}
    (hp : SatisfiesCongruenceExtension p) : Function.Injective p := fun b₁ b₂ hb ↦ by
  obtain ⟨θE, hθE⟩ := hp (Congruence.ker (Language.Hom.id L B))
  have h : (θE.comap p) b₁ b₂ := by change θE (p b₁) (p b₂); rw [hb]; exact θE.refl _
  rwa [hθE] at h

variable [L.IsAlgebraic] [IsVariety K]

/-- Every morphism in `VarietyAlg K` satisfying `SatisfiesCongruenceExtension` is a monomorphism. -/
theorem SatisfiesCongruenceExtension.mono {B E : VarietyAlg K} {p : B ⟶ E}
    (hp : SatisfiesCongruenceExtension p) : Mono p :=
  (mono_iff_injective p).mpr hp.injective

private def quotientAlg {A : VarietyAlg K} (θ : L.Congruence A) : VarietyAlg K :=
  VarietyAlg.of θ.Quotient (mem_of_surjective θ.quotMk θ.quotMk_surjective)
private def quotientAlgHom {A : VarietyAlg K} (θ : L.Congruence A) : A ⟶ quotientAlg θ := θ.quotMk

/-- Under strong amalgamation, a morphism `p : B ⟶ E` in `VarietyAlg K` is a codescent morphism iff
it satisfies the congruence extension property. -/
theorem isCodescentMorphism_iff_satisfiesCongruenceExtension
    (hSA : HasStrongAmalgamation K) {B E : VarietyAlg K} (p : B ⟶ E) :
    IsCodescentMorphism p ↔ SatisfiesCongruenceExtension p := by
  have hBin : HasBinaryStrongAmalgamation K := hasStrongAmalgamation_iff_binary.mp hSA
  have hCodeIff : IsCodescentMorphism p ↔
      ∀ ⦃C : VarietyAlg K⦄ (φ : B ⟶ C), Function.Injective (Limits.pushout.inl φ p) := by
    rw [isCodescentMorphism_iff_isCouniversalRegularMono, isCouniversalRegularMono_iff]
    exact forall₂_congr fun C φ ↦
      isRegularMono_iff_injective_of_hasBinaryStrongAmalgamation hBin _
  rw [hCodeIff]
  refine ⟨fun hInl θB ↦ ?_, fun hCEP C φ ↦ ?_⟩
  · let π : B ⟶ quotientAlg θB := quotientAlgHom θB
    have hinj : Function.Injective (Limits.pushout.inl π p) := hInl π
    let P : VarietyAlg K := Limits.pushout π p
    let inrHom : E ⟶ P := Limits.pushout.inr π p
    refine ⟨Congruence.ker (inrHom : E →[L] P), Congruence.ext fun b₁ b₂ ↦ ?_⟩
    change inrHom (p b₁) = inrHom (p b₂) ↔ θB b₁ b₂
    have hcond₁ : inrHom (p b₁) = (Limits.pushout.inl π p) (π b₁) :=
      (DFunLike.congr_fun (Limits.pushout.condition (f := π) (g := p)) b₁).symm
    have hcond₂ : inrHom (p b₂) = (Limits.pushout.inl π p) (π b₂) :=
      (DFunLike.congr_fun (Limits.pushout.condition (f := π) (g := p)) b₂).symm
    rw [hcond₁, hcond₂, hinj.eq_iff]; exact θB.quotMk_eq_iff
  · let θB : L.Congruence B := Congruence.ker (φ : B →[L] C)
    let π : B ⟶ quotientAlg θB := quotientAlgHom θB
    let ι : quotientAlg θB ⟶ C := Congruence.kerLift (φ : B →[L] C)
    have hι_inj : Function.Injective ι := Congruence.kerLift_injective (φ : B →[L] C)
    have hπι : π ≫ ι = φ := VarietyAlg.hom_ext fun _ ↦ rfl
    obtain ⟨θE, hθE⟩ := hCEP θB
    let πE : E ⟶ quotientAlg θE := quotientAlgHom θE
    have hle : θB ≤ Congruence.ker ((p ≫ πE : B ⟶ quotientAlg θE) : B →[L] quotientAlg θE) :=
      fun b₁ b₂ hb ↦ θE.quotMk_eq_iff.mpr (by change (θE.comap (p : B →[L] E)) b₁ b₂; rwa [hθE])
    let pBar : quotientAlg θB ⟶ quotientAlg θE := θB.lift (p ≫ πE) hle
    have hpBar_inj : Function.Injective pBar := by
      change Function.Injective (θB.lift (p ≫ πE) hle)
      rw [Congruence.injective_lift_iff hle]
      refine le_antisymm hle fun b₁ b₂ hb ↦ ?_
      change πE (p b₁) = πE (p b₂) at hb; rw [← hθE]; exact θE.quotMk_eq_iff.mp hb
    have hπpBar : π ≫ pBar = p ≫ πE := θB.lift_comp_quotMk _ hle
    obtain ⟨D, n₁, n₂, hn₁, _, hcomm, _⟩ := hBin ι pBar hι_inj hpBar_inj
    have hsq : φ ≫ n₁ = p ≫ (πE ≫ n₂) := by
      rw [← hπι, Category.assoc, hcomm, ← Category.assoc, hπpBar, Category.assoc]
    let w : Limits.pushout φ p ⟶ D := Limits.pushout.desc n₁ (πE ≫ n₂) hsq
    have hwinl : Limits.pushout.inl φ p ≫ w = n₁ := Limits.pushout.inl_desc _ _ _
    exact fun x₁ x₂ hx ↦ hn₁ <| by
      rw [← DFunLike.congr_fun hwinl x₁, ← DFunLike.congr_fun hwinl x₂]
      exact congrArg w hx

/-- Under strong amalgamation and `0`-ideal determination, a morphism `p : B ⟶ E` in
`VarietyAlg K` is a codescent morphism iff it satisfies the `0`-ideal extension property. -/
theorem isCodescentMorphism_iff_satisfiesZeroIdealExtension
    (hSA : HasStrongAmalgamation K) {z : L.Constants} (hdet : IsZeroIdealDetermined K z)
    {B E : VarietyAlg K} (p : B ⟶ E) :
    IsCodescentMorphism p ↔ SatisfiesZeroIdealExtension z p :=
  (isCodescentMorphism_iff_satisfiesCongruenceExtension hSA p).trans
    (satisfiesCongruenceExtension_iff_satisfiesZeroIdealExtension hdet p)

/-- Under strong amalgamation and `0`-ideal determination, codescent, congruence extension, and
`0`-ideal extension are equivalent for every morphism `p : B ⟶ E` in `VarietyAlg K`. -/
theorem isCodescentMorphism_tfae
    (hSA : HasStrongAmalgamation K) {z : L.Constants} (hdet : IsZeroIdealDetermined K z)
    {B E : VarietyAlg K} (p : B ⟶ E) :
    List.TFAE
      [IsCodescentMorphism p, SatisfiesCongruenceExtension p, SatisfiesZeroIdealExtension z p] := by
  tfae_have 1 ↔ 2 := isCodescentMorphism_iff_satisfiesCongruenceExtension hSA p
  tfae_have 2 ↔ 3 := satisfiesCongruenceExtension_iff_satisfiesZeroIdealExtension hdet p
  tfae_finish

end PerMorphismExtension

/-! ### Equivalence Invariance of Codescent and Effective Codescent Morphisms -/

section EquivalenceInvariance

universe v₁ v₂ u₁ u₂

private lemma isRegularMono_map_of_isEquivalence
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) [F.IsEquivalence] {X Y : C} (f : X ⟶ Y) [IsRegularMono f] :
    IsRegularMono (F.map f) := by
  let rm := IsRegularMono.getStruct f
  refine ⟨⟨{
    Z := F.obj rm.Z
    left := F.map rm.left
    right := F.map rm.right
    w := by rw [← F.map_comp, rm.w, F.map_comp]
    isLimit := isLimitForkMapOfIsLimit F rm.w rm.isLimit }⟩⟩

private lemma isCodescentMorphism_of_isEquivalence_iso
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasPushouts C] [HasEqualizers C] [HasPushouts D] [HasEqualizers D]
    (F : C ⥤ D) [F.IsEquivalence] {B E : C} {B' E' : D} {p : B ⟶ E} {p' : B' ⟶ E'}
    (iB : F.obj B ≅ B') (iE : F.obj E ≅ E') (hcomm : F.map p ≫ iE.hom = iB.hom ≫ p')
    (hp : IsCodescentMorphism p) :
    IsCodescentMorphism p' := by
  rw [isCodescentMorphism_iff_isCouniversalRegularMono] at hp ⊢
  intro W ψ
  let e : C ≌ D := F.asEquivalence
  let Z : C := e.inverse.obj W
  let eW : F.obj Z ≅ W := e.counitIso.app W
  let φ : B ⟶ Z := F.preimage (iB.hom ≫ ψ ≫ eW.inv)
  have hφ : F.map φ ≫ eW.hom = iB.hom ≫ ψ := by
    rw [F.map_preimage, Category.assoc, Category.assoc, eW.inv_hom_id, Category.comp_id]
  have hrm : IsRegularMono (F.map (Limits.pushout.inl φ p)) :=
    have := hp φ
    isRegularMono_map_of_isEquivalence F (Limits.pushout.inl φ p)
  let sqF : IsPushout (F.map φ) (F.map p)
      (F.map (Limits.pushout.inl φ p)) (F.map (Limits.pushout.inr φ p)) :=
    (IsPushout.of_hasPushout φ p).map F
  have hsq' : ψ ≫ (eW.inv ≫ F.map (Limits.pushout.inl φ p)) =
      p' ≫ (iE.inv ≫ F.map (Limits.pushout.inr φ p)) := by
    rw [← cancel_epi iB.hom, ← Category.assoc, ← hφ, Category.assoc, eW.hom_inv_id_assoc, sqF.w,
      ← Category.assoc, ← hcomm, Category.assoc, iE.hom_inv_id_assoc]
  let sq' : IsPushout ψ p'
      (eW.inv ≫ F.map (Limits.pushout.inl φ p)) (iE.inv ≫ F.map (Limits.pushout.inr φ p)) :=
    { w := hsq'
      isColimit' := ⟨PushoutCocone.IsColimit.mk _
        (fun s ↦ sqF.desc (eW.hom ≫ s.inl) (iE.hom ≫ s.inr) (by
          rw [← Category.assoc, hφ, Category.assoc, s.condition, ← Category.assoc, ← hcomm,
            Category.assoc]))
        (fun s ↦ by rw [Category.assoc, sqF.inl_desc, eW.inv_hom_id_assoc])
        (fun s ↦ by rw [Category.assoc, sqF.inr_desc, iE.inv_hom_id_assoc])
        (fun s m hm₁ hm₂ ↦ sqF.hom_ext
          (by rw [sqF.inl_desc, ← hm₁, ← Category.assoc, eW.hom_inv_id_assoc])
          (by rw [sqF.inr_desc, ← hm₂, ← Category.assoc, iE.hom_inv_id_assoc]))⟩ }
  let eP : F.obj (Limits.pushout φ p) ≅ Limits.pushout ψ p' :=
    { hom := sq'.desc (Limits.pushout.inl ψ p') (Limits.pushout.inr ψ p')
        Limits.pushout.condition
      inv := Limits.pushout.desc _ _ sq'.w
      hom_inv_id := sq'.hom_ext
        (by rw [sq'.inl_desc_assoc, Limits.pushout.inl_desc, Category.comp_id])
        (by rw [sq'.inr_desc_assoc, Limits.pushout.inr_desc, Category.comp_id])
      inv_hom_id := Limits.pushout.hom_ext
        (by rw [Limits.pushout.inl_desc_assoc, sq'.inl_desc, Category.comp_id])
        (by rw [Limits.pushout.inr_desc_assoc, sq'.inr_desc, Category.comp_id]) }
  have heP : (eW.inv ≫ F.map (Limits.pushout.inl φ p)) ≫ eP.hom = Limits.pushout.inl ψ p' :=
    sq'.inl_desc _ _ _
  let eArr : Arrow.mk (F.map (Limits.pushout.inl φ p)) ≅ Arrow.mk (Limits.pushout.inl ψ p') :=
    Arrow.isoMk eW eP (by dsimp; rw [← heP, ← Category.assoc, eW.hom_inv_id_assoc])
  exact ⟨⟨RegularMono.ofArrowIso eArr hrm.regularMono.some⟩⟩

/-- An equivalence of categories with pushouts and equalizers preserves and reflects codescent
morphisms. -/
theorem isCodescentMorphism_map_iff_of_isEquivalence
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasPushouts C] [HasEqualizers C] [HasPushouts D] [HasEqualizers D]
    (F : C ⥤ D) [F.IsEquivalence] {B E : C} (p : B ⟶ E) :
    IsCodescentMorphism (F.map p) ↔ IsCodescentMorphism p := by
  refine ⟨fun hpF ↦ ?_, fun hp ↦
    isCodescentMorphism_of_isEquivalence_iso F (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) hp⟩
  let e : C ≌ D := F.asEquivalence
  have hnat : e.inverse.map (F.map p) ≫ e.unitIso.inv.app E = e.unitIso.inv.app B ≫ p :=
    e.unitIso.inv.naturality p
  exact isCodescentMorphism_of_isEquivalence_iso e.inverse
    (e.unitIso.app B).symm (e.unitIso.app E).symm hnat hpF

private def isSplitEqualizerOfNatIsoEquiv
    {X₁ : Type*} [Category* X₁] {Y₁ : Type*} [Category* Y₁]
    {F₁ F₂ : X₁ ⥤ Y₁} (e : F₁ ≅ F₂) {A B : X₁} (f g : A ⟶ B) {W : Y₁} {ι : W ⟶ F₁.obj A}
    (se : IsSplitEqualizer (F₁.map f) (F₁.map g) ι) :
    IsSplitEqualizer (F₂.map f) (F₂.map g) (ι ≫ e.hom.app A) where
  leftRetraction := e.inv.app A ≫ se.leftRetraction
  rightRetraction := e.inv.app B ≫ se.rightRetraction ≫ e.hom.app A
  condition := by
    rw [Category.assoc, ← e.hom.naturality f, ← Category.assoc, se.condition,
      Category.assoc, e.hom.naturality g, Category.assoc]
  ι_leftRetraction := by rw [Category.assoc, Iso.hom_inv_id_app_assoc, se.ι_leftRetraction]
  bottom_rightRetraction := by
    rw [← Category.assoc (F₂.map g), e.inv.naturality g, Category.assoc (e.inv.app A),
      se.bottom_rightRetraction_assoc, Iso.inv_hom_id_app]
  top_rightRetraction := by
    rw [← Category.assoc (F₂.map f), e.inv.naturality f, Category.assoc (e.inv.app A),
      se.top_rightRetraction_assoc, Category.assoc]

private lemma isEffectiveCodescentMorphism_of_isEquivalence_iso
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasPushouts C] [HasEqualizers C] [HasPushouts D] [HasEqualizers D]
    (F : C ⥤ D) [F.IsEquivalence] {B E : C} {B' E' : D} {p : B ⟶ E} {p' : B' ⟶ E'}
    (iB : F.obj B ≅ B') (iE : F.obj E ≅ E') (hcomm : F.map p ≫ iE.hom = iB.hom ≫ p')
    (hp : IsEffectiveCodescentMorphism p) :
    IsEffectiveCodescentMorphism p' := by
  have hp'_code : IsCodescentMorphism p' :=
    isCodescentMorphism_of_isEquivalence_iso F iB iE hcomm hp.isCodescentMorphism
  obtain ⟨_⟩ := hp
  have : (Under.pushout p').ReflectsIsomorphisms := hp'_code.reflectsIsomorphisms
  let e : C ≌ D := F.asEquivalence
  let eqvMap {U V : D} (i : U ≅ V) : Under U ≌ Under V :=
    CategoryTheory.Equivalence.mk (Under.map i.inv) (Under.map i.hom)
      ((Under.mapId U).symm ≪≫
        Under.mapCongr (𝟙 U) (i.hom ≫ i.inv) i.hom_inv_id.symm ≪≫ Under.mapComp i.hom i.inv)
      ((Under.mapComp i.inv i.hom).symm ≪≫
        Under.mapCongr (i.inv ≫ i.hom) (𝟙 V) i.inv_hom_id ≪≫ Under.mapId V)
  let eB : Under B ≌ Under B' := (Under.postEquiv B e).trans (eqvMap iB)
  let eE : Under E ≌ Under E' := (Under.postEquiv E e).trans (eqvMap iE)
  have hRightEq : ∀ Z : Under E',
      p ≫ e.unitIso.hom.app E ≫ e.inverse.map (iE.hom ≫ Z.hom) =
        e.unitIso.hom.app B ≫ e.inverse.map (iB.hom ≫ p' ≫ Z.hom) := fun Z ↦ by
    have hnat : p ≫ e.unitIso.hom.app E = e.unitIso.hom.app B ≫ e.inverse.map (F.map p) :=
      e.unitIso.hom.naturality p
    rw [← Category.assoc p, hnat, Category.assoc, ← e.inverse.map_comp,
      ← Category.assoc (F.map p), hcomm, Category.assoc]
  let isoR : Under.map p' ⋙ eB.inverse ≅ eE.inverse ⋙ Under.map p :=
    NatIso.ofComponents
      (fun Z ↦ Under.isoMk (Iso.refl (e.inverse.obj Z.right)) (by
        change (e.unitIso.hom.app B ≫ e.inverse.map (iB.hom ≫ p' ≫ Z.hom)) ≫
            𝟙 (e.inverse.obj Z.right) =
          p ≫ e.unitIso.hom.app E ≫ e.inverse.map (iE.hom ≫ Z.hom)
        rw [Category.comp_id]
        exact (hRightEq Z).symm))
      (fun u ↦ Under.UnderMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm))
  let isoL : eB.functor ⋙ Under.pushout p' ≅ Under.pushout p ⋙ eE.functor :=
    (conjugateIsoEquiv ((Under.mapPushoutAdj p).comp eE.toAdjunction)
      (eB.toAdjunction.comp (Under.mapPushoutAdj p'))).symm isoR.symm
  let β : eB.inverse ⋙ Under.pushout p ≅ Under.pushout p' ⋙ eE.inverse :=
    Functor.isoWhiskerLeft eB.inverse
        (Functor.isoWhiskerRight (Functor.rightUnitor (Under.pushout p)).symm (𝟭 _) ≪≫
          Functor.isoWhiskerLeft (Under.pushout p) eE.unitIso ≪≫
          (Functor.associator (Under.pushout p) eE.functor eE.inverse).symm ≪≫
          Functor.isoWhiskerRight isoL.symm eE.inverse) ≪≫
      (Functor.associator eB.inverse (eB.functor ⋙ Under.pushout p') eE.inverse).symm ≪≫
      Functor.isoWhiskerRight
        ((Functor.associator eB.inverse eB.functor (Under.pushout p')).symm ≪≫
          Functor.isoWhiskerRight eB.counitIso (Under.pushout p') ≪≫
          Functor.leftUnitor (Under.pushout p'))
        eE.inverse
  refine isEffectiveCodescentMorphism_of_reflectsIsomorphisms_of_preservesCosplitEqualizers p'
    fun {X Y} f g _ ↦ ?_
  let se' := HasSplitEqualizer.isSplitEqualizer ((Under.pushout p').map f)
    ((Under.pushout p').map g)
  let se₀ := isSplitEqualizerOfNatIsoEquiv β.symm f g (se'.map eE.inverse)
  have : (Under.pushout p).IsCosplitPair (eB.inverse.map f) (eB.inverse.map g) := ⟨⟨_, _, ⟨se₀⟩⟩⟩
  have : CreatesLimit (parallelPair (eB.inverse.map f) (eB.inverse.map g)) (Under.pushout p) :=
    Comonad.createsFSplitEqualizersOfComonadic (F := Under.pushout p)
      (eB.inverse.map f) (eB.inverse.map g)
  have : PreservesLimit (parallelPair (eB.inverse.map f) (eB.inverse.map g)) (Under.pushout p) :=
    preservesLimit_of_createsLimit_and_hasLimit _ _
  let K := parallelPair f g
  have : PreservesLimit
      (parallelPair ((K ⋙ eB.inverse).map WalkingParallelPairHom.left)
        ((K ⋙ eB.inverse).map WalkingParallelPairHom.right))
      (Under.pushout p) :=
    inferInstanceAs (PreservesLimit (parallelPair (eB.inverse.map f) (eB.inverse.map g))
      (Under.pushout p))
  have : PreservesLimit (K ⋙ eB.inverse) (Under.pushout p) :=
    preservesLimit_of_iso_diagram (Under.pushout p) (diagramIsoParallelPair (K ⋙ eB.inverse)).symm
  have : PreservesLimit K (eB.inverse ⋙ Under.pushout p) := comp_preservesLimit _ _
  have : PreservesLimit K (Under.pushout p' ⋙ eE.inverse) := preservesLimit_of_natIso _ β
  exact preservesLimit_of_reflects_of_preserves (Under.pushout p') eE.inverse

/-- An equivalence of categories with pushouts and equalizers preserves and reflects effective
codescent morphisms. -/
theorem isEffectiveCodescentMorphism_map_iff_of_isEquivalence
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasPushouts C] [HasEqualizers C] [HasPushouts D] [HasEqualizers D]
    (F : C ⥤ D) [F.IsEquivalence] {B E : C} (p : B ⟶ E) :
    IsEffectiveCodescentMorphism (F.map p) ↔ IsEffectiveCodescentMorphism p := by
  refine ⟨fun hpF ↦ ?_, fun hp ↦
    isEffectiveCodescentMorphism_of_isEquivalence_iso F (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) hp⟩
  let e : C ≌ D := F.asEquivalence
  have hnat : e.inverse.map (F.map p) ≫ e.unitIso.inv.app E = e.unitIso.inv.app B ≫ p :=
    e.unitIso.inv.naturality p
  exact isEffectiveCodescentMorphism_of_isEquivalence_iso e.inverse
    (e.unitIso.app B).symm (e.unitIso.app E).symm hnat hpF

end EquivalenceInvariance

/-! ### Effective Codescent in Convergent Rewriting Varieties -/

section EffectiveCodescentTrsVariety

private noncomputable def isoOfIsPushout {C_cat : Type*} [Category* C_cat]
    {W X Y P Q : C_cat} {f : W ⟶ X} {g : W ⟶ Y}
    {inl₁ : X ⟶ P} {inr₁ : Y ⟶ P} (sq₁ : IsPushout f g inl₁ inr₁)
    {inl₂ : X ⟶ Q} {inr₂ : Y ⟶ Q} (sq₂ : IsPushout f g inl₂ inr₂) : P ≅ Q where
  hom := sq₁.desc inl₂ inr₂ sq₂.w
  inv := sq₂.desc inl₁ inr₁ sq₁.w
  hom_inv_id := sq₁.hom_ext
    (by rw [sq₁.inl_desc_assoc, sq₂.inl_desc, Category.comp_id])
    (by rw [sq₁.inr_desc_assoc, sq₂.inr_desc, Category.comp_id])
  inv_hom_id := sq₂.hom_ext
    (by rw [sq₂.inl_desc_assoc, sq₁.inl_desc, Category.comp_id])
    (by rw [sq₂.inr_desc_assoc, sq₁.inr_desc, Category.comp_id])

private lemma isPushout_underMapPushoutAdj_unit {C_cat : Type*} [Category* C_cat]
    {B E : C_cat} (p : B ⟶ E) [HasPushoutsAlong p] (X : Under B) :
    IsPushout X.hom p ((Under.mapPushoutAdj p).unit.app X).right
      ((Under.pushout p).obj X).hom := by
  have h₁ : ((Under.mapPushoutAdj p).unit.app X).right = Limits.pushout.inl X.hom p :=
    congrArg CommaMorphism.right (Under.mapPushoutAdj_unit_app p X)
  have h₂ : ((Under.pushout p).obj X).hom = Limits.pushout.inr X.hom p := rfl
  exact h₁ ▸ h₂ ▸ IsPushout.of_hasPushout X.hom p

private def rangeSubstructure {L : FirstOrder.Language.{u, 0}}
    {K : Set (Bundled.{max u w} L.Structure)} {X Y : VarietyAlg K} (h : X ⟶ Y) :
    L.Substructure Y where
  carrier := Set.range h
  fun_mem fn ys hys := by
    choose xs hxs using hys
    exact ⟨Structure.funMap fn xs,
      (HomClass.map_fun h fn xs).trans (congrArg (Structure.funMap fn) (funext hxs))⟩

private lemma pushout_inr_surjective_of_inl_surjective {L : FirstOrder.Language.{u, 0}}
    [L.IsAlgebraic] {K : Set (Bundled.{max u w} L.Structure)} [IsVariety K]
    {X Y Z : VarietyAlg K} {f : X ⟶ Y} (hf : Function.Surjective f) (g : X ⟶ Z) :
    Function.Surjective (Limits.pushout.inr f g) := by
  let P : VarietyAlg K := Limits.pushout f g
  let inl : Y ⟶ P := Limits.pushout.inl f g
  let inr : Z ⟶ P := Limits.pushout.inr f g
  let S : L.Substructure P := rangeSubstructure inr
  let R_alg : VarietyAlg K := VarietyAlg.of S (mem_of_embedding S.subtype)
  let ιR : R_alg ⟶ P := S.subtype.toHom
  have hιR_mono : Mono ιR := (mono_iff_injective ιR).mpr Subtype.val_injective
  have hinl_mem : ∀ y : Y, inl y ∈ S := fun y ↦ by
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨g x, (DFunLike.congr_fun (Limits.pushout.condition (f := f) (g := g)) x).symm⟩
  let inl' : Y ⟶ R_alg := (inl : Y →[L] P).codRestrict S hinl_mem
  let inr' : Z ⟶ R_alg := (inr : Z →[L] P).codRestrict S fun z ↦ ⟨z, rfl⟩
  have hinl'_ι : inl' ≫ ιR = inl := VarietyAlg.hom_ext fun _ ↦ rfl
  have hinr'_ι : inr' ≫ ιR = inr := VarietyAlg.hom_ext fun _ ↦ rfl
  have hsq : f ≫ inl' = g ≫ inr' := (cancel_mono ιR).mp <| by
    rw [Category.assoc, Category.assoc, hinl'_ι, hinr'_ι, Limits.pushout.condition]
  let sec : P ⟶ R_alg := Limits.pushout.desc inl' inr' hsq
  have hsec : sec ≫ ιR = 𝟙 P := Limits.pushout.hom_ext
    (by rw [Limits.pushout.inl_desc_assoc, hinl'_ι, Category.comp_id])
    (by rw [Limits.pushout.inr_desc_assoc, hinr'_ι, Category.comp_id])
  intro u
  have hu : ιR (sec u) = u := DFunLike.congr_fun hsec u
  obtain ⟨z, hz⟩ := (sec u).2
  exact ⟨z, hz.trans hu⟩

private lemma isPushout_amalgFreeProd_bool_of_factor {L : FirstOrder.Language.{u, 0}}
    [L.IsAlgebraic] {K : Set (Bundled.{max u w} L.Structure)} [IsVariety K]
    {B B' E X : VarietyAlg K} {π_B : B ⟶ B'} (hπ_surj : Function.Surjective π_B)
    (p : B ⟶ E) (g' : B' ⟶ X) :
    let p₁ := Limits.pushout.inl π_B p
    let π₁ := Limits.pushout.inr π_B p
    let m := boolSpanMor g' p₁
    IsPushout (π_B ≫ g') p
      (amalgCoproj m false : X ⟶ amalgFreeProd m)
      (π₁ ≫ (amalgCoproj m true : Limits.pushout π_B p ⟶ amalgFreeProd m)) := by
  intro p₁ π₁ m
  let inlM : X ⟶ amalgFreeProd m := amalgCoproj m false
  let inrM : Limits.pushout π_B p ⟶ amalgFreeProd m := amalgCoproj m true
  have hπ₁_surj : Function.Surjective π₁ := pushout_inr_surjective_of_inl_surjective hπ_surj p
  have hm : g' ≫ inlM = p₁ ≫ inrM :=
    (amalgCoproj_comp m false).trans (amalgCoproj_comp m true).symm
  have hw : (π_B ≫ g') ≫ inlM = p ≫ π₁ ≫ inrM := by
    rw [Category.assoc, hm, ← Category.assoc, Limits.pushout.condition, Category.assoc]
  let v₁ (s : PushoutCocone (π_B ≫ g') p) : Limits.pushout π_B p ⟶ s.pt :=
    Limits.pushout.desc (g' ≫ s.inl) s.inr (by rw [← Category.assoc, s.condition])
  let aMapS (s : PushoutCocone (π_B ≫ g') p) : ∀ b : Bool, boolSpanFam g' p₁ b ⟶ s.pt :=
    fun b ↦ match b with | false => s.inl | true => v₁ s
  have hcompS (s : PushoutCocone (π_B ≫ g') p) (b₁ b₂ : Bool) :
      m b₁ ≫ aMapS s b₁ = m b₂ ≫ aMapS s b₂ := by
    have hv₁ : p₁ ≫ v₁ s = g' ≫ s.inl := Limits.pushout.inl_desc _ _ _
    cases b₁ <;> cases b₂
    exacts [rfl, hv₁.symm, hv₁, rfl]
  refine { w := hw, isColimit' := ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ amalgDescNonempty m (aMapS s) (hcompS s))
    (fun s ↦ amalgCoproj_descNonempty m (aMapS s) (hcompS s) false)
    (fun s ↦ VarietyAlg.hom_ext fun x ↦
      (amalgDescNonempty_amalgCoproj m (aMapS s) (hcompS s) true (π₁ x)).trans
        (DFunLike.congr_fun (Limits.pushout.inr_desc (f := π_B) (g := p)
          (g' ≫ s.inl) s.inr _) x))
    (fun s w hw₁ hw₂ ↦ amalg_hom_ext_nonempty fun b ↦ by
      cases b
      · exact hw₁.trans (amalgCoproj_descNonempty m (aMapS s) (hcompS s) false).symm
      · refine (VarietyAlg.hom_ext fun y ↦ ?_).trans
          (amalgCoproj_descNonempty m (aMapS s) (hcompS s) true).symm
        obtain ⟨x, rfl⟩ := hπ₁_surj y
        have h1 : w (inrM (π₁ x)) = s.inr x := DFunLike.congr_fun hw₂ x
        have h2 : v₁ s (π₁ x) = s.inr x :=
          DFunLike.congr_fun (Limits.pushout.inr_desc (f := π_B) (g := p)
            (g' ≫ s.inl) s.inr _) x
        exact h1.trans h2.symm)⟩ }

private lemma amalgMap_amalgCoproj_apply {L : FirstOrder.Language.{u, 0}} [L.IsAlgebraic]
    {R : Set (L.Term ℕ × L.Term ℕ)} {I J : Type*} [Small.{max u w} I] [Small.{max u w} J]
    {B : VarietyAlg (trsVariety.{u, w} R)}
    {A : I → VarietyAlg (trsVariety.{u, w} R)} {A' : J → VarietyAlg (trsVariety.{u, w} R)}
    {m : ∀ i, B ⟶ A i} {m' : ∀ j, B ⟶ A' j}
    (ι : I → J) (e : ∀ i, A i ⟶ A' (ι i)) (hcomm : ∀ i, m i ≫ e i = m' (ι i))
    (i : I) (a : A i) :
    amalgMap ι e hcomm (amalgCoproj m i a) = amalgCoproj m' (ι i) (e i a) := by
  simpa using amalgMap_amalgTermEval ι e hcomm (.var (amalgIn m i a))

private lemma amalgCoproj_amalgMap {L : FirstOrder.Language.{u, 0}} [L.IsAlgebraic]
    {R : Set (L.Term ℕ × L.Term ℕ)} {I J : Type*} [Small.{max u w} I] [Small.{max u w} J]
    {B : VarietyAlg (trsVariety.{u, w} R)}
    {A : I → VarietyAlg (trsVariety.{u, w} R)} {A' : J → VarietyAlg (trsVariety.{u, w} R)}
    {m : ∀ i, B ⟶ A i} {m' : ∀ j, B ⟶ A' j}
    (ι : I → J) (e : ∀ i, A i ⟶ A' (ι i)) (hcomm : ∀ i, m i ≫ e i = m' (ι i)) (i : I) :
    amalgCoproj m i ≫ amalgMap ι e hcomm = e i ≫ amalgCoproj m' (ι i) :=
  VarietyAlg.hom_ext (amalgMap_amalgCoproj_apply ι e hcomm i)

private lemma isPushout_of_eq_top {C_cat : Type*} [Category* C_cat]
    {W X Y P : C_cat} {f f' : W ⟶ X} (hf : f = f') {g : W ⟶ Y}
    {inl : X ⟶ P} {inr : Y ⟶ P} (sq : IsPushout f g inl inr) :
    IsPushout f' g inl inr := by
  subst hf; exact sq

private inductive ThreeIdx : Type
  | z0 | z1 | z2
  deriving DecidableEq

private instance : Nonempty ThreeIdx := ⟨.z0⟩

private abbrev threeFam {L : FirstOrder.Language.{u, 0}} {K : Set (Bundled.{max u w} L.Structure)}
    (C E₁ : VarietyAlg K) : ThreeIdx → VarietyAlg K
  | .z0 => C
  | .z1 => E₁
  | .z2 => E₁

private abbrev threeMor {L : FirstOrder.Language.{u, 0}} {K : Set (Bundled.{max u w} L.Structure)}
    {B' C E₁ : VarietyAlg K} (j : B' ⟶ C) (p₁ : B' ⟶ E₁) :
    ∀ i : ThreeIdx, B' ⟶ threeFam C E₁ i
  | .z0 => j
  | .z1 => p₁
  | .z2 => p₁

private abbrev boolToThree01 : Bool → ThreeIdx
  | false => .z0
  | true => .z1

private abbrev boolToThree02 : Bool → ThreeIdx
  | false => .z0
  | true => .z2

private lemma boolToThree01_injective : Function.Injective boolToThree01 := by
  rintro (_ | _) (_ | _) h <;> cases h <;> rfl

private lemma boolToThree02_injective : Function.Injective boolToThree02 := by
  rintro (_ | _) (_ | _) h <;> cases h <;> rfl

private lemma varFinset_subst_eq_biUnion {L : FirstOrder.Language.{u, 0}} {α β : Type*}
    [DecidableEq α] [DecidableEq β] (t : L.Term α) (σ : α → L.Term β) :
    (t.subst σ).varFinset = t.varFinset.biUnion fun a ↦ (σ a).varFinset := by
  induction t with
  | var _ => simp [Term.subst, Term.varFinset]
  | func _ _ ih => simp only [Term.subst, Term.varFinset, ih, Finset.biUnion_biUnion]

private lemma eq_of_subst_eq_relabel {L : FirstOrder.Language.{u, 0}} {α β : Type*}
    [DecidableEq α] {t : L.Term α} {θ : α → L.Term β} {g : α → β}
    (h : t.subst θ = t.relabel g) :
    ∀ x ∈ t.varFinset, θ x = .var (g x) := by
  induction t with
  | var y =>
    intro x hx
    simp only [Term.varFinset, Finset.mem_singleton] at hx
    subst hx
    exact h
  | func _ ts ih =>
    simp only [Term.subst, Term.relabel, Term.func.injEq] at h
    have hts : (fun k ↦ (ts k).subst θ) = fun k ↦ (ts k).relabel g := eq_of_heq h.2.2
    intro x hx
    obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx
    exact ih k (congrFun hts k) x hxk

private lemma not_exists_const_of_mem_varFinset_isNormalForm {L : FirstOrder.Language.{u, 0}}
    {R : Set (L.Term ℕ × L.Term ℕ)} {I : Type*}
    {B' : VarietyAlg (trsVariety.{u, w} R)} {A : I → VarietyAlg (trsVariety.{u, w} R)}
    {m : ∀ i, B' ⟶ A i} [DecidableEq (AmalgUnion m)]
    (hν : Function.Injective (fun c₀ : L.Constants ↦ (c₀ : B')))
    {u : L.Term (AmalgUnion m)} (hu : Relation.IsNormalForm (AmalgStep R m) u)
    {x : AmalgUnion m} (hx : x ∈ u.varFinset) :
    ¬ ∃ c₀ : L.Constants, amalgInB m (c₀ : B') = x := by
  induction u with
  | var y =>
    simp only [Term.varFinset, Finset.mem_singleton] at hx
    subst hx
    rintro ⟨c₀, rfl⟩
    exact hu c₀.term (.constNorm hν c₀)
  | func f ts ih =>
    obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx
    exact ih k (fun s' hs' ↦ hu _ (.cong f ts k hs')) hxk

private lemma eq_atomOf_of_isNormalForm_of_varFinset_subset {L : FirstOrder.Language.{u, 0}}
    {R : Set (L.Term ℕ × L.Term ℕ)} {I : Type*}
    {B' : VarietyAlg (trsVariety.{u, w} R)} {A : I → VarietyAlg (trsVariety.{u, w} R)}
    {m : ∀ i, B' ⟶ A i} [DecidableEq (AmalgUnion m)]
    (hm : ∀ i, Function.Injective (m i))
    (hν : Function.Injective (fun c₀ : L.Constants ↦ (c₀ : B')))
    {u : L.Term (AmalgUnion m)} (hu : Relation.IsNormalForm (AmalgStep R m) u)
    (i : I) (hsub : ∀ x ∈ u.varFinset, x ∈ Set.range (amalgIn m i)) :
    ∃ a : A i, u = atomOf m i a := by
  induction u with
  | var x =>
    obtain ⟨a, ha⟩ := hsub x (by simp [Term.varFinset])
    have hnc := not_exists_const_of_mem_varFinset_isNormalForm hν hu (x := x)
      (by simp [Term.varFinset])
    refine ⟨a, ?_⟩
    rw [atomOf_of_not_exists_const m i a (ha ▸ hnc), ha]
  | @func n f ts ih =>
    have hch : ∀ k : Fin n, ∃ ak : A i, ts k = atomOf m i ak := fun k ↦
      ih k (fun s' hs' ↦ hu _ (.cong f ts k hs')) fun x hx ↦
        hsub x (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hx⟩)
    choose as has using hch
    by_cases hn : n = 0
    · subst hn
      refine ⟨((f : L.Constants) : A i), ?_⟩
      rw [atomOf_const hm hν i f]
      exact congrArg (Term.func f) (funext finZeroElim)
    · exfalso
      have hts : ts = fun k ↦ atomOf m i (as k) := funext has
      exact hu (atomOf m i (Structure.funMap f as))
        (hts ▸ AmalgStep.opEvalInj hν (Nat.pos_of_ne_zero hn) f i as)

private lemma exists_true_not_mem_range_of_two_le_termSize {L : FirstOrder.Language.{u, 0}}
    {R : Set (L.Term ℕ × L.Term ℕ)}
    {B' C E₁ : VarietyAlg (trsVariety.{u, w} R)} {j : B' ⟶ C} {p₁ : B' ⟶ E₁}
    [DecidableEq (AmalgUnion (boolSpanMor j p₁))]
    (hj : Function.Injective j) (hp₁ : Function.Injective p₁)
    (hν : Function.Injective (fun c₀ : L.Constants ↦ (c₀ : B')))
    {u : L.Term (AmalgUnion (boolSpanMor j p₁))}
    (hu : Relation.IsNormalForm (AmalgStep R (boolSpanMor j p₁)) u)
    (hsz : 2 ≤ termSize u) :
    ∃ y : E₁, y ∉ Set.range p₁ ∧ amalgIn (boolSpanMor j p₁) true y ∈ u.varFinset := by
  let m₁ := boolSpanMor j p₁
  have hm₁ : ∀ b, Function.Injective (m₁ b) := by rintro (_ | _); exacts [hj, hp₁]
  by_contra hno
  push Not at hno
  have hsub : ∀ x ∈ u.varFinset, x ∈ Set.range (amalgIn m₁ false) := fun x hx ↦ by
    refine Quot.inductionOn x (fun s hs ↦ ?_) hx
    rcases s with b | ⟨_ | _, a⟩
    · exact ⟨j b, amalgIn_m m₁ false b⟩
    · exact ⟨a, rfl⟩
    · by_cases hy : a ∈ Set.range p₁
      · obtain ⟨b, rfl⟩ := hy
        exact ⟨j b, (amalgIn_m m₁ false b).trans (amalgIn_m m₁ true b).symm⟩
      · exact False.elim (hno a hy hs)
  obtain ⟨a, rfl⟩ := eq_atomOf_of_isNormalForm_of_varFinset_subset hm₁ hν hu false hsub
  simp only [termSize_atomOf] at hsz
  omega

private noncomputable def amalgInl01 {L : FirstOrder.Language.{u, 0}} [L.IsAlgebraic]
    {R : Set (L.Term ℕ × L.Term ℕ)} {B' C E₁ : VarietyAlg (trsVariety.{u, w} R)}
    (j : B' ⟶ C) (p₁ : B' ⟶ E₁) :
    amalgFreeProd (boolSpanMor j p₁) ⟶ amalgFreeProd (threeMor j p₁) :=
  amalgMap (m := boolSpanMor j p₁) (m' := threeMor j p₁) boolToThree01
    (fun b ↦ match b with | false => 𝟙 C | true => 𝟙 E₁)
    (fun b ↦ by cases b <;> exact Category.comp_id _)

private noncomputable def amalgDelta02 {L : FirstOrder.Language.{u, 0}} [L.IsAlgebraic]
    {R : Set (L.Term ℕ × L.Term ℕ)} {B' C E₁ : VarietyAlg (trsVariety.{u, w} R)}
    (j : B' ⟶ C) (p₁ : B' ⟶ E₁) :
    amalgFreeProd (boolSpanMor j p₁) ⟶ amalgFreeProd (threeMor j p₁) :=
  amalgMap (m := boolSpanMor j p₁) (m' := threeMor j p₁) boolToThree02
    (fun b ↦ match b with | false => 𝟙 C | true => 𝟙 E₁)
    (fun b ↦ by cases b <;> exact Category.comp_id _)

private lemma coalgebra_fixed_of_mem_varFinset {L : FirstOrder.Language.{u, 0}} [L.IsAlgebraic]
    {R : Set (L.Term ℕ × L.Term ℕ)}
    (hconf : Relation.IsConfluent (TrsStep R (α := ℕ)))
    (hstar : SatisfiesCondStar R)
    (hdstar : SatisfiesCondDoubleStar (trsVariety.{u, w} R))
    (htstar : SatisfiesCondTripleStar R)
    {B' C E₁ : VarietyAlg (trsVariety.{u, w} R)}
    {j : B' ⟶ C} (hj : Function.Injective j)
    {p₁ : B' ⟶ E₁} (hp₁ : Function.Injective p₁)
    (hν : Function.Injective (fun c₀ : L.Constants ↦ (c₀ : B')))
    {hm₁ : ∀ b, Function.Injective (boolSpanMor j p₁ b)}
    [DecidableEq (AmalgUnion (boolSpanMor j p₁))]
    {a₁ : C ⟶ amalgFreeProd (boolSpanMor j p₁)} (ha₁ : Function.Injective a₁)
    {ε₁ : amalgFreeProd (boolSpanMor j p₁) ⟶ C}
    (hε_a₁ : a₁ ≫ ε₁ = 𝟙 C)
    (hε_base : amalgBase (boolSpanMor j p₁) ≫ ε₁ = j)
    {U_a : amalgFreeProd (boolSpanMor j p₁) ⟶ amalgFreeProd (threeMor j p₁)}
    (hUa_inl : (amalgCoproj (boolSpanMor j p₁) false : C ⟶ _) ≫ U_a = a₁ ≫ amalgInl01 j p₁)
    (hUa_inr : (amalgCoproj (boolSpanMor j p₁) true : E₁ ⟶ _) ≫ U_a =
      amalgCoproj (threeMor j p₁) .z2)
    (hcoassoc : ∀ c : C, U_a (a₁ c) = amalgDelta02 j p₁ (a₁ c))
    {c c' : C} (hc' : c' ∉ Set.range j)
    (hx : amalgIn (boolSpanMor j p₁) false c' ∈
      (amalgNormalForm hm₁ hconf hstar hdstar htstar (a₁ c)).varFinset) :
    a₁ c' = amalgCoproj (boolSpanMor j p₁) false c' := by
  let m₁ := boolSpanMor j p₁
  let m₃ := threeMor j p₁
  have hm₃ : ∀ i, Function.Injective (m₃ i) := by rintro (_ | _ | _); exacts [hj, hp₁, hp₁]
  let _ : DecidableEq (AmalgUnion m₃) := Classical.decEq _
  let eId01 : ∀ b : Bool, boolSpanFam j p₁ b ⟶ threeFam C E₁ (boolToThree01 b) :=
    fun b ↦ match b with | false => 𝟙 C | true => 𝟙 E₁
  have hc01 : ∀ b, m₁ b ≫ eId01 b = m₃ (boolToThree01 b) :=
    fun b ↦ by cases b <;> exact Category.comp_id _
  let eId02 : ∀ b : Bool, boolSpanFam j p₁ b ⟶ threeFam C E₁ (boolToThree02 b) :=
    fun b ↦ match b with | false => 𝟙 C | true => 𝟙 E₁
  have hc02 : ∀ b, m₁ b ≫ eId02 b = m₃ (boolToThree02 b) :=
    fun b ↦ by cases b <;> exact Category.comp_id _
  let g₀₁ : AmalgUnion m₁ → AmalgUnion m₃ := amalgUnionMap boolToThree01 eId01 hc01
  let g₀₂ : AmalgUnion m₁ → AmalgUnion m₃ := amalgUnionMap boolToThree02 eId02 hc02
  have hg₀₁_inj : Function.Injective g₀₁ :=
    amalgUnionMap_injective hm₃ boolToThree01_injective
      (fun b ↦ by cases b <;> exact Function.injective_id) hc01
  let nf₁ : amalgFreeProd m₁ → L.Term (AmalgUnion m₁) :=
    amalgNormalForm hm₁ hconf hstar hdstar htstar
  have hnf₁_nf : ∀ x : amalgFreeProd m₁, Relation.IsNormalForm (AmalgStep R m₁) (nf₁ x) :=
    fun x ↦ (amalgNormalForm_spec hm₁ hconf hstar hdstar htstar x).1
  have hnf₁_eval : ∀ x : amalgFreeProd m₁, amalgTermEval m₁ (nf₁ x) = x :=
    fun x ↦ (amalgNormalForm_spec hm₁ hconf hstar hdstar htstar x).2
  let θ : AmalgUnion m₁ → L.Term (AmalgUnion m₃) :=
    Quot.lift
      (fun s ↦ match s with
        | .inl b => .var (amalgInB m₃ b)
        | .inr ⟨false, c''⟩ =>
          @dite _ (∃ b : B', j b = c'') (Classical.propDecidable _)
            (fun h ↦ .var (amalgInB m₃ h.choose))
            (fun _ ↦ (nf₁ (a₁ c'')).relabel g₀₁)
        | .inr ⟨true, y⟩ => .var (amalgIn m₃ .z2 y))
      (fun _ _ ⟨i, b, hx₁, hy₁⟩ ↦ by
        subst hx₁ hy₁
        cases i
        · change Term.var (amalgInB m₃ b) =
            @dite _ (∃ b' : B', j b' = j b) (Classical.propDecidable _)
              (fun h ↦ .var (amalgInB m₃ h.choose))
              (fun _ ↦ (nf₁ (a₁ (j b))).relabel g₀₁)
          split_ifs with hex
          · exact congrArg (fun x ↦ Term.var (amalgInB m₃ x)) (hj hex.choose_spec.symm)
          · exact absurd ⟨b, rfl⟩ hex
        · exact (congrArg Term.var (amalgIn_m m₃ .z2 b)).symm)
  have hθ_true : ∀ y : E₁, θ (amalgIn m₁ true y) = .var (amalgIn m₃ .z2 y) := fun _ ↦ rfl
  have hθ_false : ∀ {c'' : C}, c'' ∉ Set.range j →
      θ (amalgIn m₁ false c'') = (nf₁ (a₁ c'')).relabel g₀₁ := fun {c''} hc'' ↦
    dite_eq_right_of_eq_false (eq_false hc'')
  have hclass_m₁ : ∀ q : AmalgUnion m₁,
      (∃ y : E₁, q = amalgIn m₁ true y) ∨
        ∃ c'' : C, c'' ∉ Set.range j ∧ q = amalgIn m₁ false c'' := fun q ↦
    Quot.inductionOn q fun s ↦ by
      rcases s with b | ⟨_ | _, a⟩
      · exact Or.inl ⟨p₁ b, (amalgIn_m m₁ true b).symm⟩
      · by_cases ha : a ∈ Set.range j
        · obtain ⟨b, rfl⟩ := ha
          exact Or.inl ⟨p₁ b, (amalgIn_m m₁ false b).trans (amalgIn_m m₁ true b).symm⟩
        · exact Or.inr ⟨a, ha, rfl⟩
      · exact Or.inl ⟨a, rfl⟩
  have hnf_σ : ∀ c'' : C,
      Relation.IsNormalForm (AmalgStep R m₃) ((nf₁ (a₁ c'')).relabel g₀₁) := fun c'' ↦
    isNormalForm_relabel_amalgUnionMap hm₃ boolToThree01_injective
      (fun b ↦ by cases b <;> exact Function.injective_id) hc01 hstar (hnf₁_nf (a₁ c''))
  have hne_const : ∀ {c'' : C}, c'' ∉ Set.range j → ∀ c₀ : L.Constants,
      (nf₁ (a₁ c'')).relabel g₀₁ ≠ c₀.term := fun {c''} hc'' c₀ h ↦ hc'' <| by
    have hc₀_rel : (c₀.term : L.Term (AmalgUnion m₃)) =
        (c₀.term : L.Term (AmalgUnion m₁)).relabel g₀₁ :=
      congrArg (Term.func c₀) (funext finZeroElim)
    have hnf_eq : nf₁ (a₁ c'') = c₀.term :=
      relabel_injective hg₀₁_inj (h.trans hc₀_rel)
    have hev : a₁ c'' = amalgBase m₁ (c₀ : B') := by
      rw [← hnf₁_eval (a₁ c''), hnf_eq, amalgTermEval_apply, Term.realize_constants]
      exact (HomClass.map_constants (amalgBase m₁) c₀).symm
    refine ⟨(c₀ : B'), ?_⟩
    have h1 := DFunLike.congr_fun hε_a₁ c''
    have h2 := DFunLike.congr_fun hε_base (c₀ : B')
    simp only [VarietyAlg.comp_apply, VarietyAlg.id_apply] at h1 h2
    rw [← h1, hev, h2]
  have hne_inB : ∀ {c'' : C}, c'' ∉ Set.range j → ∀ b : B',
      nf₁ (a₁ c'') ≠ .var (amalgInB m₁ b) := fun {c''} hc'' b h ↦ hc'' <| by
    have hev : a₁ c'' = amalgBase m₁ b := by
      rw [← hnf₁_eval (a₁ c''), h]
      rfl
    refine ⟨b, ?_⟩
    have h1 := DFunLike.congr_fun hε_a₁ c''
    have h2 := DFunLike.congr_fun hε_base b
    simp only [VarietyAlg.comp_apply, VarietyAlg.id_apply] at h1 h2
    rw [← h1, hev, h2]
  have hne_z2 : ∀ {c'' : C}, c'' ∉ Set.range j → ∀ y : E₁,
      (nf₁ (a₁ c'')).relabel g₀₁ ≠ .var (amalgIn m₃ .z2 y) := fun {c''} hc'' y h ↦ by
    cases hnf_u : nf₁ (a₁ c'') with
    | func _ _ => rw [hnf_u] at h; simp [Term.relabel] at h
    | var z =>
      rw [hnf_u] at h
      have hgz : g₀₁ z = amalgIn m₃ .z2 y := Term.var.inj h
      rcases hclass_m₁ z with ⟨y', rfl⟩ | ⟨c₁, hc₁, rfl⟩
      · change amalgIn m₃ .z1 y' = amalgIn m₃ .z2 y at hgz
        obtain ⟨b, hb, _⟩ := (amalgIn_eq_amalgIn_iff_of_ne hm₃ (by decide)).mp hgz
        have h1 : nf₁ (a₁ c'') = .var (amalgInB m₁ b) :=
          hnf_u.trans (congrArg Term.var ((congrArg (amalgIn m₁ true) hb.symm).trans
            (amalgIn_m m₁ true b)))
        exact hne_inB hc'' b h1
      · change amalgIn m₃ .z0 c₁ = amalgIn m₃ .z2 y at hgz
        obtain ⟨b, hb, _⟩ := (amalgIn_eq_amalgIn_iff_of_ne hm₃ (by decide)).mp hgz
        exact hc₁ ⟨b, hb⟩
  have hno_z2pure : ∀ (v : L.Term (AmalgUnion m₁)) {y : E₁}, y ∉ Set.range p₁ →
      amalgIn m₃ .z2 y ∉ (v.relabel g₀₁).varFinset := by
    have hmem_range : ∀ (v : L.Term (AmalgUnion m₁)) {w : AmalgUnion m₃},
        w ∈ (v.relabel g₀₁).varFinset → ∃ z, g₀₁ z = w := fun v ↦ by
      induction v with
      | var z =>
        intro w hw; simp only [Term.relabel, Term.varFinset, Finset.mem_singleton] at hw
        exact ⟨z, hw.symm⟩
      | func _ _ ih =>
        intro w hw; obtain ⟨k, _, hwk⟩ := Finset.mem_biUnion.mp hw; exact ih k hwk
    intro v y hy hmem
    obtain ⟨z, hgz⟩ := hmem_range v hmem
    rcases hclass_m₁ z with ⟨y', rfl⟩ | ⟨c₁, _, rfl⟩
    · change amalgIn m₃ .z1 y' = amalgIn m₃ .z2 y at hgz
      obtain ⟨b, _, hb₂⟩ := (amalgIn_eq_amalgIn_iff_of_ne hm₃ (by decide)).mp hgz
      exact hy ⟨b, hb₂⟩
    · change amalgIn m₃ .z0 c₁ = amalgIn m₃ .z2 y at hgz
      obtain ⟨b, _, hb₂⟩ := (amalgIn_eq_amalgIn_iff_of_ne hm₃ (by decide)).mp hgz
      exact hy ⟨b, hb₂⟩
  have hex_z2pure : ∀ {s : L.Term (AmalgUnion m₁)},
      Relation.IsNormalForm (AmalgStep R m₁) s → 2 ≤ termSize s →
      ∃ y : E₁, y ∉ Set.range p₁ ∧ amalgIn m₃ .z2 y ∈ (s.subst θ).varFinset :=
    fun {s} hs hsz ↦ by
      obtain ⟨y, hy, hmem⟩ := exists_true_not_mem_range_of_two_le_termSize hj hp₁ hν hs hsz
      refine ⟨y, hy, ?_⟩
      rw [varFinset_subst_eq_biUnion]
      exact Finset.mem_biUnion.mpr ⟨amalgIn m₁ true y, hmem, by simp [hθ_true, Term.varFinset]⟩
  have hfn_ne_sigma : ∀ {c'' : C}, c'' ∉ Set.range j →
      ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term (AmalgUnion m₁)),
      Relation.IsNormalForm (AmalgStep R m₁) (Term.func f ts) →
      (nf₁ (a₁ c'')).relabel g₀₁ ≠ (Term.func f ts).subst θ := fun {c''} hc'' {n} f ts hnf heq ↦ by
    by_cases hn : n = 0
    · subst hn
      have hc0 : (Term.func f ts).subst θ = Constants.term (α := AmalgUnion m₃) f :=
        congrArg (Term.func f) (funext finZeroElim)
      exact hne_const hc'' f (heq.trans hc0)
    · have hsz : 2 ≤ termSize (Term.func f ts) := by
        have h0 := le_trans (termSize_pos (ts ⟨0, Nat.pos_of_ne_zero hn⟩))
          (Finset.single_le_sum (f := fun k ↦ termSize (ts k)) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hn⟩))
        simp only [termSize_func]; omega
      obtain ⟨y, hy, hy_mem⟩ := hex_z2pure hnf hsz
      rw [← heq] at hy_mem
      exact hno_z2pure _ hy hy_mem
  have hθ_inj : Function.Injective θ := fun q₁ q₂ hq ↦ by
    rcases hclass_m₁ q₁ with ⟨y₁, rfl⟩ | ⟨c₁, hc₁, rfl⟩ <;>
      rcases hclass_m₁ q₂ with ⟨y₂, rfl⟩ | ⟨c₂, hc₂, rfl⟩
    · rw [hθ_true, hθ_true] at hq
      exact congrArg (amalgIn m₁ true) (amalgIn_injective hm₃ .z2 (Term.var.inj hq))
    · rw [hθ_true, hθ_false hc₂] at hq
      exact False.elim (hne_z2 hc₂ y₁ hq.symm)
    · rw [hθ_false hc₁, hθ_true] at hq
      exact False.elim (hne_z2 hc₁ y₂ hq)
    · rw [hθ_false hc₁, hθ_false hc₂] at hq
      have hnf_eq := relabel_injective hg₀₁_inj hq
      have ha_eq : a₁ c₁ = a₁ c₂ := by
        rw [← hnf₁_eval (a₁ c₁), ← hnf₁_eval (a₁ c₂), hnf_eq]
      exact congrArg (amalgIn m₁ false) (ha₁ ha_eq)
  have hsubst_inj : ∀ {s₁ s₂ : L.Term (AmalgUnion m₁)},
      Relation.IsNormalForm (AmalgStep R m₁) s₁ →
      Relation.IsNormalForm (AmalgStep R m₁) s₂ →
      s₁.subst θ = s₂.subst θ → s₁ = s₂ := by
    intro s₁; induction s₁ with
    | var x₁ =>
      intro s₂ hs₁ hs₂ heq
      cases s₂ with
      | var x₂ => exact congrArg Term.var (hθ_inj heq)
      | func f₂ ts₂ =>
        exfalso
        rcases hclass_m₁ x₁ with ⟨y₁, rfl⟩ | ⟨c₁, hc₁, rfl⟩
        · rw [Term.subst, hθ_true] at heq; simp [Term.subst] at heq
        · rw [Term.subst, hθ_false hc₁] at heq; exact hfn_ne_sigma hc₁ f₂ ts₂ hs₂ heq
    | func f₁ ts₁ ih =>
      intro s₂ hs₁ hs₂ heq
      cases s₂ with
      | var x₂ =>
        exfalso
        rcases hclass_m₁ x₂ with ⟨y₂, rfl⟩ | ⟨c₂, hc₂, rfl⟩
        · rw [Term.subst, hθ_true] at heq; simp [Term.subst] at heq
        · rw [Term.subst, hθ_false hc₂] at heq; exact hfn_ne_sigma hc₂ f₁ ts₁ hs₁ heq.symm
      | func f₂ ts₂ =>
        simp only [Term.subst, Term.func.injEq] at heq
        rcases heq with ⟨rfl, rfl, hts⟩
        have hts' : (fun k ↦ (ts₁ k).subst θ) = fun k ↦ (ts₂ k).subst θ := eq_of_heq hts
        exact congrArg (Term.func f₁) (funext fun k ↦ ih k
          (fun u hu ↦ hs₁ _ (.cong f₁ ts₁ k hu))
          (fun u hu ↦ hs₂ _ (.cong f₁ ts₂ k hu))
          (congrFun hts' k))
  have hmatch_trs : ∀ {ρ : ℕ → L.Term (AmalgUnion m₃)} (l' : L.Term ℕ)
      {s : L.Term (AmalgUnion m₁)},
      Relation.IsNormalForm (AmalgStep R m₁) s → s.subst θ = l'.subst ρ →
      (∃ l'' : L.Term ℕ, IsSubterm l'' l' ∧ (∀ z, l'' ≠ .var z) ∧
        (∀ c₀ : L.Constants, l'' ≠ c₀.term) ∧
        ∀ (y : E₁), y ∉ Set.range p₁ → amalgIn m₃ .z2 y ∉ (l''.subst ρ).varFinset) ∨
      ((∀ z ∈ l'.varFinset, ∃ tz : L.Term (AmalgUnion m₁),
          Relation.IsNormalForm (AmalgStep R m₁) tz ∧ tz.subst θ = ρ z) ∧
        ∀ ρ₀ : ℕ → L.Term (AmalgUnion m₁),
          (∀ z ∈ l'.varFinset,
            Relation.IsNormalForm (AmalgStep R m₁) (ρ₀ z) ∧ (ρ₀ z).subst θ = ρ z) →
          s = l'.subst ρ₀) := by
    intro ρ l'; induction l' with
    | var z =>
      intro s hs heq
      refine Or.inr ⟨fun z' hz' ↦ ?_, fun ρ₀ hρ₀ ↦ ?_⟩
      · simp only [Term.varFinset, Finset.mem_singleton] at hz'
        subst hz'; exact ⟨s, hs, heq⟩
      · have hz := hρ₀ z (by simp [Term.varFinset])
        exact hsubst_inj hs hz.1 (heq.trans hz.2.symm)
    | @func m_ar g ws ih =>
      intro s hs heq
      cases s with
      | var x =>
        rcases hclass_m₁ x with ⟨y, rfl⟩ | ⟨c₁, hc₁, rfl⟩
        · rw [Term.subst, hθ_true] at heq; simp [Term.subst] at heq
        · rw [Term.subst, hθ_false hc₁] at heq
          by_cases hm0 : m_ar = 0
          · subst hm0
            have hc0 : (Term.func g ws).subst ρ = Constants.term (α := AmalgUnion m₃) g :=
              congrArg (Term.func g) (funext finZeroElim)
            exact False.elim (hne_const hc₁ g (heq.trans hc0))
          · refine Or.inl ⟨.func g ws, IsSubterm.refl _, ?_, fun c₀ hc₀ ↦ ?_, fun y hy hmem ↦ ?_⟩
            · intro _ h; cases h
            · simp only [Constants.term, Term.func.injEq] at hc₀; exact hm0 hc₀.1
            · rw [← heq] at hmem; exact hno_z2pure _ hy hmem
      | @func n' f' ts' =>
        simp only [Term.subst, Term.func.injEq] at heq
        rcases heq with ⟨rfl, rfl, hts⟩
        have hts' : (fun k ↦ (ts' k).subst θ) = fun k ↦ (ws k).subst ρ := eq_of_heq hts
        by_cases hex_left : ∃ k : Fin n',
            ∃ l'' : L.Term ℕ, IsSubterm l'' (ws k) ∧ (∀ z, l'' ≠ .var z) ∧
              (∀ c₀ : L.Constants, l'' ≠ c₀.term) ∧
              ∀ (y : E₁), y ∉ Set.range p₁ → amalgIn m₃ .z2 y ∉ (l''.subst ρ).varFinset
        · obtain ⟨k, l'', hl'', hnv, hnc, hnoz⟩ := hex_left
          exact Or.inl ⟨l'', Or.inr ⟨k, hl''⟩, hnv, hnc, hnoz⟩
        · have hright : ∀ k : Fin n',
              (∀ z ∈ (ws k).varFinset, ∃ tz : L.Term (AmalgUnion m₁),
                Relation.IsNormalForm (AmalgStep R m₁) tz ∧ tz.subst θ = ρ z) ∧
              ∀ ρ₀ : ℕ → L.Term (AmalgUnion m₁),
                (∀ z ∈ (ws k).varFinset,
                  Relation.IsNormalForm (AmalgStep R m₁) (ρ₀ z) ∧ (ρ₀ z).subst θ = ρ z) →
                ts' k = (ws k).subst ρ₀ := fun k ↦
            (ih k (fun u hu ↦ hs _ (.cong f' ts' k hu)) (congrFun hts' k)).resolve_left
              fun hl ↦ hex_left ⟨k, hl⟩
          refine Or.inr ⟨fun z hz ↦ ?_, fun ρ₀ hρ₀ ↦ ?_⟩
          · obtain ⟨k, _, hzk⟩ := Finset.mem_biUnion.mp hz
            exact (hright k).1 z hzk
          · simp only [Term.subst]
            exact congrArg (Term.func f') (funext fun k ↦ (hright k).2 ρ₀ fun z hz ↦
              hρ₀ z (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hz⟩))
  have hsubst_nf : ∀ {u : L.Term (AmalgUnion m₁)},
      Relation.IsNormalForm (AmalgStep R m₁) u →
      Relation.IsNormalForm (AmalgStep R m₃) (u.subst θ) := by
    intro u; induction u with
    | var x =>
      intro hu
      have hnc := not_exists_const_of_mem_varFinset_isNormalForm hν hu (x := x)
        (by simp [Term.varFinset])
      rcases hclass_m₁ x with ⟨y, rfl⟩ | ⟨c₁, hc₁, rfl⟩
      · rw [Term.subst, hθ_true]
        have hnc₃ : ¬ ∃ c₀ : L.Constants, amalgInB m₃ (c₀ : B') = amalgIn m₃ .z2 y := by
          rintro ⟨c₀, hc₀⟩
          have hy : p₁ (c₀ : B') = y := (amalgIn_eq_amalgInB_iff hm₃).mp hc₀.symm
          exact hnc ⟨c₀, (amalgIn_m m₁ true (c₀ : B')).symm.trans (congrArg _ hy)⟩
        rw [← atomOf_of_not_exists_const m₃ .z2 y hnc₃]
        exact isNormalForm_atomOf hstar hm₃ hν .z2 y
      · rw [Term.subst, hθ_false hc₁]; exact hnf_σ c₁
    | @func n f ts ih =>
      intro hu v' hv'
      have hts_nf : ∀ k, Relation.IsNormalForm (AmalgStep R m₁) (ts k) :=
        fun k s' hs' ↦ hu _ (.cong f ts k hs')
      generalize heq : (Term.func f ts).subst θ = s₀ at hv'
      cases hv' with
      | constNorm _ _ => simp [Term.subst] at heq
      | opEvalNonInj hν' _ _ _ => exact hν' hν
      | @cong _ _ ts' k u' hck =>
        simp only [Term.subst, Term.func.injEq] at heq
        rcases heq with ⟨rfl, rfl, hts⟩
        have hts' : (fun j ↦ (ts j).subst θ) = ts' := eq_of_heq hts
        subst hts'; exact ih k (hts_nf k) u' hck
      | @opEvalInj _ _ hn _ idx a' =>
        simp only [Term.subst, Term.func.injEq] at heq
        rcases heq with ⟨rfl, rfl, hts⟩
        have hts' : (fun k ↦ (ts k).subst θ) = fun k ↦ atomOf m₃ idx (a' k) := eq_of_heq hts
        have hsz1 : ∀ k : Fin n, termSize (ts k) = 1 := fun k ↦ by
          have hle := termSize_le_termSize_subst θ (ts k)
          rw [congrFun hts' k, termSize_atomOf] at hle
          have hpos := termSize_pos (ts k); omega
        by_cases hidx : idx = .z2
        · subst hidx
          have htrue : ∀ k : Fin n, ∃ yk : E₁, ts k = atomOf m₁ true yk := fun k ↦ by
            refine eq_atomOf_of_isNormalForm_of_varFinset_subset hm₁ hν (hts_nf k) true
              fun q hq ↦ ?_
            cases htk : ts k with
            | @func m_ar g us =>
              have hszk := hsz1 k; rw [htk] at hszk hq
              by_cases hm0 : m_ar = 0
              · subst hm0; simp [Term.varFinset] at hq
              · exfalso
                have h0 := le_trans (termSize_pos (us ⟨0, Nat.pos_of_ne_zero hm0⟩))
                  (Finset.single_le_sum (f := fun j ↦ termSize (us j)) (fun _ _ ↦ Nat.zero_le _)
                    (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hm0⟩))
                simp only [termSize_func] at hszk; omega
            | var q₀ =>
              rw [htk] at hq; simp only [Term.varFinset, Finset.mem_singleton] at hq; subst hq
              rcases hclass_m₁ q with ⟨y, rfl⟩ | ⟨c₁, hc₁, rfl⟩
              · exact ⟨y, rfl⟩
              · exfalso
                have hk := congrFun hts' k
                rw [htk, Term.subst, hθ_false hc₁] at hk
                by_cases hc₀ : ∃ c₀ : L.Constants, amalgInB m₃ (c₀ : B') = amalgIn m₃ .z2 (a' k)
                · obtain ⟨c₀, hc₀_eq⟩ := hc₀
                  rw [atomOf_def, ← hc₀_eq, normVar_amalgInB_const hm₃ hν] at hk
                  exact hne_const hc₁ c₀ hk
                · rw [atomOf_of_not_exists_const m₃ .z2 (a' k) hc₀] at hk
                  exact hne_z2 hc₁ (a' k) hk
          choose ys hys using htrue
          have hts_eq : ts = fun k ↦ atomOf m₁ true (ys k) := funext hys
          exact hu (atomOf m₁ true (Structure.funMap f ys))
            (hts_eq ▸ AmalgStep.opEvalInj (R := R) (m := m₁) hν hn f true ys)
        · have hne_z2_idx : ThreeIdx.z2 ≠ idx := Ne.symm hidx
          have hfalse : ∀ k : Fin n, ∃ ck : C, ts k = atomOf m₁ false ck := fun k ↦ by
            refine eq_atomOf_of_isNormalForm_of_varFinset_subset hm₁ hν (hts_nf k) false
              fun q hq ↦ ?_
            rcases hclass_m₁ q with ⟨y, rfl⟩ | ⟨c₁, _, rfl⟩
            · by_cases hy : y ∈ Set.range p₁
              · obtain ⟨b, rfl⟩ := hy
                exact ⟨j b, (amalgIn_m m₁ false b).trans (amalgIn_m m₁ true b).symm⟩
              · exfalso
                cases htk : ts k with
                | @func m_ar g us =>
                  have hszk := hsz1 k; rw [htk] at hszk hq
                  by_cases hm0 : m_ar = 0
                  · subst hm0; simp [Term.varFinset] at hq
                  · have h0 := le_trans (termSize_pos (us ⟨0, Nat.pos_of_ne_zero hm0⟩))
                      (Finset.single_le_sum (f := fun j ↦ termSize (us j))
                        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hm0⟩))
                    simp only [termSize_func] at hszk; omega
                | var q₀ =>
                  rw [htk] at hq; simp only [Term.varFinset, Finset.mem_singleton] at hq
                  have hk := congrFun hts' k
                  rw [htk, ← hq, Term.subst, hθ_true] at hk
                  by_cases hc₀ : ∃ c₀ : L.Constants, amalgInB m₃ (c₀ : B') = amalgIn m₃ idx (a' k)
                  · obtain ⟨c₀, hc₀_eq⟩ := hc₀
                    rw [atomOf_def, ← hc₀_eq, normVar_amalgInB_const hm₃ hν] at hk
                    simp [Constants.term] at hk
                  · rw [atomOf_of_not_exists_const m₃ idx (a' k) hc₀] at hk
                    obtain ⟨b, hb₁, _⟩ :=
                      (amalgIn_eq_amalgIn_iff_of_ne hm₃ hne_z2_idx).mp (Term.var.inj hk)
                    exact hy ⟨b, hb₁⟩
            · exact ⟨c₁, rfl⟩
          choose cs hcs using hfalse
          have hts_eq : ts = fun k ↦ atomOf m₁ false (cs k) := funext hcs
          exact hu (atomOf m₁ false (Structure.funMap f cs))
            (hts_eq ▸ AmalgStep.opEvalInj (R := R) (m := m₁) hν hn f false cs)
      | @trsRoot l r hlr ρ =>
        have hn : n ≠ 0 := by
          rintro rfl
          have hc0 : (Term.func f ts).subst θ = Constants.term (α := AmalgUnion m₃) f :=
            congrArg (Term.func f) (funext finZeroElim)
          have hsz1 : termSize (l.subst ρ) = 1 := by rw [← heq, hc0, termSize_constants]
          have hsz2 := (two_le_termSize_lhs_of_satisfiesCondStar hstar hlr).trans
            (termSize_le_termSize_subst ρ l)
          omega
        have hsz_u : 2 ≤ termSize (.func f ts) := by
          have h0 := le_trans (termSize_pos (ts ⟨0, Nat.pos_of_ne_zero hn⟩))
            (Finset.single_le_sum (f := fun k ↦ termSize (ts k)) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hn⟩))
          simp only [termSize_func]; omega
        rcases hmatch_trs l hu heq with ⟨l'', hl'', hnv, hnc, hnoz⟩ | ⟨hex_tz, heq_fn⟩
        · have hvf : l''.varFinset = l.varFinset := htstar (l, r) hlr l'' hl'' hnv hnc
          obtain ⟨y, hy, hy_mem⟩ := hex_z2pure hu hsz_u
          rw [heq, varFinset_subst_eq_biUnion, ← hvf, ← varFinset_subst_eq_biUnion] at hy_mem
          exact hnoz y hy hy_mem
        · let ρ₀ : ℕ → L.Term (AmalgUnion m₁) := fun z ↦
            @dite _ (z ∈ l.varFinset) (Classical.propDecidable _)
              (fun hz ↦ (hex_tz z hz).choose) (fun _ ↦ .func f ts)
          have hρ₀ : ∀ z ∈ l.varFinset,
              Relation.IsNormalForm (AmalgStep R m₁) (ρ₀ z) ∧ (ρ₀ z).subst θ = ρ z :=
            fun z hz ↦ by
              dsimp only [ρ₀]; rw [dite_eq_left_of_eq_true (eq_true hz)]
              exact (hex_tz z hz).choose_spec
          have hu_eq : Term.func f ts = l.subst ρ₀ := heq_fn ρ₀ hρ₀
          exact hu (r.subst ρ₀) (hu_eq ▸ AmalgStep.trsRoot hlr ρ₀)
  have hθ_eval : ∀ s : L.Term (AmalgUnion m₁),
      amalgTermEval m₃ (s.subst θ) = U_a (amalgTermEval m₁ s) := by
    intro s; induction s with
    | var q =>
      rcases hclass_m₁ q with ⟨y, rfl⟩ | ⟨a, ha, rfl⟩
      · change amalgCoproj m₃ .z2 y = U_a (amalgCoproj m₁ true y)
        exact (DFunLike.congr_fun hUa_inr y).symm
      · change amalgTermEval m₃ (θ (amalgIn m₁ false a)) = U_a (amalgCoproj m₁ false a)
        rw [hθ_false ha, ← amalgMap_amalgTermEval, hnf₁_eval (a₁ a)]
        exact (DFunLike.congr_fun hUa_inl a).symm
    | func fn ts ih =>
      simp only [Term.subst, amalgTermEval_apply, Term.realize_func]
      rw [HomClass.map_fun U_a]
      exact congrArg (Structure.funMap fn) (funext ih)
  let τ : L.Term (AmalgUnion m₁) := nf₁ (a₁ c)
  have hτ_nf : Relation.IsNormalForm (AmalgStep R m₁) τ := hnf₁_nf (a₁ c)
  have hτ_eval : amalgTermEval m₁ τ = a₁ c := hnf₁_eval (a₁ c)
  have hnf_lhs : Relation.IsNormalForm (AmalgStep R m₃) (τ.subst θ) := hsubst_nf hτ_nf
  have hev_lhs : amalgTermEval m₃ (τ.subst θ) =
      amalgMap boolToThree02 eId02 hc02 (a₁ c) := by
    rw [hθ_eval, hτ_eval, hcoassoc]; rfl
  have hnf_rhs : Relation.IsNormalForm (AmalgStep R m₃) (τ.relabel g₀₂) :=
    isNormalForm_relabel_amalgUnionMap hm₃ boolToThree02_injective
      (fun b ↦ by cases b <;> exact Function.injective_id) hc02 hstar hτ_nf
  have hev_rhs : amalgTermEval m₃ (τ.relabel g₀₂) =
      amalgMap boolToThree02 eId02 hc02 (a₁ c) := by
    rw [← amalgMap_amalgTermEval, hτ_eval]
  have hτ_eq : τ.subst θ = τ.relabel g₀₂ :=
    (existsUnique_amalgNormalForm hm₃ hconf hstar hdstar htstar _).unique
      ⟨hnf_lhs, hev_lhs⟩ ⟨hnf_rhs, hev_rhs⟩
  have hx_eq : θ (amalgIn m₁ false c') = .var (g₀₂ (amalgIn m₁ false c')) :=
    eq_of_subst_eq_relabel hτ_eq _ hx
  rw [hθ_false hc'] at hx_eq
  have hrel_eq : (nf₁ (a₁ c')).relabel g₀₁ =
      (Term.var (amalgIn m₁ false c')).relabel g₀₁ := hx_eq
  have hnf_c' : nf₁ (a₁ c') = .var (amalgIn m₁ false c') := relabel_injective hg₀₁_inj hrel_eq
  exact (hnf₁_eval (a₁ c')).symm.trans (congrArg (amalgTermEval m₁) hnf_c')

private lemma equalizer_under_injective_and_range {L : FirstOrder.Language.{u, 0}} [L.IsAlgebraic]
    {K : Set (Bundled.{max u w} L.Structure)} [IsVariety K]
    {B : VarietyAlg K} {U V : Under B} (f₁ f₂ : U ⟶ V) :
    Function.Injective (equalizer.ι f₁ f₂).right ∧
      ∀ c : U.right, c ∈ Set.range (equalizer.ι f₁ f₂).right ↔ f₁.right c = f₂.right c := by
  let S : L.Substructure U.right := eqSubstructure f₁.right f₂.right
  let X₀ : VarietyAlg K := VarietyAlg.of S (mem_of_embedding S.subtype)
  let ι₀ : X₀ ⟶ U.right := S.subtype.toHom
  have hB : U.hom ≫ f₁.right = U.hom ≫ f₂.right := (Under.w f₁).trans (Under.w f₂).symm
  let g₀ : B ⟶ X₀ := (U.hom : B →[L] U.right).codRestrict S fun b ↦ DFunLike.congr_fun hB b
  let fork₀ : Fork f₁ f₂ := Fork.ofι (Under.homMk ι₀ (VarietyAlg.hom_ext fun _ ↦ rfl) :
      Under.mk g₀ ⟶ U) (Under.UnderMorphism.ext (VarietyAlg.hom_ext fun x ↦ x.2))
  have isLim₀ : IsLimit fork₀ := Fork.IsLimit.mk fork₀
    (fun s ↦ Under.homMk
      ((s.ι.right : s.pt.right →[L] U.right).codRestrict S
        fun z ↦ DFunLike.congr_fun (congrArg CommaMorphism.right s.condition) z)
      (VarietyAlg.hom_ext fun b ↦ Subtype.ext (DFunLike.congr_fun (Under.w s.ι) b)))
    (fun _ ↦ Under.UnderMorphism.ext (VarietyAlg.hom_ext fun _ ↦ rfl))
    (fun _ _ hm ↦ Under.UnderMorphism.ext (VarietyAlg.hom_ext fun z ↦
      Subtype.ext (DFunLike.congr_fun (congrArg CommaMorphism.right hm) z)))
  let iX : (equalizer f₁ f₂).right ≅ X₀ :=
    (Under.forget B).mapIso (IsLimit.conePointUniqueUpToIso (limit.isLimit (parallelPair f₁ f₂))
      isLim₀)
  have hiX : iX.hom ≫ ι₀ = (equalizer.ι f₁ f₂).right :=
    congrArg CommaMorphism.right
      (IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit (parallelPair f₁ f₂)) isLim₀
        WalkingParallelPair.zero)
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun c ↦ ⟨fun ⟨x, hx⟩ ↦ ?_, fun hc ↦ ?_⟩⟩
  · rw [← hiX] at hx
    have hsub : iX.hom x₁ = iX.hom x₂ := Subtype.ext hx
    have h1 := DFunLike.congr_fun iX.hom_inv_id x₁
    have h2 := DFunLike.congr_fun iX.hom_inv_id x₂
    simp only [VarietyAlg.comp_apply, VarietyAlg.id_apply] at h1 h2
    rw [← h1, ← h2, hsub]
  · subst hx
    exact DFunLike.congr_fun (congrArg CommaMorphism.right (equalizer.condition f₁ f₂)) x
  · refine ⟨iX.inv ⟨c, hc⟩, ?_⟩
    rw [← hiX, VarietyAlg.comp_apply]
    have hinv : iX.hom (iX.inv ⟨c, hc⟩) = ⟨c, hc⟩ := DFunLike.congr_fun iX.inv_hom_id ⟨c, hc⟩
    rw [hinv]; rfl

/-- **Samsonadze–Zangurashvili Effective Codescent Criterion**: in a variety `trsVariety R` over an
algebraic language `L` represented by a confluent term rewriting system `(L, R)` satisfying `(*)`,
`(**)`, and `(***)`, every codescent morphism `p : B ⟶ E` in `VarietyAlg (trsVariety R)` is an
effective codescent morphism. -/
theorem isEffectiveCodescentMorphism_of_isCodescentMorphism_trsVariety
    {L : FirstOrder.Language.{u, 0}} [L.IsAlgebraic] {R : Set (L.Term ℕ × L.Term ℕ)}
    (hconf : Relation.IsConfluent (TrsStep R (α := ℕ)))
    (hstar : SatisfiesCondStar R)
    (hdstar : SatisfiesCondDoubleStar (trsVariety.{u, w} R))
    (htstar : SatisfiesCondTripleStar R)
    {B E : VarietyAlg (trsVariety.{u, w} R)} {p : B ⟶ E}
    (hp : IsCodescentMorphism p) :
    IsEffectiveCodescentMorphism p := by
  classical
  let K := trsVariety.{u, w} R
  refine isEffectiveCodescentMorphism_of_isCodescentMorphism_of_counit_isIso hp fun A ↦ ?_
  let T := (Under.mapPushoutAdj p).toComonad
  let C : VarietyAlg K := A.A.right
  let ψ : E ⟶ C := A.A.hom
  let a : C ⟶ (T.obj A.A).right := A.a.right
  let f₁ := (Under.map p).map A.a
  let f₂ := (Under.mapPushoutAdj p).unit.app ((Under.map p).obj A.A)
  let uA : C ⟶ (T.obj A.A).right := f₂.right
  let hA_hom : E ⟶ (T.obj A.A).right := (T.obj A.A).hom
  let eqObj : Under B := equalizer f₁ f₂
  let ι_eq : eqObj ⟶ (Under.map p).obj A.A := equalizer.ι f₁ f₂
  let X : VarietyAlg K := eqObj.right
  let g : B ⟶ X := eqObj.hom
  let ιX : X ⟶ C := ι_eq.right
  let P_push : VarietyAlg K := Limits.pushout g p
  let cmp : P_push ⟶ C := Limits.pushout.desc ιX ψ (Under.w ι_eq)
  change IsIso cmp; rw [isIso_iff_bijective]
  obtain ⟨hιX, hrange_ιX⟩ := equalizer_under_injective_and_range f₁ f₂
  let θB : L.Congruence B := Congruence.ker ((p ≫ ψ : B ⟶ C) : B →[L] C)
  let B' : VarietyAlg K := quotientAlg θB
  let π_B : B ⟶ B' := quotientAlgHom θB
  have hπ_surj : Function.Surjective π_B := θB.quotMk_surjective
  let j : B' ⟶ C := Congruence.kerLift ((p ≫ ψ : B ⟶ C) : B →[L] C)
  have hj : Function.Injective j := Congruence.kerLift_injective ((p ≫ ψ : B ⟶ C) : B →[L] C)
  have hπj : π_B ≫ j = p ≫ ψ := VarietyAlg.hom_ext fun _ ↦ rfl
  have hg_ker : θB ≤ Congruence.ker (g : B →[L] X) := fun b₁ b₂ hb ↦ hιX <| by
    have hw : g ≫ ιX = p ≫ ψ := Under.w ι_eq
    exact (DFunLike.congr_fun hw b₁).trans (hb.trans (DFunLike.congr_fun hw b₂).symm)
  let g' : B' ⟶ X := θB.lift g hg_ker
  have hπg' : π_B ≫ g' = g := θB.lift_comp_quotMk g hg_ker
  have hg'ιX : g' ≫ ιX = j := VarietyAlg.hom_ext fun b' ↦ by
    obtain ⟨b, rfl⟩ := hπ_surj b'
    change (π_B ≫ g' ≫ ιX) b = (π_B ≫ j) b
    rw [← Category.assoc, hπg', hπj]; exact DFunLike.congr_fun (Under.w ι_eq) b
  by_cases hν : Function.Injective (fun c₀ : L.Constants ↦ (c₀ : B'))
  · let E₁ : VarietyAlg K := Limits.pushout π_B p
    let p₁ : B' ⟶ E₁ := Limits.pushout.inl π_B p
    let π₁ : E ⟶ E₁ := Limits.pushout.inr π_B p
    have hπ₁_surj : Function.Surjective π₁ := pushout_inr_surjective_of_inl_surjective hπ_surj p
    have hp₁ : Function.Injective p₁ := (mono_iff_injective p₁).mp
      ((isCodescentMorphism_iff_isCouniversalRegularMono p).mp hp π_B).regularMono.some.mono
    let ψ₁ : E₁ ⟶ C := Limits.pushout.desc j ψ hπj
    have hp₁ψ₁ : p₁ ≫ ψ₁ = j := Limits.pushout.inl_desc j ψ hπj
    have hπ₁ψ₁ : π₁ ≫ ψ₁ = ψ := Limits.pushout.inr_desc j ψ hπj
    let m₁ := boolSpanMor j p₁
    have hm₁ : ∀ b, Function.Injective (m₁ b) := by rintro (_ | _); exacts [hj, hp₁]
    let copF : C ⟶ amalgFreeProd m₁ := amalgCoproj m₁ false
    let copT : E₁ ⟶ amalgFreeProd m₁ := amalgCoproj m₁ true
    let sq_TA : IsPushout (p ≫ ψ) p uA hA_hom :=
      isPushout_underMapPushoutAdj_unit p ((Under.map p).obj A.A)
    let e₁ : (T.obj A.A).right ≅ amalgFreeProd m₁ := isoOfIsPushout sq_TA
      (isPushout_of_eq_top hπj (isPushout_amalgFreeProd_bool_of_factor hπ_surj p j))
    have huA_e₁ : uA ≫ e₁.hom = copF := sq_TA.inl_desc _ _ _
    have hhA_e₁ : hA_hom ≫ e₁.hom = π₁ ≫ copT := sq_TA.inr_desc _ _ _
    let a₁ : C ⟶ amalgFreeProd m₁ := a ≫ e₁.hom
    let εMap : ∀ b : Bool, boolSpanFam j p₁ b ⟶ C :=
      fun b ↦ match b with | false => 𝟙 C | true => ψ₁
    have hε_cond : ∀ b₁ b₂ : Bool, m₁ b₁ ≫ εMap b₁ = m₁ b₂ ≫ εMap b₂ := by
      rintro (_ | _) (_ | _)
      exacts [rfl, (Category.comp_id j).trans hp₁ψ₁.symm,
        hp₁ψ₁.trans (Category.comp_id j).symm, rfl]
    let ε₁ : amalgFreeProd m₁ ⟶ C := amalgDescNonempty m₁ εMap hε_cond
    have hε_inl : copF ≫ ε₁ = 𝟙 C := amalgCoproj_descNonempty m₁ εMap hε_cond false
    have hε_inr : copT ≫ ε₁ = ψ₁ := amalgCoproj_descNonempty m₁ εMap hε_cond true
    have hε_base : amalgBase m₁ ≫ ε₁ = j := by
      rw [← amalgCoproj_comp m₁ false]; change (j ≫ copF) ≫ ε₁ = j
      rw [Category.assoc, hε_inl, Category.comp_id]
    have he₁_ε₁ : e₁.hom ≫ ε₁ = (T.ε.app A.A).right :=
      sq_TA.hom_ext
        (calc uA ≫ e₁.hom ≫ ε₁
          _ = (uA ≫ e₁.hom) ≫ ε₁ := (Category.assoc _ _ _).symm
          _ = 𝟙 C := by rw [huA_e₁, hε_inl]
          _ = uA ≫ (T.ε.app A.A).right := (congrArg CommaMorphism.right
              ((Under.mapPushoutAdj p).right_triangle_components A.A)).symm)
        (calc hA_hom ≫ e₁.hom ≫ ε₁
          _ = (hA_hom ≫ e₁.hom) ≫ ε₁ := (Category.assoc _ _ _).symm
          _ = π₁ ≫ copT ≫ ε₁ := by rw [hhA_e₁, Category.assoc]
          _ = ψ := by rw [hε_inr, hπ₁ψ₁]
          _ = hA_hom ≫ (T.ε.app A.A).right := (Under.w (T.ε.app A.A)).symm)
    have hε_a₁ : a₁ ≫ ε₁ = 𝟙 C := by
      change a ≫ e₁.hom ≫ ε₁ = 𝟙 C; rw [he₁_ε₁]; exact congrArg CommaMorphism.right A.counit
    have ha₁ : Function.Injective a₁ := fun c₁ c₂ hc ↦ by
      have h1 := DFunLike.congr_fun hε_a₁ c₁
      have h2 := DFunLike.congr_fun hε_a₁ c₂
      simp only [VarietyAlg.comp_apply, VarietyAlg.id_apply] at h1 h2
      rw [← h1, ← h2, hc]
    let m₃ := threeMor j p₁
    let u₂ : (T.obj A.A).right ⟶ (T.obj (T.obj A.A)).right :=
      ((Under.mapPushoutAdj p).unit.app ((Under.map p).obj (T.obj A.A))).right
    let h₂ : E ⟶ (T.obj (T.obj A.A)).right := (T.obj (T.obj A.A)).hom
    let sq_T2A : IsPushout (p ≫ hA_hom) p u₂ h₂ :=
      isPushout_underMapPushoutAdj_unit p ((Under.map p).obj (T.obj A.A))
    have hinl01_false : copF ≫ amalgInl01 j p₁ = amalgCoproj m₃ .z0 :=
      (amalgCoproj_amalgMap (m := m₁) (m' := m₃) boolToThree01 _ _ false).trans (Category.id_comp _)
    have hinl01_true : copT ≫ amalgInl01 j p₁ = amalgCoproj m₃ .z1 :=
      (amalgCoproj_amalgMap (m := m₁) (m' := m₃) boolToThree01 _ _ true).trans (Category.id_comp _)
    have hdelta02_false : copF ≫ amalgDelta02 j p₁ = amalgCoproj m₃ .z0 :=
      (amalgCoproj_amalgMap (m := m₁) (m' := m₃) boolToThree02 _ _ false).trans (Category.id_comp _)
    have hdelta02_true : copT ≫ amalgDelta02 j p₁ = amalgCoproj m₃ .z2 :=
      (amalgCoproj_amalgMap (m := m₁) (m' := m₃) boolToThree02 _ _ true).trans (Category.id_comp _)
    have hsq_φ₃ : (p ≫ hA_hom) ≫ (e₁.hom ≫ amalgInl01 j p₁) =
        p ≫ (π₁ ≫ amalgCoproj m₃ .z2) := by
      calc (p ≫ hA_hom) ≫ (e₁.hom ≫ amalgInl01 j p₁)
        _ = p ≫ (hA_hom ≫ e₁.hom) ≫ amalgInl01 j p₁ := by simp only [Category.assoc]
        _ = (p ≫ π₁) ≫ copT ≫ amalgInl01 j p₁ := by rw [hhA_e₁]; simp only [Category.assoc]
        _ = (π_B ≫ p₁) ≫ amalgCoproj m₃ .z1 := by
            rw [hinl01_true, Limits.pushout.condition (f := π_B) (g := p)]
        _ = π_B ≫ (m₃ .z1 ≫ amalgCoproj m₃ .z1) := Category.assoc _ _ _
        _ = π_B ≫ (m₃ .z2 ≫ amalgCoproj m₃ .z2) := by
            rw [amalgCoproj_comp m₃ .z1, amalgCoproj_comp m₃ .z2]
        _ = (π_B ≫ p₁) ≫ amalgCoproj m₃ .z2 := (Category.assoc _ _ _).symm
        _ = p ≫ (π₁ ≫ amalgCoproj m₃ .z2) := by
            rw [Limits.pushout.condition (f := π_B) (g := p), Category.assoc]
    let φ₃ : (T.obj (T.obj A.A)).right ⟶ amalgFreeProd m₃ :=
      sq_T2A.desc (e₁.hom ≫ amalgInl01 j p₁) (π₁ ≫ amalgCoproj m₃ .z2) hsq_φ₃
    have hu₂_φ₃ : u₂ ≫ φ₃ = e₁.hom ≫ amalgInl01 j p₁ := sq_T2A.inl_desc _ _ _
    have hh₂_φ₃ : h₂ ≫ φ₃ = π₁ ≫ amalgCoproj m₃ .z2 := sq_T2A.inr_desc _ _ _
    have hδ_φ₃ : (T.δ.app A.A).right ≫ φ₃ = e₁.hom ≫ amalgDelta02 j p₁ :=
      sq_TA.hom_ext
        (by
          have hnat : uA ≫ u₂ = uA ≫ (T.δ.app A.A).right :=
            congrArg CommaMorphism.right ((Under.mapPushoutAdj p).unit.naturality f₂)
          calc uA ≫ (T.δ.app A.A).right ≫ φ₃
            _ = (uA ≫ (T.δ.app A.A).right) ≫ φ₃ := (Category.assoc _ _ _).symm
            _ = uA ≫ (u₂ ≫ φ₃) := by rw [← hnat, Category.assoc]
            _ = (uA ≫ e₁.hom) ≫ amalgInl01 j p₁ := by rw [hu₂_φ₃, Category.assoc]
            _ = amalgCoproj m₃ .z0 := by rw [huA_e₁, hinl01_false]
            _ = (uA ≫ e₁.hom) ≫ amalgDelta02 j p₁ := by rw [huA_e₁, hdelta02_false]
            _ = uA ≫ e₁.hom ≫ amalgDelta02 j p₁ := Category.assoc _ _ _)
        (by
          have hw : hA_hom ≫ (T.δ.app A.A).right = h₂ := Under.w (T.δ.app A.A)
          calc hA_hom ≫ (T.δ.app A.A).right ≫ φ₃
            _ = (hA_hom ≫ (T.δ.app A.A).right) ≫ φ₃ := (Category.assoc _ _ _).symm
            _ = π₁ ≫ amalgCoproj m₃ .z2 := by rw [hw, hh₂_φ₃]
            _ = π₁ ≫ (copT ≫ amalgDelta02 j p₁) := by rw [hdelta02_true]
            _ = (hA_hom ≫ e₁.hom) ≫ amalgDelta02 j p₁ := by rw [hhA_e₁, Category.assoc]
            _ = hA_hom ≫ e₁.hom ≫ amalgDelta02 j p₁ := Category.assoc _ _ _)
    let U_a : amalgFreeProd m₁ ⟶ amalgFreeProd m₃ := e₁.inv ≫ (T.map A.a).right ≫ φ₃
    have hUa_inl : copF ≫ U_a = a₁ ≫ amalgInl01 j p₁ := by
      have hnat : a ≫ u₂ = uA ≫ (T.map A.a).right :=
        congrArg CommaMorphism.right ((Under.mapPushoutAdj p).unit.naturality f₁)
      have hcop_inv : copF ≫ e₁.inv = uA := by
        rw [← huA_e₁, Category.assoc, e₁.hom_inv_id, Category.comp_id]
      calc copF ≫ U_a
        _ = (copF ≫ e₁.inv) ≫ (T.map A.a).right ≫ φ₃ := (Category.assoc _ _ _).symm
        _ = (uA ≫ (T.map A.a).right) ≫ φ₃ := by rw [hcop_inv, Category.assoc]
        _ = a ≫ (u₂ ≫ φ₃) := by rw [← hnat, Category.assoc]
        _ = a₁ ≫ amalgInl01 j p₁ := by rw [hu₂_φ₃]; exact (Category.assoc _ _ _).symm
    have hUa_inr : copT ≫ U_a = amalgCoproj m₃ .z2 := by
      have hw : hA_hom ≫ (T.map A.a).right = h₂ := Under.w (T.map A.a)
      have hπ_inv : (π₁ ≫ copT) ≫ e₁.inv = hA_hom := by
        rw [← hhA_e₁, Category.assoc, e₁.hom_inv_id, Category.comp_id]
      have hcomp_π₁ : π₁ ≫ (copT ≫ U_a) = π₁ ≫ amalgCoproj m₃ .z2 := by
        calc π₁ ≫ (copT ≫ U_a)
          _ = ((π₁ ≫ copT) ≫ e₁.inv) ≫ (T.map A.a).right ≫ φ₃ := by
              dsimp only [U_a]; simp only [Category.assoc]
          _ = (hA_hom ≫ (T.map A.a).right) ≫ φ₃ := by rw [hπ_inv, Category.assoc]
          _ = π₁ ≫ amalgCoproj m₃ .z2 := by rw [hw, hh₂_φ₃]
      refine VarietyAlg.hom_ext fun y ↦ ?_
      obtain ⟨x, rfl⟩ := hπ₁_surj y
      exact DFunLike.congr_fun hcomp_π₁ x
    have hcoassoc : ∀ c : C, U_a (a₁ c) = amalgDelta02 j p₁ (a₁ c) := fun c ↦ by
      have hco : a ≫ (T.δ.app A.A).right = a ≫ (T.map A.a).right :=
        congrArg CommaMorphism.right A.coassoc
      have hcomp : a₁ ≫ U_a = a₁ ≫ amalgDelta02 j p₁ := by
        calc a₁ ≫ U_a
          _ = a ≫ (e₁.hom ≫ e₁.inv ≫ (T.map A.a).right ≫ φ₃) := Category.assoc _ _ _
          _ = (a ≫ (T.map A.a).right) ≫ φ₃ := by rw [e₁.hom_inv_id_assoc, Category.assoc]
          _ = a ≫ ((T.δ.app A.A).right ≫ φ₃) := by rw [← hco, Category.assoc]
          _ = a₁ ≫ amalgDelta02 j p₁ := by rw [hδ_φ₃]; exact (Category.assoc _ _ _).symm
      exact DFunLike.congr_fun hcomp c
    have hrange_a₁ : ∀ c : C, c ∈ Set.range ιX ↔ a₁ c = copF c := fun c ↦ by
      rw [hrange_ιX]
      have he₁_inj : Function.Injective e₁.hom :=
        ((isIso_iff_bijective e₁.hom).mp inferInstance).1
      rw [← he₁_inj.eq_iff]
      exact Iff.of_eq (congrArg (a₁ c = ·) (DFunLike.congr_fun huA_e₁ c))
    let m₀ := boolSpanMor g' p₁
    let cop0F : X ⟶ amalgFreeProd m₀ := amalgCoproj m₀ false
    let cop0T : E₁ ⟶ amalgFreeProd m₀ := amalgCoproj m₀ true
    let eX : ∀ b : Bool, boolSpanFam g' p₁ b ⟶ boolSpanFam j p₁ b :=
      fun b ↦ match b with | false => ιX | true => 𝟙 E₁
    have heX_inj : ∀ b, Function.Injective (eX b) := by
      rintro (_ | _); exacts [hιX, Function.injective_id]
    have hcX : ∀ b, m₀ b ≫ eX b = m₁ b := by
      rintro (_ | _); exacts [hg'ιX, Category.comp_id p₁]
    let ιMap : amalgFreeProd m₀ ⟶ amalgFreeProd m₁ := amalgMap id eX hcX
    have hιMap_inj : Function.Injective ιMap :=
      amalgMap_injective hm₁ Function.injective_id heX_inj hcX hconf hstar hdstar htstar
    have ha₁_mem : ∀ c : C, a₁ c ∈ Set.range ιMap := fun c ↦ by
      rw [mem_range_amalgMap_iff_varFinset_subset hm₁ Function.injective_id heX_inj hcX
        hconf hstar hdstar htstar]
      intro q hq
      have hcl : (∃ y : E₁, q = amalgIn m₁ true y) ∨ ∃ c' : C, q = amalgIn m₁ false c' :=
        Quot.inductionOn q fun s ↦ by
          rcases s with b | ⟨_ | _, y⟩
          exacts [Or.inl ⟨p₁ b, (amalgIn_m m₁ true b).symm⟩, Or.inr ⟨y, rfl⟩, Or.inl ⟨y, rfl⟩]
      rcases hcl with ⟨y, rfl⟩ | ⟨c', rfl⟩
      · exact ⟨amalgIn m₀ true y, rfl⟩
      · by_cases hc' : c' ∈ Set.range j
        · obtain ⟨b, rfl⟩ := hc'
          exact ⟨amalgInB m₀ b, (amalgIn_m m₁ false b).symm⟩
        · have hfix : a₁ c' = copF c' :=
            coalgebra_fixed_of_mem_varFinset hconf hstar hdstar htstar hj hp₁ hν ha₁
              hε_a₁ hε_base hUa_inl hUa_inr hcoassoc hc' hq
          obtain ⟨x₀, rfl⟩ := (hrange_a₁ c').mpr hfix
          exact ⟨amalgIn m₀ false x₀, rfl⟩
    let sq_m₀ : IsPushout g p cop0F (π₁ ≫ cop0T) :=
      isPushout_of_eq_top hπg' (isPushout_amalgFreeProd_bool_of_factor hπ_surj p g')
    let e₀ : P_push ≅ amalgFreeProd m₀ := isoOfIsPushout (IsPushout.of_hasPushout g p) sq_m₀
    have he₀_inl : Limits.pushout.inl g p ≫ e₀.hom = cop0F :=
      (IsPushout.of_hasPushout g p).inl_desc _ _ _
    have he₀_inr : Limits.pushout.inr g p ≫ e₀.hom = π₁ ≫ cop0T :=
      (IsPushout.of_hasPushout g p).inr_desc _ _ _
    have hcop0F : cop0F ≫ ιMap = ιX ≫ copF := amalgCoproj_amalgMap id eX hcX false
    have hcop0T : cop0T ≫ ιMap = copT :=
      (amalgCoproj_amalgMap id eX hcX true).trans (Category.id_comp _)
    have hcmp_a₁ : cmp ≫ a₁ = e₀.hom ≫ ιMap :=
      Limits.pushout.hom_ext
        (calc Limits.pushout.inl g p ≫ cmp ≫ a₁
          _ = (Limits.pushout.inl g p ≫ cmp) ≫ a₁ := (Category.assoc _ _ _).symm
          _ = ιX ≫ a₁ := by rw [Limits.pushout.inl_desc]
          _ = ιX ≫ copF := VarietyAlg.hom_ext fun x ↦ (hrange_a₁ (ιX x)).mp ⟨x, rfl⟩
          _ = (Limits.pushout.inl g p ≫ e₀.hom) ≫ ιMap := by rw [he₀_inl, hcop0F]
          _ = Limits.pushout.inl g p ≫ e₀.hom ≫ ιMap := Category.assoc _ _ _)
        (calc Limits.pushout.inr g p ≫ cmp ≫ a₁
          _ = (Limits.pushout.inr g p ≫ cmp) ≫ a₁ := (Category.assoc _ _ _).symm
          _ = (ψ ≫ a) ≫ e₁.hom := by
              rw [Limits.pushout.inr_desc]; exact (Category.assoc _ _ _).symm
          _ = π₁ ≫ copT := by rw [Under.w A.a, hhA_e₁]
          _ = π₁ ≫ (cop0T ≫ ιMap) := by rw [hcop0T]
          _ = (Limits.pushout.inr g p ≫ e₀.hom) ≫ ιMap := by rw [he₀_inr, Category.assoc]
          _ = Limits.pushout.inr g p ≫ e₀.hom ≫ ιMap := Category.assoc _ _ _)
    have he₀_bij : Function.Bijective e₀.hom := (isIso_iff_bijective e₀.hom).mp inferInstance
    refine ⟨fun z₁ z₂ hz ↦ he₀_bij.1 (hιMap_inj ?_), fun c ↦ ?_⟩
    · change (e₀.hom ≫ ιMap) z₁ = (e₀.hom ≫ ιMap) z₂
      rw [← hcmp_a₁]; exact congrArg a₁ hz
    · obtain ⟨w₀, hw₀⟩ := ha₁_mem c
      refine ⟨e₀.inv w₀, ha₁ ?_⟩
      change (cmp ≫ a₁) (e₀.inv w₀) = a₁ c
      rw [hcmp_a₁, VarietyAlg.comp_apply]
      have hinv : e₀.hom (e₀.inv w₀) = w₀ := DFunLike.congr_fun e₀.inv_hom_id w₀
      rw [hinv, hw₀]
  · have hneC : Nonempty L.Constants := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      exact hν fun c₀ ↦ IsEmpty.elim hempty c₀
    obtain ⟨c₀⟩ := hneC
    have hsub_of_hom : ∀ {M : VarietyAlg K} (φ : B' ⟶ M), Subsingleton M := fun {M} φ ↦ by
      rw [← not_nontrivial_iff_subsingleton]; intro hnt
      have hinjM := hdstar ⟨c₀⟩ M.toBundled M.mem hnt
      refine hν fun c₁ c₂ hc ↦ hinjM ?_
      change (c₁ : B') = (c₂ : B') at hc
      exact (HomClass.map_constants φ c₁).symm.trans
        ((congrArg φ hc).trans (HomClass.map_constants φ c₂))
    have hsubP : Subsingleton P_push := hsub_of_hom (g' ≫ Limits.pushout.inl g p)
    have hsubC : Subsingleton C := hsub_of_hom j
    exact ⟨fun _ _ _ ↦ @Subsingleton.elim _ hsubP _ _,
      fun y ↦ ⟨(c₀ : P_push), @Subsingleton.elim _ hsubC _ y⟩⟩

/-- In `VarietyAlg (trsVariety R)` for a confluent term rewriting system `(L, R)` satisfying `(*)`,
`(**)`, and `(***)`, a morphism `p : B ⟶ E` is an effective codescent morphism if and only if it is
a codescent morphism. -/
theorem isEffectiveCodescentMorphism_iff_isCodescentMorphism_trsVariety
    {L : FirstOrder.Language.{u, 0}} [L.IsAlgebraic] {R : Set (L.Term ℕ × L.Term ℕ)}
    (hconf : Relation.IsConfluent (TrsStep R (α := ℕ)))
    (hstar : SatisfiesCondStar R)
    (hdstar : SatisfiesCondDoubleStar (trsVariety.{u, w} R))
    (htstar : SatisfiesCondTripleStar R)
    {B E : VarietyAlg (trsVariety.{u, w} R)} (p : B ⟶ E) :
    IsEffectiveCodescentMorphism p ↔ IsCodescentMorphism p :=
  ⟨IsEffectiveCodescentMorphism.isCodescentMorphism,
    isEffectiveCodescentMorphism_of_isCodescentMorphism_trsVariety hconf hstar hdstar htstar⟩

end EffectiveCodescentTrsVariety

end Papers.arxiv_2308_04747
