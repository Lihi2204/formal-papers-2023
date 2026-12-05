module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuele Maschio, "Implicative models of
   intuitionistic set theory", arXiv:2301.11740, https://arxiv.org/abs/2301.11740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11740.InternalSemantics

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Transport of Internal $\mathcal{L}_\in$-Models Along Categorical Equivalences

This module establishes invariance of categorical internal subobject semantics (`SatisfiesInt` and
`Satisfies`) for set-theoretic models `InternalSetModel C` under categorical equivalences
`E : C ≌ D` between elementary toposes, used in Section 5 of Samuele Maschio,
*Implicative models of intuitionistic set theory* (`arXiv:2301.11740v1`).

## Main declarations

- `Papers.«arxiv-2301.11740».InternalSetModel.mapEquivalence`: transport of `InternalSetModel C`
  along `E : C ≌ D`.
- `Papers.«arxiv-2301.11740».satisfiesInt_mapEquivalence_iff`: preservation of intuitionistic
  internal satisfaction `SatisfiesInt` under `E : C ≌ D`.
- `Papers.«arxiv-2301.11740».satisfies_mapEquivalence_iff`: preservation of classical first-order
  internal satisfaction `Satisfies` under `E : C ≌ D`.

## Source correspondence

Corresponds to `IMPLICATIVESETMODELversionesemplificata.tex`
(`arXiv:2301.11740v1`, Section 5, lines 444–446, transporting internal $\mathbf{IZF}$ models
across topos equivalences induced by Miquel's tripos completeness theorem).
-/

public section

namespace Papers.arxiv_2301_11740

open CategoryTheory CategoryTheory.Limits

attribute [local instance] InternalSetModel.mono_memHom
section EquivalenceTransport

variable {C D : Type*} [Category C] [IsElementaryTopos C] [Category D] [IsElementaryTopos D]

private lemma le_pullback_iff_exists_comm' {X Z : C} (f : X ⟶ Z) (R : Subobject X)
    (S : Subobject Z) :
    R ≤ (Subobject.pullback f).obj S ↔ ∃ u : (R : C) ⟶ (S : C), R.arrow ≫ f = u ≫ S.arrow :=
  ⟨fun h ↦ ⟨Subobject.ofLE R _ h ≫ Subobject.pullbackπ f S,
      by rw [Category.assoc, (Subobject.isPullback f S).w, ← Category.assoc, Subobject.ofLE_arrow]⟩,
    fun ⟨u, hu⟩ ↦ Subobject.le_pullback_of_comm f u hu.symm⟩

private lemma eq_of_top_le_mk_equalizer' {X Y : C} {f₁ f₂ : X ⟶ Y}
    (h : (⊤ : Subobject X) ≤ Subobject.mk (equalizer.ι f₁ f₂)) : f₁ = f₂ := by
  let s : X ⟶ equalizer f₁ f₂ :=
    inv (⊤ : Subobject X).arrow ≫ Subobject.ofLE _ _ h ≫ (Subobject.underlyingIso _).hom
  have hs : s ≫ equalizer.ι f₁ f₂ = 𝟙 X := by
    simp only [s, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk,
      Subobject.ofLE_arrow, IsIso.inv_hom_id]
  simpa only [← Category.assoc, hs, Category.id_comp] using s ≫= equalizer.condition f₁ f₂

/-- Transport of an internal $\mathcal{L}_\in$-model `ℳ : InternalSetModel C` along a categorical
equivalence `E : C ≌ D` between elementary toposes. -/
@[expose]
noncomputable def InternalSetModel.mapEquivalence (E : C ≌ D) (ℳ : InternalSetModel C) :
    InternalSetModel D where
  obj := E.functor.obj ℳ.obj
  memObj := E.functor.obj ℳ.memObj
  memHom := E.functor.map ℳ.memHom ≫
    Limits.prod.lift (E.functor.map Limits.prod.fst) (E.functor.map Limits.prod.snd)
  mono_memHom := by
    have : Limits.prod.lift (E.functor.map (Limits.prod.fst : Limits.prod ℳ.obj ℳ.obj ⟶ ℳ.obj))
        (E.functor.map Limits.prod.snd) = Limits.prodComparison E.functor ℳ.obj ℳ.obj := rfl
    rw [this]; exact mono_comp _ _

@[simp] theorem InternalSetModel.mapEquivalence_obj (E : C ≌ D) (ℳ : InternalSetModel C) :
    (ℳ.mapEquivalence E).obj = E.functor.obj ℳ.obj := rfl

@[simp] theorem InternalSetModel.mapEquivalence_memObj (E : C ≌ D) (ℳ : InternalSetModel C) :
    (ℳ.mapEquivalence E).memObj = E.functor.obj ℳ.memObj := rfl

theorem InternalSetModel.mapEquivalence_memHom (E : C ≌ D) (ℳ : InternalSetModel C) :
    (ℳ.mapEquivalence E).memHom =
      E.functor.map ℳ.memHom ≫
        Limits.prod.lift (E.functor.map Limits.prod.fst) (E.functor.map Limits.prod.snd) := rfl

private noncomputable def equivSubobject (E : C ≌ D) {X : C} {Y : D}
    (α : Y ≅ E.functor.obj X) : Subobject X ≃o Subobject Y := by
  have hle : ∀ S₁ S₂ : Subobject X,
      Subobject.mk (E.functor.map S₁.arrow ≫ α.inv) ≤
        Subobject.mk (E.functor.map S₂.arrow ≫ α.inv) ↔ S₁ ≤ S₂ := fun S₁ S₂ ↦
    ⟨fun h ↦ Subobject.le_of_comm (E.functor.preimage ((Subobject.underlyingIso _).inv ≫
        Subobject.ofLE _ _ h ≫ (Subobject.underlyingIso _).hom))
      (E.functor.map_injective (by
        rw [E.functor.map_comp, E.functor.map_preimage]
        exact (cancel_mono α.inv).mp (by
          simp only [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk,
            Subobject.ofLE_arrow, Subobject.underlyingIso_arrow]))),
    fun h ↦ Subobject.mk_le_mk_of_comm (E.functor.map (Subobject.ofLE S₁ S₂ h))
      (by rw [← Category.assoc, ← E.functor.map_comp, Subobject.ofLE_arrow])⟩
  let invFun : Subobject Y → Subobject X := fun R ↦
    Subobject.mk (E.inverse.map (R.arrow ≫ α.hom) ≫ (E.unitIso.app X).inv)
  have hright : ∀ R : Subobject Y, Subobject.mk (E.functor.map (invFun R).arrow ≫ α.inv) = R :=
    fun R ↦ by
      let n_R := E.inverse.map (R.arrow ≫ α.hom) ≫ (E.unitIso.app X).inv
      have hunit : E.functor.map (E.unitIso.app X).inv =
          (E.counitIso.app (E.functor.obj X)).hom :=
        (cancel_epi (E.functor.map (E.unitIso.app X).hom)).mp (by
          rw [← E.functor.map_comp, Iso.hom_inv_id, E.functor.map_id]
          exact (E.functor_unitIso_comp X).symm)
      have hj : E.functor.map (invFun R).arrow ≫ α.inv =
          (E.functor.map (Subobject.underlyingIso n_R).hom ≫
            (E.counitIso.app (R : D)).hom) ≫ R.arrow := by
        change E.functor.map (Subobject.mk n_R).arrow ≫ α.inv = _
        rw [← Subobject.underlyingIso_hom_comp_eq_mk n_R, E.functor.map_comp, Category.assoc,
          Category.assoc]; congr 1
        refine (cancel_mono α.hom).mp ?_
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, E.functor.map_comp, hunit,
          Category.assoc]
        exact E.counitIso.hom.naturality (R.arrow ≫ α.hom)
      exact (Subobject.mk_eq_mk_of_comm _ _
        (E.functor.mapIso (Subobject.underlyingIso n_R) ≪≫ E.counitIso.app (R : D))
        hj.symm).trans (Subobject.mk_arrow R)
  exact
    { toFun := fun S ↦ Subobject.mk (E.functor.map S.arrow ≫ α.inv)
      invFun := invFun
      left_inv := fun S ↦ le_antisymm ((hle _ _).mp (hright _).le) ((hle _ _).mp (hright _).ge)
      right_inv := hright
      map_rel_iff' := fun {S₁ S₂} ↦ hle S₁ S₂ }

omit [IsElementaryTopos C] [IsElementaryTopos D] in
private lemma equivSubobject_apply_mk (E : C ≌ D) {X : C} {Y : D}
    (α : Y ≅ E.functor.obj X) (S : Subobject X) :
    equivSubobject E α S = Subobject.mk (E.functor.map S.arrow ≫ α.inv) := rfl

private lemma equivSubobject_pullback (E : C ≌ D) {X₁ X₂ : C} {Y₁ Y₂ : D}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (α₁ : Y₁ ≅ E.functor.obj X₁) (α₂ : Y₂ ≅ E.functor.obj X₂)
    (hcomm : g ≫ α₂.hom = α₁.hom ≫ E.functor.map f) (S : Subobject X₂) :
    equivSubobject E α₁ ((Subobject.pullback f).obj S) =
      (Subobject.pullback g).obj (equivSubobject E α₂ S) := by
  have hiff : ∀ T : Subobject X₁, T ≤ (Subobject.pullback f).obj S ↔
      equivSubobject E α₁ T ≤ (Subobject.pullback g).obj (equivSubobject E α₂ S) := fun T ↦ by
    rw [le_pullback_iff_exists_comm', equivSubobject_apply_mk, equivSubobject_apply_mk,
      le_pullback_iff_exists_comm']
    let iT := Subobject.underlyingIso (E.functor.map T.arrow ≫ α₁.inv)
    let iS := Subobject.underlyingIso (E.functor.map S.arrow ≫ α₂.inv)
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨iT.hom ≫ E.functor.map u ≫ iS.inv, (cancel_mono α₂.hom).mp ?_⟩,
      fun ⟨v, hv⟩ ↦ ⟨E.functor.preimage (iT.inv ≫ v ≫ iS.hom), E.functor.map_injective ?_⟩⟩
    · simp only [Category.assoc]
      rw [← Category.assoc iS.inv, Subobject.underlyingIso_arrow, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, ← E.functor.map_comp, ← hu, E.functor.map_comp,
        ← Iso.inv_hom_id_assoc α₁ (E.functor.map f), ← Category.assoc _ α₁.inv,
        ← Category.assoc iT.hom, Subobject.underlyingIso_hom_comp_eq_mk, hcomm]
    · rw [E.functor.map_comp, E.functor.map_comp, E.functor.map_preimage]
      have hl : E.functor.map T.arrow ≫ E.functor.map f =
          iT.inv ≫ (Subobject.mk (E.functor.map T.arrow ≫ α₁.inv)).arrow ≫ g ≫ α₂.hom := by
        rw [hcomm, ← Category.assoc, ← Category.assoc, Subobject.underlyingIso_arrow,
          Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
      have hs1 : iS.hom ≫ E.functor.map S.arrow ≫ α₂.inv =
          (Subobject.mk (E.functor.map S.arrow ≫ α₂.inv)).arrow :=
        Subobject.underlyingIso_hom_comp_eq_mk _
      rw [hl, ← Category.assoc _ g, hv, Category.assoc, Category.assoc, ← hs1, Category.assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]; simp only [Category.assoc]
  exact eq_of_forall_le_iff fun R ↦ by
    rw [← (equivSubobject E α₁).symm_apply_le, hiff, OrderIso.apply_symm_apply]

private lemma equivSubobject_imp (E : C ≌ D) {X : C} {Y : D}
    (α : Y ≅ E.functor.obj X) (P Q : Subobject X) :
    equivSubobject E α (Subobject.imp P Q) =
      Subobject.imp (equivSubobject E α P) (equivSubobject E α Q) := eq_of_forall_le_iff fun _ ↦ by
  rw [Subobject.le_imp_iff, ← (equivSubobject E α).symm_apply_le, Subobject.le_imp_iff,
    ← (equivSubobject E α).le_iff_le, (equivSubobject E α).map_inf, OrderIso.apply_symm_apply]

private lemma equivSubobject_forall (E : C ≌ D) {X₁ X₂ : C} {Y₁ Y₂ : D}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (α₁ : Y₁ ≅ E.functor.obj X₁) (α₂ : Y₂ ≅ E.functor.obj X₂)
    (hcomm : g ≫ α₂.hom = α₁.hom ≫ E.functor.map f) (P : Subobject X₁) :
    equivSubobject E α₂ ((Subobject.forall f).obj P) =
      (Subobject.forall g).obj (equivSubobject E α₁ P) := eq_of_forall_le_iff fun _ ↦ by
  rw [Subobject.le_forall_iff, ← (equivSubobject E α₂).symm_apply_le, Subobject.le_forall_iff,
    ← (equivSubobject E α₁).le_iff_le, equivSubobject_pullback E f g α₁ α₂ hcomm,
    OrderIso.apply_symm_apply]

private lemma equivSubobject_exists (E : C ≌ D) {X₁ X₂ : C} {Y₁ Y₂ : D}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (α₁ : Y₁ ≅ E.functor.obj X₁) (α₂ : Y₂ ≅ E.functor.obj X₂)
    (hcomm : g ≫ α₂.hom = α₁.hom ≫ E.functor.map f) (P : Subobject X₁) :
    equivSubobject E α₂ ((Subobject.exists f).obj P) =
      (Subobject.exists g).obj (equivSubobject E α₁ P) := eq_of_forall_ge_iff fun _ ↦ by
  rw [(Subobject.existsPullbackAdj g).gc.le_iff_le, ← (equivSubobject E α₂).le_symm_apply,
    (Subobject.existsPullbackAdj f).gc.le_iff_le, ← (equivSubobject E α₁).le_iff_le,
    equivSubobject_pullback E f g α₁ α₂ hcomm, OrderIso.apply_symm_apply]

private noncomputable def powObjMapIso (E : C ≌ D) (M : C) :
    (n : ℕ) → powObj (E.functor.obj M) n ≅ E.functor.obj (powObj M n)
  | 0 => (asIso (Limits.terminalComparison E.functor)).symm
  | n + 1 => Limits.prod.mapIso (powObjMapIso E M n) (Iso.refl _) ≪≫
      (asIso (Limits.prodComparison E.functor (powObj M n) M)).symm

private lemma dropLastProj_powObjMapIso_comm (E : C ≌ D) (M : C) (n : ℕ) :
    dropLastProj (E.functor.obj M) n ≫ (powObjMapIso E M n).hom =
      (powObjMapIso E M (n + 1)).hom ≫ E.functor.map (dropLastProj M n) := by
  rw [dropLastProj_def, dropLastProj_def]
  change (Limits.prod.fst : Limits.prod (powObj (E.functor.obj M) n) (E.functor.obj M) ⟶ _) ≫
      (powObjMapIso E M n).hom =
    (Limits.prod.map (powObjMapIso E M n).hom (𝟙 _) ≫
        inv (Limits.prodComparison E.functor (powObj M n) M)) ≫ E.functor.map Limits.prod.fst
  rw [Category.assoc, show inv (Limits.prodComparison E.functor (powObj M n) M) ≫
      E.functor.map Limits.prod.fst = Limits.prod.fst from
    (IsIso.inv_comp_eq _).mpr (Limits.prodComparison_fst _ _ _).symm, Limits.prod.map_fst]

private lemma varProj_powObjMapIso (E : C ≌ D) (M : C) :
    ∀ {n : ℕ} (i : Fin n),
      varProj (E.functor.obj M) i = (powObjMapIso E M n).hom ≫ E.functor.map (varProj M i)
  | 0, i => i.elim0
  | n + 1, i => Fin.lastCases (by
      rw [varProj_last, varProj_last]
      change (Limits.prod.snd :
          Limits.prod (powObj (E.functor.obj M) n) (E.functor.obj M) ⟶ _) =
        (Limits.prod.map (powObjMapIso E M n).hom (𝟙 _) ≫
            inv (Limits.prodComparison E.functor (powObj M n) M)) ≫ E.functor.map Limits.prod.snd
      rw [Category.assoc, show inv (Limits.prodComparison E.functor (powObj M n) M) ≫
          E.functor.map Limits.prod.snd = Limits.prod.snd from
        (IsIso.inv_comp_eq _).mpr (Limits.prodComparison_snd _ _ _).symm,
        Limits.prod.map_snd, Category.comp_id]) (fun j ↦ by
      calc varProj (E.functor.obj M) j.castSucc
          = dropLastProj (E.functor.obj M) n ≫ varProj (E.functor.obj M) j := by
              rw [dropLastProj_def, varProj_castSucc]; rfl
        _ = dropLastProj (E.functor.obj M) n ≫
              ((powObjMapIso E M n).hom ≫ E.functor.map (varProj M j)) := by
              rw [varProj_powObjMapIso E M j]
        _ = (dropLastProj (E.functor.obj M) n ≫ (powObjMapIso E M n).hom) ≫
              E.functor.map (varProj M j) := by rw [Category.assoc]
        _ = ((powObjMapIso E M (n + 1)).hom ≫ E.functor.map (dropLastProj M n)) ≫
              E.functor.map (varProj M j) := by rw [dropLastProj_powObjMapIso_comm]
        _ = (powObjMapIso E M (n + 1)).hom ≫ E.functor.map (varProj M j.castSucc) := by
              rw [Category.assoc, ← E.functor.map_comp, dropLastProj_def, varProj_castSucc]; rfl) i

private lemma equivSubobject_diagSubobject (E : C ≌ D) (M : C) :
    equivSubobject E (asIso (Limits.prodComparison E.functor M M)).symm (diagSubobject M) =
      diagSubobject (E.functor.obj M) := by
  have : Mono (Limits.prod.lift (𝟙 M) (𝟙 M)) := mono_of_mono_fac (Limits.prod.lift_fst _ _)
  have : Mono (Limits.prod.lift (𝟙 (E.functor.obj M)) (𝟙 (E.functor.obj M))) :=
    mono_of_mono_fac (Limits.prod.lift_fst _ _)
  rw [equivSubobject_apply_mk, diagSubobject_def, diagSubobject_def]
  refine Subobject.mk_eq_mk_of_comm _ _
    (E.functor.mapIso (Subobject.underlyingIso (Limits.prod.lift (𝟙 M) (𝟙 M)))) ?_
  dsimp only [Functor.mapIso_hom, Iso.symm_inv, asIso_hom]
  apply Limits.prod.hom_ext
  · rw [Category.assoc, Limits.prod.lift_fst, Category.comp_id, Category.assoc,
      Limits.prodComparison_fst, ← E.functor.map_comp,
      ← show (Subobject.underlyingIso (Limits.prod.lift (𝟙 M) (𝟙 M))).hom =
          (Subobject.mk (Limits.prod.lift (𝟙 M) (𝟙 M))).arrow ≫ Limits.prod.fst by
        rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc, Limits.prod.lift_fst,
          Category.comp_id]]
  · rw [Category.assoc, Limits.prod.lift_snd, Category.comp_id, Category.assoc,
      Limits.prodComparison_snd, ← E.functor.map_comp,
      ← show (Subobject.underlyingIso (Limits.prod.lift (𝟙 M) (𝟙 M))).hom =
          (Subobject.mk (Limits.prod.lift (𝟙 M) (𝟙 M))).arrow ≫ Limits.prod.snd by
        rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc, Limits.prod.lift_snd,
          Category.comp_id]]

private lemma equivSubobject_memSubobject (E : C ≌ D) (ℳ : InternalSetModel C) :
    equivSubobject E (asIso (Limits.prodComparison E.functor ℳ.obj ℳ.obj)).symm
        (memSubobject ℳ) =
      memSubobject (ℳ.mapEquivalence E) := by
  have hm : Mono (ℳ.mapEquivalence E).memHom := (ℳ.mapEquivalence E).mono_memHom
  rw [equivSubobject_apply_mk, memSubobject_def, memSubobject_def]
  refine @Subobject.mk_eq_mk_of_comm _ _ _ _ _
    (E.functor.map (Subobject.mk ℳ.memHom).arrow ≫
      (asIso (Limits.prodComparison E.functor ℳ.obj ℳ.obj)).symm.inv)
    (ℳ.mapEquivalence E).memHom (mono_comp _ _) hm
    (E.functor.mapIso (Subobject.underlyingIso ℳ.memHom)) ?_
  dsimp only [Functor.mapIso_hom, Iso.symm_inv, asIso_hom]
  change E.functor.map (Subobject.underlyingIso ℳ.memHom).hom ≫
      (E.functor.map ℳ.memHom ≫ Limits.prodComparison E.functor ℳ.obj ℳ.obj) =
    E.functor.map (Subobject.mk ℳ.memHom).arrow ≫ Limits.prodComparison E.functor ℳ.obj ℳ.obj
  rw [← Category.assoc, ← E.functor.map_comp, Subobject.underlyingIso_hom_comp_eq_mk]

private lemma intSubobjectInterp_mapEquivalence (E : C ≌ D) (ℳ : InternalSetModel C) :
    ∀ {n : ℕ} (φ : IntFormula n),
      intSubobjectInterp (ℳ.mapEquivalence E) n φ =
        equivSubobject E (powObjMapIso E ℳ.obj n) (intSubobjectInterp ℳ n φ) := by
  have hpair : ∀ {n : ℕ} (i j : Fin n),
      Limits.prod.lift (varProj (E.functor.obj ℳ.obj) i) (varProj (E.functor.obj ℳ.obj) j) ≫
        (asIso (Limits.prodComparison E.functor ℳ.obj ℳ.obj)).symm.hom =
      (powObjMapIso E ℳ.obj n).hom ≫
        E.functor.map (Limits.prod.lift (varProj ℳ.obj i) (varProj ℳ.obj j)) := fun i j ↦ by
    apply (cancel_mono (asIso (Limits.prodComparison E.functor ℳ.obj ℳ.obj)).symm.inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc]
    dsimp only [Iso.symm_inv, asIso_hom]
    apply Limits.prod.hom_ext
    · rw [Limits.prod.lift_fst, Category.assoc, Category.assoc, Limits.prodComparison_fst,
        ← E.functor.map_comp, Limits.prod.lift_fst, varProj_powObjMapIso]
    · rw [Limits.prod.lift_snd, Category.assoc, Category.assoc, Limits.prodComparison_snd,
        ← E.functor.map_comp, Limits.prod.lift_snd, varProj_powObjMapIso]
  intro n φ; induction φ with
  | falsum =>
      rw [intSubobjectInterp_falsum, intSubobjectInterp_falsum, (equivSubobject E _).map_bot]; rfl
  | top =>
      rw [intSubobjectInterp_top, intSubobjectInterp_top, (equivSubobject E _).map_top]; rfl
  | equal i j =>
      rw [intSubobjectInterp_equal, intSubobjectInterp_equal,
        equivSubobject_pullback E _ _ (powObjMapIso E ℳ.obj _) _ (hpair i j),
        equivSubobject_diagSubobject]; rfl
  | mem i j =>
      rw [intSubobjectInterp_mem, intSubobjectInterp_mem,
        equivSubobject_pullback E _ _ (powObjMapIso E ℳ.obj _) _ (hpair i j),
        equivSubobject_memSubobject]; rfl
  | and _ _ ih₁ ih₂ =>
      rw [intSubobjectInterp_and, intSubobjectInterp_and, (equivSubobject E _).map_inf, ih₁, ih₂]
      rfl
  | or _ _ ih₁ ih₂ =>
      rw [intSubobjectInterp_or, intSubobjectInterp_or, (equivSubobject E _).map_sup, ih₁, ih₂]
      rfl
  | imp _ _ ih₁ ih₂ =>
      rw [intSubobjectInterp_imp, intSubobjectInterp_imp, equivSubobject_imp, ih₁, ih₂]; rfl
  | all _ ih =>
      rw [intSubobjectInterp_all, intSubobjectInterp_all, equivSubobject_forall E _ _
        (powObjMapIso E ℳ.obj _) (powObjMapIso E ℳ.obj _)
        (dropLastProj_powObjMapIso_comm E ℳ.obj _), ih]; rfl
  | ex _ ih =>
      rw [intSubobjectInterp_ex, intSubobjectInterp_ex, equivSubobject_exists E _ _
        (powObjMapIso E ℳ.obj _) (powObjMapIso E ℳ.obj _)
        (dropLastProj_powObjMapIso_comm E ℳ.obj _), ih]; rfl

/-- Categorical equivalences between elementary toposes preserve internal intuitionistic
satisfaction `SatisfiesInt`. -/
theorem satisfiesInt_mapEquivalence_iff (E : C ≌ D) (ℳ : InternalSetModel C)
    (φ : IntFormula 0) :
    (ℳ.mapEquivalence E).SatisfiesInt φ ↔ ℳ.SatisfiesInt φ := by
  rw [InternalSetModel.satisfiesInt_iff, InternalSetModel.satisfiesInt_iff,
    intSubobjectInterp_mapEquivalence]
  change equivSubobject E (powObjMapIso E ℳ.obj 0) (intSubobjectInterp ℳ 0 φ) = ⊤ ↔ _
  rw [← (equivSubobject E (powObjMapIso E ℳ.obj 0)).map_top]; exact (equivSubobject E _).eq_iff_eq

/-- Categorical equivalences between elementary toposes preserve internal first-order sentence
satisfaction `Satisfies`. -/
theorem satisfies_mapEquivalence_iff (E : C ≌ D) (ℳ : InternalSetModel C)
    (σ : FirstOrder.Language.setTheory.Sentence) :
    (ℳ.mapEquivalence E).Satisfies σ ↔ ℳ.Satisfies σ := by
  rw [InternalSetModel.satisfies_iff_satisfiesInt_ofBoundedFormula,
    InternalSetModel.satisfies_iff_satisfiesInt_ofBoundedFormula,
    satisfiesInt_mapEquivalence_iff]

end EquivalenceTransport

end Papers.arxiv_2301_11740
