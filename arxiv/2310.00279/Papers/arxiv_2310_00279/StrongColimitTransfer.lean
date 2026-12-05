module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico M. Vitale, "Completion under strong
   homotopy cokernels", arXiv:2310.00279, https://arxiv.org/abs/2310.00279, DOI:
   https://doi.org/10.70930/tac/p06rr0xs. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00279.StrongColimit
public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.Equalizers
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Strong Finite Colimit Transfer and Enriched Colimits in `Arrow A`

This module completes Section 3 of *Completion under strong homotopy cokernels* (Enrico M. Vitale,
`arXiv:2310.00279`) under standard Lean axioms:

- automatic finite-colimit preservation when images of finite colimits are `Θ`-strong
  (`preservesFiniteColimits_of_isStrongColimit`);
- transfer of finite-colimit `Θ`-strongness from initial objects and pushouts for arbitrary finite
  diagram categories in any universe (`isStrongColimit_mapCocone_of_initial_pushout` and
  `isStrongColimit_mapCocone_of_preserves_initial_pushout`);
- proof that finite colimits in `(A, ofInitial A)` are `Θ_∅`-strong
  (`isStrongInitial_ofIsInitial`, `isStrongPushout_ofIsInitial`, `isStrongColimit_ofInitial`);
- proof that `Arrow A` has finite colimits (`hasFiniteColimits_arrow`) and every finite colimit in
  `(Arrow A, Arrow.nullhomotopyStructure A)` is `Θ_Δ`-strong (`isStrongInitial_arrow`,
  `isStrongPushout_arrow`, `isStrongColimit_arrow`);
- proof that `gammaFunctor A` preserves finite colimits
  (`instPreservesFiniteColimitsGammaFunctor`), plus a non-vacuity witness on `Type`.

## Main declarations

- `Papers.arxiv_2310_00279.preservesFiniteColimits_of_isStrongColimit`
- `Papers.arxiv_2310_00279.isStrongColimit_mapCocone_of_initial_pushout`
- `Papers.arxiv_2310_00279.isStrongColimit_mapCocone_of_preserves_initial_pushout`
- `Papers.arxiv_2310_00279.isStrongInitial_ofIsInitial`, `isStrongPushout_ofIsInitial`,
  `isStrongColimit_ofInitial`
- `Papers.arxiv_2310_00279.hasFiniteColimits_arrow`, `isStrongInitial_arrow`,
  `isStrongPushout_arrow`, `isStrongColimit_arrow`, `instPreservesFiniteColimitsGammaFunctor`
- `Papers.arxiv_2310_00279.exists_nontrivial_strong_colimit_type`

## Source correspondence

Corresponds to `main.tex` (`\label{PropEnrLimArr}`,
`arXiv:2310.00279`):
- `\label{PropEnrLimArr}` (1) -> `isStrongInitial_ofIsInitial`, `isStrongPushout_ofIsInitial`,
  `isStrongColimit_ofInitial`
- `\label{PropEnrLimArr}` (2) -> `hasFiniteColimits_arrow`, `isStrongInitial_arrow`,
  `isStrongPushout_arrow`, `isStrongColimit_arrow`
- `\label{PropEnrLimArr}` (3) -> `instPreservesFiniteColimitsGammaFunctor`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_00279

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

/-! ## General finite-colimit and `Θ`-strongness transfer from initial objects and pushouts -/

section FiniteColimitTransfer

universe w' w wθ v₂ v₁ u₂ u₁

variable {C : Type u₁} [Category.{v₁} C] {B : Type u₂} [Category.{v₂} B]

/-- Any functor whose images of finite colimits are `Θ`-strong finite colimits automatically
preserves finite colimits. -/
theorem preservesFiniteColimits_of_isStrongColimit (Θ : NullhomotopyStructure.{wθ} B)
    (F : C ⥤ B)
    (hStrong : ∀ (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ C)
      {c : Cocone K}, IsColimit c → IsStrongColimit Θ (F.mapCocone c)) :
    PreservesFiniteColimits F where
  preservesFiniteColimits J _ _ := ⟨fun {_} ↦ ⟨fun hc ↦ (hStrong J _ hc).1⟩⟩

section TransferFromInitialAndPushouts

variable (Θ : NullhomotopyStructure.{wθ} B) (G : C ⥤ B)

private lemma isStrongPushout_of_isStrongColimit_mapCocone {W X Y P : C}
    {f : W ⟶ X} {g : W ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P} {w : f ≫ inl = g ≫ inr}
    (hs : IsStrongColimit Θ (G.mapCocone (PushoutCocone.mk inl inr w))) :
    Θ.IsStrongPushout (G.map f) (G.map g) (G.map inl) (G.map inr) := by
  let e : (span f g ⋙ G) ≅ span (G.map f) (G.map g) :=
    diagramIsoSpan (span f g ⋙ G)
  let cG : PushoutCocone (G.map f) (G.map g) :=
    PushoutCocone.mk (G.map inl) (G.map inr) (by simp only [← G.map_comp, w])
  have hc : cG ≅ (Cocone.precompose e.inv).obj
      (G.mapCocone (PushoutCocone.mk inl inr w)) :=
    Cocone.ext (Iso.refl _) (by
      rintro (_ | (_ | _)) <;> simp [e, cG])
  exact (isStrongColimit_pushoutCocone_iff Θ (G.map f) (G.map g) (G.map inl) (G.map inr)
    (by simp only [← G.map_comp, w])).1 (IsStrongColimit.of_natIso e hc hs)

private lemma isStrongColimit_mapCocone_of_isStrongPushout {W X Y P : C}
    {f : W ⟶ X} {g : W ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P} {w : f ≫ inl = g ≫ inr}
    (hs : Θ.IsStrongPushout (G.map f) (G.map g) (G.map inl) (G.map inr)) :
    IsStrongColimit Θ (G.mapCocone (PushoutCocone.mk inl inr w)) := by
  let e : span (G.map f) (G.map g) ≅ (span f g ⋙ G) :=
    (diagramIsoSpan (span f g ⋙ G)).symm
  let cG : PushoutCocone (G.map f) (G.map g) :=
    PushoutCocone.mk (G.map inl) (G.map inr) (by simp only [← G.map_comp, w])
  have hc : G.mapCocone (PushoutCocone.mk inl inr w) ≅
      (Cocone.precompose e.inv).obj cG :=
    Cocone.ext (Iso.refl _) (by
      rintro (_ | (_ | _)) <;> simp [e, cG])
  exact IsStrongColimit.of_natIso e hc
    ((isStrongColimit_pushoutCocone_iff Θ (G.map f) (G.map g) (G.map inl) (G.map inr)
      (by simp only [← G.map_comp, w])).2 hs)

private lemma isStrongColimit_empty_of_hasInitial [HasInitial C]
    (hInit : IsStrongColimit Θ (G.mapCocone (colimit.cocone (Functor.empty.{0} C))))
    {J : Type w} [Category.{w'} J] [IsEmpty J] (K : J ⥤ C)
    {c : Cocone K} (hc : IsColimit c) :
    IsStrongColimit Θ (G.mapCocone c) := by
  let hInitG := (isColimitEquivIsInitialOfIsEmpty B _) hInit.1.some
  have hsInitG : IsStrongInitial Θ hInitG :=
    IsStrongColimit.isStrongInitial_of_isEmpty hInit
  let hI : IsInitial c.pt := (isColimitEquivIsInitialOfIsEmpty C c) hc
  let e₀ : ⊥_ C ≅ c.pt := initialIsInitial.uniqueUpToIso hI
  let hcG : IsColimit (G.mapCocone c) :=
    (isColimitEquivIsInitialOfIsEmpty B _).symm (hInitG.ofIso (G.mapIso e₀))
  exact isStrongColimit_of_isInitial Θ hcG
    ((isStrongInitial_iff_of_iso hInitG _ (G.mapIso e₀)).1 hsInitG)

private lemma isStrongColimit_binaryCofan_of_isStrongInitial_of_isStrongPushout
    [HasInitial C] [HasPushouts C]
    (hInit : IsStrongColimit Θ (G.mapCocone (colimit.cocone (Functor.empty.{0} C))))
    (hPush : ∀ ⦃Z X Y : C⦄ (f : Z ⟶ X) (g : Z ⟶ Y),
      IsStrongColimit Θ (G.mapCocone (PushoutCocone.mk
        (pushout.inl f g) (pushout.inr f g) (pushout.condition))))
    (X Y : C) [HasBinaryCoproduct X Y] :
    IsStrongColimit Θ (G.mapCocone
      (BinaryCofan.mk (coprod.inl : X ⟶ X ⨿ Y) coprod.inr)) := by
  let cP : Cocone (pair X Y) :=
    (colimitCoconeOfInitialAndPushouts (pair X Y)).cocone
  have eCoc : BinaryCofan.mk (coprod.inl : X ⟶ X ⨿ Y) coprod.inr ≅ cP :=
    Cocone.ext (coprodIsoPushout X Y) (by
      rintro ⟨_ | _⟩ <;> simp [cP, colimitCoconeOfInitialAndPushouts])
  refine IsStrongColimit.of_isoCocone ((Cocone.functoriality _ G).mapIso eCoc).symm ?_
  have hsSq : Θ.IsStrongPushout (G.map (initial.to X)) (G.map (initial.to Y))
      (G.map (pushout.inl (initial.to X) (initial.to Y)))
      (G.map (pushout.inr (initial.to X) (initial.to Y))) :=
    isStrongPushout_of_isStrongColimit_mapCocone Θ G (hPush (initial.to X) (initial.to Y))
  have hcG : IsColimit (G.mapCocone cP) :=
    isBinaryCoproductOfIsInitialIsPushout _ _
      ((isColimitEquivIsInitialOfIsEmpty B _) hInit.1.some) _ _ hsSq.1.isColimit
  have hsInitG : IsStrongInitial Θ ((isColimitEquivIsInitialOfIsEmpty B _) hInit.1.some) :=
    IsStrongColimit.isStrongInitial_of_isEmpty hInit
  refine ⟨⟨hcG⟩, fun W τ t ht ↦ ?_⟩
  change G.obj (pushout (initial.to X) (initial.to Y)) ⟶ W at t
  let φ : Θ.hom (G.map (pushout.inl (initial.to X) (initial.to Y)) ≫ t) :=
    Θ.congr (ht ⟨WalkingPair.left⟩).symm (τ.hom ⟨WalkingPair.left⟩)
  let ψ : Θ.hom (G.map (pushout.inr (initial.to X) (initial.to Y)) ≫ t) :=
    Θ.congr (ht ⟨WalkingPair.right⟩).symm (τ.hom ⟨WalkingPair.right⟩)
  have hInitEq : G.map (initial.to X) ≫
      G.map (pushout.inl (initial.to X) (initial.to Y)) ≫ t =
      ((isColimitEquivIsInitialOfIsEmpty B _) hInit.1.some).to W :=
    ((isColimitEquivIsInitialOfIsEmpty B _) hInit.1.some).hom_ext _ _
  have hcompat : HEq (Θ.whiskerLeft (G.map (initial.to X)) φ)
      (Θ.whiskerLeft (G.map (initial.to Y)) ψ) := by
    have ha := (hsInitG W).2.elim
      (Θ.congr hInitEq (Θ.whiskerLeft (G.map (initial.to X)) φ))
      (Θ.congr (by rw [← hInitEq, ← Category.assoc, ← G.map_comp,
        initial.hom_ext (initial.to Y ≫ _) (initial.to X ≫ _),
        G.map_comp, Category.assoc]) (Θ.whiskerLeft (G.map (initial.to Y)) ψ))
    exact (heq_congr_eq _ _).symm.trans ((heq_of_eq ha).trans (heq_congr_eq _ _))
  obtain ⟨lam, ⟨hl, hr⟩, huniq⟩ := hsSq.2 t φ ψ hcompat
  refine ⟨lam, fun ⟨d⟩ ↦ ?_, fun lam' hlam' ↦ ?_⟩
  · cases d with
    | left => exact (heq_of_eq hl).trans (heq_congr_eq _ _)
    | right => exact (heq_of_eq hr).trans (heq_congr_eq _ _)
  · exact huniq lam'
      ⟨eq_of_heq ((hlam' ⟨WalkingPair.left⟩).trans (heq_congr_eq _ _).symm),
       eq_of_heq ((hlam' ⟨WalkingPair.right⟩).trans (heq_congr_eq _ _).symm)⟩

private lemma isStrongColimit_cofan_fin [HasInitial C] [HasPushouts C] [HasFiniteColimits C]
    (hInit : IsStrongColimit Θ (G.mapCocone (colimit.cocone (Functor.empty.{0} C))))
    (hPush : ∀ ⦃Z X Y : C⦄ (f : Z ⟶ X) (g : Z ⟶ Y),
      IsStrongColimit Θ (G.mapCocone (PushoutCocone.mk
        (pushout.inl f g) (pushout.inr f g) (pushout.condition)))) :
    ∀ (n : ℕ) (f : Fin n → C),
      IsStrongColimit Θ (G.mapCocone (colimit.cocone (Discrete.functor f)))
  | 0 => fun f ↦ isStrongColimit_empty_of_hasInitial Θ G hInit _ (colimit.isColimit _)
  | n + 1 => fun f ↦ by
    have ih := isStrongColimit_cofan_fin hInit hPush n (fun i : Fin n ↦ f i.succ)
    have hbin := isStrongColimit_binaryCofan_of_isStrongInitial_of_isStrongPushout Θ G
      hInit hPush (f 0) (∐ fun i : Fin n ↦ f i.succ)
    let c₁ := colimit.cocone (Discrete.functor fun i : Fin n ↦ f i.succ)
    let c₂ : BinaryCofan (f 0) c₁.pt := BinaryCofan.mk coprod.inl coprod.inr
    let cExt : Cofan f := extendCofan c₁ c₂
    have hcExt : IsColimit cExt :=
      extendCofanIsColimit f (colimit.isColimit _) (coprodIsCoprod (f 0) c₁.pt)
    refine IsStrongColimit.of_isoCocone ((Cocone.functoriality _ G).mapIso
      ((colimit.isColimit _).uniqueUpToIso hcExt)).symm ?_
    let c₁G : Cofan (fun i : Fin n ↦ G.obj (f i.succ)) :=
      Cofan.mk (G.obj c₁.pt) fun i ↦ G.map (c₁.ι.app ⟨i⟩)
    have hc₁G : IsColimit c₁G :=
      (isColimitMapCoconeCofanMkEquiv G (fun i : Fin n ↦ f i.succ) _).1
        (IsColimit.ofIsoColimit ih.1.some ((Cocone.functoriality _ G).mapIso
          (Cocone.ext (Iso.refl _) (by rintro ⟨i⟩; simp [c₁]))))
    have hcG' := extendCofanIsColimit (fun i ↦ G.obj (f i)) hc₁G
      ((isColimitMapCoconeBinaryCofanEquiv G c₂.inl c₂.inr).1 hbin.1.some)
    have hcG'' : IsColimit
        (Cofan.mk (G.obj c₂.pt) fun j : Fin (n + 1) ↦ G.map (cExt.ι.app ⟨j⟩)) := by
      refine IsColimit.ofIsoColimit hcG' (Cocone.ext (Iso.refl _) ?_)
      rintro ⟨j⟩
      refine Fin.cases (by dsimp [cExt, extendCofan]; exact Category.comp_id _) (fun i ↦ ?_) j
      dsimp [c₁G, cExt, extendCofan]; rw [Category.comp_id, G.map_comp]
    have hcExtG : IsColimit (G.mapCocone cExt) :=
      IsColimit.ofIsoColimit ((isColimitMapCoconeCofanMkEquiv G f _).symm hcG'')
        ((Cocone.functoriality _ G).mapIso
          (Cocone.ext (Iso.refl _) (by rintro ⟨j⟩; dsimp [Cofan.mk]; exact Category.comp_id _)))
    refine ⟨⟨hcExtG⟩, fun W τ t ht ↦ ?_⟩
    change G.obj c₂.pt ⟶ W at t
    let τ₁ : NaturalNullhomotopy Θ (Discrete.functor (fun i : Fin n ↦ f i.succ) ⋙ G)
        ((Functor.const _).obj W) :=
      NaturalNullhomotopy.ofDiscrete Θ (fun i ↦ τ.toNatTrans.app ⟨i.succ⟩) (fun i ↦ τ.hom ⟨i.succ⟩)
    have ht₁ : ∀ d : Discrete (Fin n),
        (G.mapCocone c₁).ι.app d ≫ (G.map c₂.inr ≫ t) = τ₁.toNatTrans.app d := fun ⟨i⟩ ↦ by
      have hi := ht ⟨i.succ⟩; dsimp [cExt, extendCofan] at hi
      rw [G.map_comp, Category.assoc] at hi; simpa [τ₁] using hi
    obtain ⟨ψ₁, hψ₁, huniq₁⟩ := ih.2 W τ₁ (G.map c₂.inr ≫ t) ht₁
    let τ₂ : NaturalNullhomotopy Θ (pair (f 0) c₁.pt ⋙ G) ((Functor.const _).obj W) :=
      NaturalNullhomotopy.ofDiscrete Θ
        (fun | WalkingPair.left => τ.toNatTrans.app ⟨0⟩ | .right => G.map c₂.inr ≫ t)
        (fun | WalkingPair.left => τ.hom ⟨0⟩ | .right => ψ₁)
    have hτ₁ : ∀ i : Fin n, τ₁.hom ⟨i⟩ = τ.hom ⟨i.succ⟩ :=
      fun i ↦ NaturalNullhomotopy.ofDiscrete_hom Θ _ _ ⟨i⟩
    have hτ₂L : τ₂.hom ⟨WalkingPair.left⟩ = τ.hom ⟨0⟩ :=
      NaturalNullhomotopy.ofDiscrete_hom Θ _ _ ⟨WalkingPair.left⟩
    have hτ₂R : τ₂.hom ⟨WalkingPair.right⟩ = ψ₁ :=
      NaturalNullhomotopy.ofDiscrete_hom Θ _ _ ⟨WalkingPair.right⟩
    have ht₂ : ∀ d : Discrete WalkingPair, (G.mapCocone c₂).ι.app d ≫ t = τ₂.toNatTrans.app d := by
      rintro ⟨_ | _⟩
      · simpa [cExt, extendCofan, c₂, τ₂] using ht ⟨0⟩
      · simp [c₂, τ₂]
    obtain ⟨ψ, hψ, huniq⟩ := hbin.2 W τ₂ t ht₂
    refine ⟨ψ, fun ⟨j⟩ ↦ ?_, fun ψ' hψ' ↦ ?_⟩
    · refine Fin.cases ?_ ?_ j
      · exact (heq_whiskerLeft_congr_eq (by dsimp [cExt, extendCofan, c₂]; rfl) rfl HEq.rfl).trans
          ((hψ ⟨WalkingPair.left⟩).trans (heq_of_eq hτ₂L))
      · intro i
        have hright := (hψ ⟨WalkingPair.right⟩).trans (heq_of_eq hτ₂R)
        have hc1_eq : (G.mapCocone cExt).ι.app ⟨i.succ⟩ =
            (G.mapCocone (colimit.cocone (Discrete.functor fun i ↦ f i.succ))).ι.app ⟨i⟩ ≫
              (G.mapCocone (BinaryCofan.mk coprod.inl coprod.inr)).ι.app
                ⟨WalkingPair.right⟩ := by
          dsimp [cExt, extendCofan, c₁, c₂]; rw [G.map_comp]
        exact (heq_whiskerLeft_congr_eq hc1_eq rfl HEq.rfl).trans <|
          (heq_whiskerLeft_comp _ _ _).trans <|
          (heq_whiskerLeft_congr_eq rfl rfl hright).trans <|
          (hψ₁ ⟨i⟩).trans (heq_of_eq (hτ₁ i))
    · have hright' : Θ.whiskerLeft (G.map coprod.inr) ψ' = ψ₁ := by
        refine huniq₁ (Θ.whiskerLeft (G.map coprod.inr) ψ') fun ⟨i⟩ ↦ ?_
        have hc1_eq :
            (G.mapCocone (colimit.cocone (Discrete.functor fun i ↦ f i.succ))).ι.app ⟨i⟩ ≫
              G.map coprod.inr = (G.mapCocone cExt).ι.app ⟨i.succ⟩ := by
          dsimp [cExt, extendCofan, c₁, c₂]; rw [G.map_comp]
        exact (heq_whiskerLeft_comp _ _ _).symm.trans <|
          (heq_whiskerLeft_congr_eq hc1_eq rfl HEq.rfl).trans <|
          (hψ' ⟨i.succ⟩).trans (heq_of_eq (hτ₁ i)).symm
      refine huniq ψ' fun ⟨d⟩ ↦ ?_
      cases d with
      | left =>
        exact (heq_whiskerLeft_congr_eq
            (by dsimp [cExt, extendCofan]; rfl) rfl HEq.rfl).trans <|
          (hψ' ⟨0⟩).trans (heq_of_eq hτ₂L).symm
      | right =>
        exact (heq_whiskerLeft_congr_eq rfl rfl HEq.rfl).trans <|
          (heq_of_eq hright').trans (heq_of_eq hτ₂R).symm

private lemma isStrongColimit_cofan_of_finite [HasInitial C] [HasPushouts C] [HasFiniteColimits C]
    (hInit : IsStrongColimit Θ (G.mapCocone (colimit.cocone (Functor.empty.{0} C))))
    (hPush : ∀ ⦃Z X Y : C⦄ (f : Z ⟶ X) (g : Z ⟶ Y),
      IsStrongColimit Θ (G.mapCocone (PushoutCocone.mk
        (pushout.inl f g) (pushout.inr f g) (pushout.condition))))
    (ι : Type) [Finite ι] (K : Discrete ι ⥤ C) :
    IsStrongColimit Θ (G.mapCocone (colimit.cocone K)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let eCat : Discrete (Fin n) ≌ Discrete ι := Discrete.equivalence e.symm
  let K' : Discrete (Fin n) ⥤ C := eCat.functor ⋙ K
  have hsK' : IsStrongColimit Θ (G.mapCocone (colimit.cocone
      (Discrete.functor fun i : Fin n ↦ K'.obj ⟨i⟩))) :=
    isStrongColimit_cofan_fin Θ G hInit hPush n _
  let hIso : Discrete.functor (fun i : Fin n ↦ K'.obj ⟨i⟩) ≅ K' :=
    Discrete.natIso fun ⟨_⟩ ↦ Iso.refl _
  let hIsoG : (Discrete.functor fun i : Fin n ↦ K'.obj ⟨i⟩) ⋙ G ≅ K' ⋙ G :=
    Functor.isoWhiskerRight hIso G
  let cIsoG : G.mapCocone (colimit.cocone K') ≅
      (Cocone.precompose hIsoG.inv).obj
        (G.mapCocone (colimit.cocone (Discrete.functor fun i : Fin n ↦ K'.obj ⟨i⟩))) :=
    Cocone.ext (G.mapIso (HasColimit.isoOfNatIso hIso.symm)) (by
      intro ⟨i⟩
      dsimp [hIsoG]
      rw [← G.map_comp, HasColimit.ι_isoOfNatIso_hom]
      simp [hIso])
  have hsK'' : IsStrongColimit Θ (G.mapCocone (colimit.cocone K')) :=
    IsStrongColimit.of_natIso hIsoG cIsoG hsK'
  have hcW : (G.mapCocone (colimit.cocone K)).whisker eCat.functor ≅
      G.mapCocone (colimit.cocone K') :=
    (Cocone.functoriality _ G).mapIso
      (((colimit.isColimit K).whiskerEquivalence eCat).uniqueUpToIso (colimit.isColimit K'))
  exact IsStrongColimit.of_equiv eCat (IsStrongColimit.of_isoCocone hcW.symm hsK'')

private lemma isStrongColimit_coequalizer [HasInitial C] [HasBinaryCoproducts C] [HasPushouts C]
    (hInit : IsStrongColimit Θ (G.mapCocone (colimit.cocone (Functor.empty.{0} C))))
    (hPush : ∀ ⦃Z X Y : C⦄ (f : Z ⟶ X) (g : Z ⟶ Y),
      IsStrongColimit Θ (G.mapCocone (PushoutCocone.mk
        (pushout.inl f g) (pushout.inr f g) (pushout.condition))))
    (K : WalkingParallelPair ⥤ C) [HasColimit K] :
    IsStrongColimit Θ (G.mapCocone (colimit.cocone K)) := by
  have : PreservesColimitsOfShape (Discrete.{0} PEmpty) G :=
    ⟨fun {_} ↦ ⟨fun hc ↦ (isStrongColimit_empty_of_hasInitial Θ G hInit _ hc).1⟩⟩
  have : PreservesColimitsOfShape WalkingSpan G :=
    preservesColimitsOfShape_walkingCospan_of_forall_isPushout fun X Y Z f g _ ↦
      ⟨_, _, _, IsPushout.of_hasPushout f g,
        (isStrongPushout_of_isStrongColimit_mapCocone Θ G (hPush f g)).1⟩
  have : PreservesColimitsOfShape (Discrete WalkingPair) G :=
    preservesBinaryCoproducts_of_preservesInitial_and_pushouts G
  have : PreservesColimitsOfShape WalkingParallelPair G :=
    preservesCoequalizers_of_preservesPushouts_and_binaryCoproducts G
  let cEq := HasCoequalizersOfHasPushoutsAndBinaryCoproducts.coequalizerCocone K
  let hcEq := HasCoequalizersOfHasPushoutsAndBinaryCoproducts.coequalizerCoconeIsColimit K
  refine IsStrongColimit.of_isoCocone
    ((Cocone.functoriality _ G).mapIso (hcEq.uniqueUpToIso (colimit.isColimit K))) ?_
  let fL : K.obj .one ⨿ K.obj .zero ⟶ K.obj .one :=
    coprod.desc (𝟙 _) (K.map WalkingParallelPairHom.left)
  let fR : K.obj .one ⨿ K.obj .zero ⟶ K.obj .one :=
    coprod.desc (𝟙 _) (K.map WalkingParallelPairHom.right)
  let inl := pushout.inl fL fR
  let inr := pushout.inr fL fR
  have hinl_inr : inl = inr :=
    HasCoequalizersOfHasPushoutsAndBinaryCoproducts.pushoutInl_eq_pushout_inr K
  have hbin : IsStrongColimit Θ (G.mapCocone
      (BinaryCofan.mk (coprod.inl : K.obj .one ⟶ K.obj .one ⨿ K.obj .zero) coprod.inr)) :=
    isStrongColimit_binaryCofan_of_isStrongInitial_of_isStrongPushout Θ G hInit hPush
      (K.obj .one) (K.obj .zero)
  have hsSq : Θ.IsStrongPushout (G.map fL) (G.map fR) (G.map inl) (G.map inr) :=
    isStrongPushout_of_isStrongColimit_mapCocone Θ G (hPush fL fR)
  refine ⟨⟨isColimitOfPreserves G hcEq⟩, fun W τ h ht ↦ ?_⟩
  change G.obj (pushout fL fR) ⟶ W at h
  have hcEq1 : (G.mapCocone cEq).ι.app WalkingParallelPair.one = G.map inl :=
    congrArg G.map (by dsimp [cEq]; simp; rfl)
  have hcEq0 : (G.mapCocone cEq).ι.app WalkingParallelPair.zero =
      G.map (K.map WalkingParallelPairHom.left) ≫ G.map inl := by
    rw [← G.map_comp]
    exact congrArg G.map (by dsimp [cEq]; simp; rfl)
  have hL : G.map inl ≫ h = τ.toNatTrans.app WalkingParallelPair.one := by
    rw [← hcEq1]; exact ht WalkingParallelPair.one
  have hR : G.map inr ≫ h = τ.toNatTrans.app WalkingParallelPair.one := by
    rw [← hinl_inr]; exact hL
  let φ : Θ.hom (G.map inl ≫ h) := Θ.congr hL.symm (τ.hom WalkingParallelPair.one)
  let ψ : Θ.hom (G.map inr ≫ h) := Θ.congr hR.symm (τ.hom WalkingParallelPair.one)
  have hLR : G.map fL ≫ G.map inl ≫ h = G.map fR ≫ G.map inr ≫ h := by
    rw [← Category.assoc, ← G.map_comp, pushout.condition, G.map_comp, Category.assoc]
  have hcompatEq : Θ.whiskerLeft (G.map fL) φ = Θ.congr hLR.symm (Θ.whiskerLeft (G.map fR) ψ) := by
    refine hbin.hom_ext_nullhomotopy fun ⟨d⟩ ↦ ?_
    cases d with
    | left =>
      have hfl : (G.mapCocone (BinaryCofan.mk coprod.inl coprod.inr)).ι.app
          ⟨WalkingPair.left⟩ ≫ G.map fL = 𝟙 (G.obj (K.obj .one)) := by
        change G.map coprod.inl ≫ G.map fL = _; rw [← G.map_comp, coprod.inl_desc, G.map_id]
      have hfr : (G.mapCocone (BinaryCofan.mk coprod.inl coprod.inr)).ι.app
          ⟨WalkingPair.left⟩ ≫ G.map fR = 𝟙 (G.obj (K.obj .one)) := by
        change G.map coprod.inl ≫ G.map fR = _; rw [← G.map_comp, coprod.inl_desc, G.map_id]
      exact eq_of_heq <|
        (heq_whiskerLeft_comp _ _ _).symm.trans <|
        (heq_whiskerLeft_congr_eq hfl rfl HEq.rfl).trans <|
        (heq_whiskerLeft_id φ).trans <| (heq_congr_eq _ _).trans <|
        (heq_congr_eq _ _).symm.trans <| (heq_whiskerLeft_id ψ).symm.trans <|
        (heq_whiskerLeft_congr_eq hfr.symm rfl HEq.rfl).trans <|
        (heq_whiskerLeft_comp _ _ _).trans
          (heq_whiskerLeft_congr_eq rfl hLR.symm (heq_congr_eq _ _).symm)
    | right =>
      have hfl : (G.mapCocone (BinaryCofan.mk coprod.inl coprod.inr)).ι.app
          ⟨WalkingPair.right⟩ ≫ G.map fL = G.map (K.map .left) := by
        change G.map coprod.inr ≫ G.map fL = _; rw [← G.map_comp, coprod.inr_desc]
      have hfr : (G.mapCocone (BinaryCofan.mk coprod.inl coprod.inr)).ι.app
          ⟨WalkingPair.right⟩ ≫ G.map fR = G.map (K.map .right) := by
        change G.map coprod.inr ≫ G.map fR = _; rw [← G.map_comp, coprod.inr_desc]
      have hnL := (τ.heq_naturality WalkingParallelPairHom.left).symm.trans
        (heq_whiskerRight_id (τ.hom .zero))
      have hnR := (τ.heq_naturality WalkingParallelPairHom.right).symm.trans
        (heq_whiskerRight_id (τ.hom .zero))
      exact eq_of_heq <|
        (heq_whiskerLeft_comp _ _ _).symm.trans <|
        (heq_whiskerLeft_congr_eq hfl rfl HEq.rfl).trans <|
        (heq_whiskerLeft_congr_eq rfl hL (heq_congr_eq _ _)).trans <| hnL.trans <| hnR.symm.trans <|
        (heq_whiskerLeft_congr_eq rfl hR.symm (heq_congr_eq _ _).symm).trans <|
        (heq_whiskerLeft_congr_eq hfr.symm rfl HEq.rfl).trans <|
        (heq_whiskerLeft_comp _ _ _).trans
          (heq_whiskerLeft_congr_eq rfl hLR.symm (heq_congr_eq _ _).symm)
  have hcompat : HEq (Θ.whiskerLeft (G.map fL) φ) (Θ.whiskerLeft (G.map fR) ψ) := by
    rw [hcompatEq]; exact heq_congr_eq _ _
  obtain ⟨lam, ⟨hl, _⟩, huniq⟩ := hsSq.2 h φ ψ hcompat
  refine ⟨lam, fun d ↦ ?_, fun lam' hlam' ↦ ?_⟩
  · cases d with
    | zero =>
      exact (heq_whiskerLeft_congr_eq hcEq0 rfl HEq.rfl).trans <|
        (heq_whiskerLeft_comp _ _ _).trans <|
        (heq_whiskerLeft_congr_eq rfl rfl (heq_of_eq hl)).trans <|
        (heq_whiskerLeft_congr_eq rfl hL (heq_congr_eq _ _)).trans
          ((τ.heq_naturality WalkingParallelPairHom.left).symm.trans
            (heq_whiskerRight_id (τ.hom .zero)))
    | one =>
      exact (heq_whiskerLeft_congr_eq hcEq1 rfl HEq.rfl).trans <|
        (heq_of_eq hl).trans (heq_congr_eq _ _)
  · have hcEq1' : ((Cocone.functoriality K G).obj
        (HasCoequalizersOfHasPushoutsAndBinaryCoproducts.coequalizerCocone K)).ι.app
          WalkingParallelPair.one = G.map inl := hcEq1
    have hl' : Θ.whiskerLeft (G.map inl) lam' = φ := eq_of_heq <|
      (heq_whiskerLeft_congr_eq hcEq1'.symm rfl HEq.rfl).trans <|
        (hlam' .one).trans (heq_congr_eq _ _).symm
    have hr' : Θ.whiskerLeft (G.map inr) lam' = ψ := eq_of_heq <|
      (heq_whiskerLeft_congr_eq (by rw [← hinl_inr, ← hcEq1']) rfl HEq.rfl).trans <|
        (hlam' .one).trans (heq_congr_eq _ _).symm
    exact huniq lam' ⟨hl', hr'⟩

private lemma isStrongColimit_finite_base [HasInitial C] [HasPushouts C] [HasFiniteColimits C]
    (hInit : IsStrongColimit Θ (G.mapCocone (colimit.cocone (Functor.empty.{0} C))))
    (hPush : ∀ ⦃Z X Y : C⦄ (f : Z ⟶ X) (g : Z ⟶ Y),
      IsStrongColimit Θ (G.mapCocone (PushoutCocone.mk
        (pushout.inl f g) (pushout.inr f g) (pushout.condition))))
    (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ C) :
    IsStrongColimit Θ (G.mapCocone (colimit.cocone K)) := by
  have : PreservesColimitsOfShape (Discrete.{0} PEmpty) G :=
    ⟨fun {_} ↦ ⟨fun hc ↦ (isStrongColimit_empty_of_hasInitial Θ G hInit _ hc).1⟩⟩
  have : PreservesColimitsOfShape WalkingSpan G :=
    preservesColimitsOfShape_walkingCospan_of_forall_isPushout fun X Y Z f g _ ↦
      ⟨_, _, _, IsPushout.of_hasPushout f g,
        (isStrongPushout_of_isStrongColimit_mapCocone Θ G (hPush f g)).1⟩
  have : PreservesFiniteColimits G :=
    preservesFiniteColimits_of_preservesInitial_and_pushouts G
  let P := ∐ K.obj
  let Q := ∐ fun f : Σ p : J × J, p.1 ⟶ p.2 ↦ K.obj f.1.1
  let c₂ : Cofan K.obj := colimit.cocone (Discrete.functor K.obj)
  let c₁ : Cofan fun f : Σ p : J × J, p.1 ⟶ p.2 ↦ K.obj f.1.1 :=
    colimit.cocone (Discrete.functor fun f : Σ p : J × J, p.1 ⟶ p.2 ↦ K.obj f.1.1)
  let s : Q ⟶ P := Sigma.desc fun f ↦ K.map f.2 ≫ Sigma.ι K.obj f.1.2
  let t : Q ⟶ P := Sigma.desc fun f ↦ Sigma.ι K.obj f.1.1
  have hs_fac : ∀ f : Σ p : J × J, p.1 ⟶ p.2,
      c₁.ι.app ⟨f⟩ ≫ s = K.map f.2 ≫ c₂.ι.app ⟨f.1.2⟩ := fun f ↦ by simp [c₁, c₂, s]
  have ht_fac : ∀ f : Σ p : J × J, p.1 ⟶ p.2,
      c₁.ι.app ⟨f⟩ ≫ t = c₂.ι.app ⟨f.1.1⟩ := fun f ↦ by simp [c₁, c₂, t]
  let cf := Cofork.ofπ (coequalizer.π s t) (coequalizer.condition s t)
  let cBuild := HasColimitOfHasCoproductsOfHasCoequalizers.buildColimit s t hs_fac ht_fac cf
  have hcBuild : IsColimit cBuild :=
    HasColimitOfHasCoproductsOfHasCoequalizers.buildIsColimit s t hs_fac ht_fac
      (colimit.isColimit _) (colimit.isColimit _) (coequalizerIsCoequalizer s t)
  refine IsStrongColimit.of_isoCocone ((Cocone.functoriality _ G).mapIso
    (hcBuild.uniqueUpToIso (colimit.isColimit K))) ?_
  have hs1 : IsStrongColimit Θ (G.mapCocone c₁) :=
    isStrongColimit_cofan_of_finite Θ G hInit hPush _ _
  have hs2 : IsStrongColimit Θ (G.mapCocone c₂) :=
    isStrongColimit_cofan_of_finite Θ G hInit hPush _ _
  have hsEq : IsStrongColimit Θ (G.mapCocone cf) :=
    IsStrongColimit.of_isoCocone
      ((Cocone.functoriality _ G).mapIso
        ((colimit.isColimit (parallelPair s t)).uniqueUpToIso (coequalizerIsCoequalizer s t)))
      (@isStrongColimit_coequalizer _ _ _ _ Θ G _
        (hasBinaryCoproducts_of_hasInitial_and_pushouts C) _ hInit hPush (parallelPair s t) _)
  refine ⟨⟨isColimitOfPreserves G hcBuild⟩, fun W τ h ht ↦ ?_⟩
  change G.obj (coequalizer s t) ⟶ W at h
  let τ₂ : NaturalNullhomotopy Θ (Discrete.functor K.obj ⋙ G) ((Functor.const _).obj W) :=
    NaturalNullhomotopy.ofDiscrete Θ (fun j ↦ τ.toNatTrans.app j) (fun j ↦ τ.hom j)
  have ht₂ : ∀ d : Discrete J,
      (G.mapCocone c₂).ι.app d ≫ (G.map (coequalizer.π s t) ≫ h) =
        τ₂.toNatTrans.app d := fun ⟨j⟩ ↦ by
    have hj := ht j
    change G.map (c₂.ι.app ⟨j⟩ ≫ coequalizer.π s t) ≫ h = τ.toNatTrans.app j at hj
    rw [G.map_comp, Category.assoc] at hj
    simpa [c₂, τ₂] using hj
  obtain ⟨ψ₂, hψ₂, huniq₂⟩ := hs2.2 W τ₂ (G.map (coequalizer.π s t) ≫ h) ht₂
  have hsEq_comm : Θ.whiskerLeft (G.map s) ψ₂ =
      Θ.congr (by
          rw [← Category.assoc, ← Category.assoc, ← G.map_comp, ← G.map_comp,
            coequalizer.condition])
        (Θ.whiskerLeft (G.map t) ψ₂) := by
    refine hs1.hom_ext_nullhomotopy fun ⟨f⟩ ↦ ?_
    apply eq_of_heq
    have hfl : (G.mapCocone c₁).ι.app ⟨f⟩ ≫ G.map s =
        G.map (K.map f.2) ≫ (G.mapCocone c₂).ι.app ⟨f.1.2⟩ := by
      change G.map (c₁.ι.app ⟨f⟩) ≫ G.map s = G.map (K.map f.2) ≫ G.map (c₂.ι.app ⟨f.1.2⟩)
      rw [← G.map_comp, hs_fac f, G.map_comp]
    have hfr : (G.mapCocone c₁).ι.app ⟨f⟩ ≫ G.map t = (G.mapCocone c₂).ι.app ⟨f.1.1⟩ := by
      change G.map (c₁.ι.app ⟨f⟩) ≫ G.map t = G.map (c₂.ι.app ⟨f.1.1⟩)
      rw [← G.map_comp, ht_fac f]
    exact (heq_whiskerLeft_comp _ _ _).symm.trans <|
      (heq_whiskerLeft_congr_eq hfl rfl HEq.rfl).trans <| (heq_whiskerLeft_comp _ _ _).trans <|
      (heq_whiskerLeft_congr_eq rfl (ht₂ ⟨f.1.2⟩) (hψ₂ ⟨f.1.2⟩)).trans <|
      (τ.heq_naturality f.2).symm.trans <| (heq_whiskerRight_id _).trans <|
      (hψ₂ ⟨f.1.1⟩).symm.trans <| (heq_whiskerLeft_congr_eq hfr.symm rfl HEq.rfl).trans <|
      (heq_whiskerLeft_comp _ _ _).trans
        (heq_whiskerLeft_congr_eq rfl
          (by rw [← Category.assoc, ← Category.assoc, ← G.map_comp, ← G.map_comp,
            coequalizer.condition])
          (heq_congr_eq _ _).symm)
  let τ₃ : NaturalNullhomotopy Θ (parallelPair s t ⋙ G) ((Functor.const _).obj W) :=
    { toNatTrans :=
        { app
            | WalkingParallelPair.zero => G.map s ≫ G.map (coequalizer.π s t) ≫ h
            | WalkingParallelPair.one => G.map (coequalizer.π s t) ≫ h
          naturality {x y} u := by
            cases u with
            | id _ => simp
            | left => simp
            | right =>
              simp only [Functor.comp_obj, parallelPair_obj_zero, Functor.comp_map,
                parallelPair_map_right, Functor.const_obj_obj, Functor.const_obj_map,
                Category.comp_id]
              rw [← Category.assoc, ← Category.assoc, ← G.map_comp, ← G.map_comp,
                coequalizer.condition] }
      hom
        | WalkingParallelPair.zero => Θ.whiskerLeft (G.map s) ψ₂
        | WalkingParallelPair.one => ψ₂
      naturality_hom {x y} u := by
        apply eq_of_heq
        refine ((heq_congr_eq _ _).trans ?_).symm
        cases u with
        | id _ =>
          dsimp
          exact (heq_whiskerLeft_congr_eq (G.map_id _) rfl HEq.rfl).trans <|
            (heq_whiskerLeft_id _).trans (heq_whiskerRight_id _).symm
        | left => dsimp; exact (heq_whiskerRight_id (Θ.whiskerLeft (G.map s) ψ₂)).symm
        | right =>
          dsimp
          exact (heq_congr_eq _ _).symm.trans <|
            (heq_of_eq hsEq_comm.symm).trans
              (heq_whiskerRight_id (Θ.whiskerLeft (G.map s) ψ₂)).symm }
  have ht₃ : ∀ d : WalkingParallelPair, (G.mapCocone cf).ι.app d ≫ h = τ₃.toNatTrans.app d
    | .zero => by dsimp [cf, τ₃]; rw [G.map_comp, Category.assoc]
    | .one => by simp [cf, τ₃]
  obtain ⟨ψ, hψ, huniq⟩ := hsEq.2 W τ₃ h ht₃
  refine ⟨ψ, fun j ↦ ?_, fun ψ' hψ' ↦ ?_⟩
  · have h1 := hψ .one
    dsimp [cf, τ₃] at h1
    have hcBuild_eq : (G.mapCocone cBuild).ι.app j =
        (G.mapCocone c₂).ι.app ⟨j⟩ ≫ (G.mapCocone cf).ι.app WalkingParallelPair.one := by
      change G.map (c₂.ι.app ⟨j⟩ ≫ coequalizer.π s t) =
        G.map (c₂.ι.app ⟨j⟩) ≫ G.map (coequalizer.π s t)
      rw [G.map_comp]
    exact (heq_whiskerLeft_congr_eq hcBuild_eq rfl HEq.rfl).trans <|
      (heq_whiskerLeft_comp _ _ _).trans <|
      (heq_whiskerLeft_congr_eq rfl rfl h1).trans (hψ₂ ⟨j⟩)
  · have hpi : Θ.whiskerLeft (G.map (coequalizer.π s t)) ψ' = ψ₂ := by
      refine huniq₂ (Θ.whiskerLeft (G.map (coequalizer.π s t)) ψ') fun ⟨j⟩ ↦ ?_
      have hcBuild_eq : (G.mapCocone c₂).ι.app ⟨j⟩ ≫ G.map (coequalizer.π s t) =
          (G.mapCocone cBuild).ι.app j := by
        change G.map (c₂.ι.app ⟨j⟩) ≫ G.map (coequalizer.π s t) =
          G.map (c₂.ι.app ⟨j⟩ ≫ coequalizer.π s t)
        rw [← G.map_comp]
      exact (heq_whiskerLeft_comp _ _ _).symm.trans <|
        (heq_whiskerLeft_congr_eq hcBuild_eq rfl HEq.rfl).trans (hψ' j)
    refine huniq ψ' fun d ↦ ?_
    cases d with
    | zero =>
      have hcf0 : (G.mapCocone cf).ι.app WalkingParallelPair.zero =
          G.map s ≫ G.map (coequalizer.π s t) := by dsimp [cf]; rw [G.map_comp]
      exact (heq_whiskerLeft_congr_eq hcf0 rfl HEq.rfl).trans <|
        (heq_whiskerLeft_comp _ _ _).trans (heq_whiskerLeft_congr_eq rfl rfl (heq_of_eq hpi))
    | one => simpa [cf, τ₃] using heq_of_eq hpi

/-- If `C` has an initial object and pushouts, and `G : C ⥤ B` sends the initial object and every
pushout in `C` to `Θ`-strong colimits in `B`, then for every finite category `J : Type w` and every
colimit cocone `c` of `K : J ⥤ C`, `G.mapCocone c` is `Θ`-strong in `B`. -/
theorem isStrongColimit_mapCocone_of_initial_pushout
    [HasInitial C] [HasPushouts C]
    (hInit : IsStrongColimit Θ (G.mapCocone (colimit.cocone (Functor.empty.{0} C))))
    (hPush : ∀ ⦃Z X Y : C⦄ (f : Z ⟶ X) (g : Z ⟶ Y),
      IsStrongColimit Θ (G.mapCocone (PushoutCocone.mk
        (pushout.inl f g) (pushout.inr f g) (pushout.condition))))
    {J : Type w} [SmallCategory J] [FinCategory J] (K : J ⥤ C)
    {c : Cocone K} (hc : IsColimit c) :
    IsStrongColimit Θ (G.mapCocone c) := by
  have : HasFiniteColimits C := hasFiniteColimits_of_hasInitial_and_pushouts
  let e : FinCategory.AsType J ≌ J := FinCategory.equivAsType J
  let hsBase := isStrongColimit_finite_base Θ G hInit hPush
    (FinCategory.AsType J) (e.functor ⋙ K)
  let eCoc : (G.mapCocone c).whisker e.functor ≅
      G.mapCocone (colimit.cocone (e.functor ⋙ K)) :=
    (Cocone.functoriality _ G).mapIso
      ((hc.whiskerEquivalence e).uniqueUpToIso (colimit.isColimit (e.functor ⋙ K)))
  exact IsStrongColimit.of_equiv e (IsStrongColimit.of_isoCocone eCoc.symm hsBase)

/-- Convenience wrapper for `isStrongColimit_mapCocone_of_initial_pushout` assuming
`[PreservesColimitsOfShape (Discrete.{0} PEmpty) G]`, `IsStrongInitial Θ` on `G.obj (⊥_ C)`, and
`Θ.IsStrongPushout` on images of pushouts. -/
theorem isStrongColimit_mapCocone_of_preserves_initial_pushout
    [HasInitial C] [HasPushouts C]
    [PreservesColimitsOfShape (Discrete.{0} PEmpty) G]
    (hInit : IsStrongInitial Θ (isColimitOfHasInitialOfPreservesColimit G))
    (hPush : ∀ ⦃Z X Y : C⦄ (f : Z ⟶ X) (g : Z ⟶ Y),
      Θ.IsStrongPushout (G.map f) (G.map g)
        (G.map (pushout.inl f g)) (G.map (pushout.inr f g)))
    {J : Type w} [SmallCategory J] [FinCategory J] (K : J ⥤ C)
    {c : Cocone K} (hc : IsColimit c) :
    IsStrongColimit Θ (G.mapCocone c) := by
  have hInitCoc : IsStrongColimit Θ (G.mapCocone (colimit.cocone (Functor.empty.{0} C))) :=
    isStrongColimit_of_isInitial Θ
      ((isColimitEquivIsInitialOfIsEmpty B _).symm (isColimitOfHasInitialOfPreservesColimit G))
      ((isStrongInitial_iff_of_iso
        (isColimitOfHasInitialOfPreservesColimit G) _ (Iso.refl _)).1 hInit)
  have hPushCoc : ∀ ⦃Z X Y : C⦄ (f : Z ⟶ X) (g : Z ⟶ Y),
      IsStrongColimit Θ (G.mapCocone (PushoutCocone.mk
        (pushout.inl f g) (pushout.inr f g) (pushout.condition))) :=
    fun _ _ _ f g ↦ isStrongColimit_mapCocone_of_isStrongPushout Θ G (hPush f g)
  exact isStrongColimit_mapCocone_of_initial_pushout Θ G hInitCoc hPushCoc K hc

end TransferFromInitialAndPushouts

end FiniteColimitTransfer

/-! ## Strong finite colimits in `(A, Θ_∅)` and `(Arrow A, Θ_Δ)` -/

section PropEnrLimArrInitial

universe w v u

variable {A : Type u} [Category.{v} A]

/-- In `(A, ofIsInitial hI)`, the initial object `I` is `Θ_∅`-strong. -/
theorem isStrongInitial_ofIsInitial {I : A} (hI : IsInitial I) :
    IsStrongInitial (ofIsInitial hI) hI := fun _ ↦
  ⟨⟨⟨𝟙 I, hI.hom_ext _ _⟩⟩, ⟨fun φ ψ ↦ Subtype.ext (hI.hom_ext φ.1 ψ.1)⟩⟩

/-- In `(A, ofIsInitial hI)`, every pushout square is `Θ_∅`-strong. -/
theorem isStrongPushout_ofIsInitial {I : A} (hI : IsInitial I) {Z X Y P : A}
    {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P} (hp : IsPushout f g inl inr) :
    (ofIsInitial hI).IsStrongPushout f g inl inr := by
  refine ⟨hp, fun W h φ ψ hcompat ↦ ?_⟩
  have h1 := ((ofIsInitial hI).congr_eq_iff_heq (by rw [← Category.assoc, hp.w, Category.assoc])).2
    hcompat
  have hcomp : f ≫ φ.1 = g ≫ ψ.1 := by simpa using congrArg Subtype.val h1
  refine ⟨⟨hp.desc φ.1 ψ.1 hcomp, hp.hom_ext
      (by rw [← Category.assoc, hp.inl_desc, φ.2])
      (by rw [← Category.assoc, hp.inr_desc, ψ.2])⟩,
    ⟨Subtype.ext (by simp), Subtype.ext (by simp)⟩,
    fun lam ⟨hl, hr⟩ ↦ Subtype.ext (hp.hom_ext
      (by simpa using congrArg Subtype.val hl)
      (by simpa using congrArg Subtype.val hr))⟩

/-- In `(A, ofInitial A)`, every finite colimit cocone is `Θ_∅`-strong. -/
theorem isStrongColimit_ofInitial [HasFiniteColimits A] {J : Type w} [SmallCategory J]
    [FinCategory J] (K : J ⥤ A) {c : Cocone K} (hc : IsColimit c) :
    IsStrongColimit (ofInitial A) c := by
  refine IsStrongColimit.of_natIso K.rightUnitor
    (Cocone.ext (Iso.refl _) (fun d ↦ by dsimp; simp)) ?_
  exact isStrongColimit_mapCocone_of_preserves_initial_pushout
    (ofInitial A) (𝟭 A)
    ((isStrongInitial_iff_of_iso initialIsInitial
      (isColimitOfHasInitialOfPreservesColimit (𝟭 A)) (Iso.refl _)).1
      (isStrongInitial_ofIsInitial initialIsInitial))
    (fun _ _ _ f g ↦ isStrongPushout_ofIsInitial initialIsInitial
      (IsPushout.of_hasPushout f g)) K hc

end PropEnrLimArrInitial

section PropEnrLimArrArrow

universe w v u

variable {A : Type u} [Category.{v} A]

/-- If `A` has finite colimits, then `Arrow A` has finite colimits (computed levelwise). -/
theorem hasFiniteColimits_arrow [HasFiniteColimits A] : HasFiniteColimits (Arrow A) :=
  inferInstance

/-- In `(Arrow A, Arrow.nullhomotopyStructure A)`, any initial object is `Θ_Δ`-strong. -/
theorem isStrongInitial_arrow [HasInitial A] {I : Arrow A} (hI : IsInitial I) :
    IsStrongInitial (Arrow.nullhomotopyStructure A) hI := by
  have hI0 : IsInitial (Arrow.mk (𝟙 (⊥_ A))) :=
    IsInitial.ofUniqueHom
      (fun y ↦ Arrow.homMk (initial.to y.left) (initial.to y.right) (initial.hom_ext _ _))
      (fun y m ↦ Arrow.hom_ext _ _ (initial.hom_ext _ _) (initial.hom_ext _ _))
  let e : I ≅ Arrow.mk (𝟙 (⊥_ A)) := hI.uniqueUpToIso hI0
  have hIL : IsInitial I.left := initialIsInitial.ofIso (Arrow.leftFunc.mapIso e).symm
  have hIR : IsInitial I.right := initialIsInitial.ofIso (Arrow.rightFunc.mapIso e).symm
  intro X
  exact ⟨⟨⟨hIR.to X.left, ⟨hIL.hom_ext _ _, hIR.hom_ext _ _⟩⟩⟩,
    ⟨fun φ ψ ↦ Subtype.ext (hIR.hom_ext φ.1 ψ.1)⟩⟩

/-- In `(Arrow A, Arrow.nullhomotopyStructure A)`, every pushout square is `Θ_Δ`-strong. -/
theorem isStrongPushout_arrow [HasPushouts A] {Z X Y P : Arrow A}
    {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P} (hp : IsPushout f g inl inr) :
    (Arrow.nullhomotopyStructure A).IsStrongPushout f g inl inr := by
  have hpL : IsPushout f.left g.left inl.left inr.left := hp.map Arrow.leftFunc
  have hpR : IsPushout f.right g.right inl.right inr.right := hp.map Arrow.rightFunc
  refine ⟨hp, fun W h φ ψ hcompat ↦ ?_⟩
  have h1 := ((Arrow.nullhomotopyStructure A).congr_eq_iff_heq
    (by rw [← Category.assoc, hp.w, Category.assoc])).2 hcompat
  have hcomp : f.right ≫ φ.1 = g.right ≫ ψ.1 := by simpa using congrArg Subtype.val h1
  let d : P.right ⟶ W.left := hpR.desc φ.1 ψ.1 hcomp
  refine ⟨⟨d, ⟨hpL.hom_ext
      (by
        calc
          inl.left ≫ P.hom ≫ d = (inl.left ≫ P.hom) ≫ d := (Category.assoc _ _ _).symm
          _ = X.hom ≫ inl.right ≫ d := by rw [inl.w, Category.assoc]
          _ = inl.left ≫ h.left := by rw [hpR.inl_desc, φ.2.1]; simp)
      (by
        calc
          inr.left ≫ P.hom ≫ d = (inr.left ≫ P.hom) ≫ d := (Category.assoc _ _ _).symm
          _ = Y.hom ≫ inr.right ≫ d := by rw [inr.w, Category.assoc]
          _ = inr.left ≫ h.left := by rw [hpR.inr_desc, ψ.2.1]; simp),
      hpR.hom_ext
      (by rw [← Category.assoc, hpR.inl_desc, φ.2.2]; simp)
      (by rw [← Category.assoc, hpR.inr_desc, ψ.2.2]; simp)⟩⟩,
    ⟨Subtype.ext (by simp [d]), Subtype.ext (by simp [d])⟩,
    fun lam ⟨hl, hr⟩ ↦ Subtype.ext (hpR.hom_ext
      (by simpa [d] using congrArg Subtype.val hl)
      (by simpa [d] using congrArg Subtype.val hr))⟩

/-- In `(Arrow A, Arrow.nullhomotopyStructure A)`, every finite colimit cocone is `Θ_Δ`-strong. -/
theorem isStrongColimit_arrow [HasFiniteColimits A] {J : Type w} [SmallCategory J]
    [FinCategory J] (K : J ⥤ Arrow A) {c : Cocone K} (hc : IsColimit c) :
    IsStrongColimit (Arrow.nullhomotopyStructure A) c := by
  refine IsStrongColimit.of_natIso K.rightUnitor
    (Cocone.ext (Iso.refl _) (fun d ↦ by dsimp; simp)) ?_
  exact isStrongColimit_mapCocone_of_preserves_initial_pushout
    (Arrow.nullhomotopyStructure A) (𝟭 (Arrow A))
    ((isStrongInitial_iff_of_iso initialIsInitial
      (isColimitOfHasInitialOfPreservesColimit (𝟭 (Arrow A))) (Iso.refl _)).1
      (isStrongInitial_arrow initialIsInitial))
    (fun _ _ _ f g ↦ isStrongPushout_arrow (IsPushout.of_hasPushout f g)) K hc

/-- `gammaFunctor A` preserves finite colimits whenever `A` has finite colimits. -/
noncomputable instance instPreservesFiniteColimitsGammaFunctor (A : Type u) [Category.{v} A]
    [HasFiniteColimits A] : PreservesFiniteColimits (gammaFunctor A) := by
  have : PreservesColimitsOfShape (Discrete.{0} PEmpty) (gammaFunctor A) := by
    refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
    let hIc := (isColimitEquivIsInitialOfIsEmpty A c) hc
    have hI : IsInitial ((gammaFunctor A).mapCocone c).pt :=
      IsInitial.ofUniqueHom
        (fun y ↦ Arrow.homMk (initial.to y.left) (hIc.to y.right) (initial.hom_ext _ _))
        (fun y m ↦ Arrow.hom_ext _ _ (initial.hom_ext _ _) (hIc.hom_ext _ _))
    exact ⟨(isColimitEquivIsInitialOfIsEmpty (Arrow A) ((gammaFunctor A).mapCocone c)).symm hI⟩
  have : PreservesColimitsOfShape WalkingSpan (gammaFunctor A) := by
    refine preservesColimitsOfShape_walkingCospan_of_forall_isPushout fun X Y Z f g _ ↦ ?_
    have hp := IsPushout.of_hasPushout f g
    refine ⟨_, _, _, hp, IsPushout.of_isColimit' ((gammaFunctor A).map_commSq hp.toCommSq) ?_⟩
    exact PushoutCocone.IsColimit.mk _
      (fun s ↦ Arrow.homMk (initial.to s.pt.left)
        (hp.desc s.inl.right s.inr.right (congrArg Arrow.Hom.right s.condition))
        (initial.hom_ext _ _))
      (fun s ↦ Arrow.hom_ext _ _ (initial.hom_ext _ _) (hp.inl_desc _ _ _))
      (fun s ↦ Arrow.hom_ext _ _ (initial.hom_ext _ _) (hp.inr_desc _ _ _))
      (fun s m hm₁ hm₂ ↦ Arrow.hom_ext _ _ (initial.hom_ext _ _)
        (hp.hom_ext
          ((by simpa using congrArg Arrow.Hom.right hm₁ :
            pushout.inl f g ≫ m.right = s.inl.right).trans (hp.inl_desc _ _ _).symm)
          ((by simpa using congrArg Arrow.Hom.right hm₂ :
            pushout.inr f g ≫ m.right = s.inr.right).trans (hp.inr_desc _ _ _).symm)))
  exact preservesFiniteColimits_of_preservesInitial_and_pushouts (gammaFunctor A)
end PropEnrLimArrArrow

/-! ## Non-vacuity witness -/

section Witnesses

/-- Concrete non-trivial witness on `Type`: pushout cocones in `Type` are `Θ_∅`-strong and
`gammaFunctor Type` presents non-trivial morphisms as strong `Θ_Δ`-cokernels in `Arrow Type`. -/
theorem exists_nontrivial_strong_colimit_type :
    let f : (PUnit : Type) ⟶ Bool := TypeCat.ofHom (fun _ ↦ false)
    let g : (PUnit : Type) ⟶ Bool := TypeCat.ofHom (fun _ ↦ true)
    Nontrivial Type ∧
      (ofInitial Type).IsStrongPushout f g (pushout.inl f g) (pushout.inr f g) ∧
      (Arrow.nullhomotopyStructure Type).IsStrongHomotopyCokernel
        ((gammaFunctor Type).map (TypeCat.ofHom (Bool.not)))
        (gammaCokernelLeg Type (TypeCat.ofHom Bool.not))
        (gammaCokernelNullhomotopy Type (TypeCat.ofHom Bool.not)) :=
  let f : (PUnit : Type) ⟶ Bool := TypeCat.ofHom (fun _ ↦ false)
  let g : (PUnit : Type) ⟶ Bool := TypeCat.ofHom (fun _ ↦ true)
  ⟨⟨⟨PUnit, Bool, fun h ↦ by
      have hs : Subsingleton Bool := h ▸ (inferInstance : Subsingleton PUnit)
      exact Bool.false_ne_true (hs.elim false true)⟩⟩,
   isStrongPushout_ofIsInitial initialIsInitial (IsPushout.of_hasPushout f g),
   isStrongHomotopyCokernel_gamma Type (TypeCat.ofHom Bool.not)⟩
end Witnesses
end Papers.arxiv_2310_00279
