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

public import Papers.arxiv_2310_00279.ArrowExtensionDual
public import Papers.arxiv_2310_00279.Denormalization

/-!
# Denormalization Universal Extension Bridge

This module formalizes the denormalization extension bridge from Section 5
of *Completion under strong homotopy cokernels* (Enrico M. Vitale, `arXiv:2310.00279`) under
standard Lean axioms:

- general preservation of homotopy cokernels, homotopy kernels, `Θ`-strong colimits, and `Θ`-strong
  limits under 2-equivalences in `NullhomotopyCat`;
- the denormalization extension bridge showing that in an additive category with kernels and a zero
  object, the universal extensions $\widehat{\Gamma'}$ and $\widetilde{\Lambda'}$ both agree up to
  canonical isomorphism in `NullhomotopyCat` with the denormalization functor $\mathcal{D}$
  (`arrowExtGammaPrimeIsoDenormalization`, `arrowExtDualLambdaPrimeIsoDenormalization`,
  `arrowExtGammaPrimeIsoArrowExtDualLambdaPrime`), together with the strong finite colimit and
  limit properties for $\Gamma'$, $\Lambda'$, and $\mathcal{D}$.

## Main declarations

- `Papers.arxiv_2310_00279.preservesHomotopyCokernels_of_equivalence`,
  `preservesHomotopyKernels_of_equivalence`, `isStrongColimit_mapCocone_of_equivalence`,
  `isStrongLimit_mapCone_of_equivalence`
- `Papers.arxiv_2310_00279.denormalization_preservesHomotopyCokernels`,
  `denormalization_preservesHomotopyKernels`, `exists_strongHomotopyCokernel_gammaPrime`,
  `exists_strongHomotopyKernel_lambdaPrime`, `arrowExtGammaPrimeIsoDenormalization`,
  `arrowExtDualLambdaPrimeIsoDenormalization`, `arrowExtGammaPrimeIsoArrowExtDualLambdaPrime`,
  `gammaPrime_isStrongColimit`, `lambdaPrime_isStrongLimit`,
  `denormalization_sendsHomotopyCokernelsToStrong`, `denormalization_sendsHomotopyKernelsToStrong`

## Source correspondence

Corresponds to `main.tex` (`\label{SecDenorm}`, `arXiv:2310.00279`):
- `\label{TextCof=Nof}` -> `denormalization_preservesHomotopyCokernels`,
  `denormalization_preservesHomotopyKernels`, `arrowExtGammaPrimeIsoDenormalization`,
  `arrowExtDualLambdaPrimeIsoDenormalization`, `arrowExtGammaPrimeIsoArrowExtDualLambdaPrime`,
  `gammaPrime_isStrongColimit`, `lambdaPrime_isStrongLimit`,
  `denormalization_sendsHomotopyCokernelsToStrong`, `denormalization_sendsHomotopyKernelsToStrong`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00279

open CategoryTheory CategoryTheory.Limits ZeroObject PaperLib.CategoryTheory

/-! ## Preservation of homotopy (co)kernels and strong (co)limits under 2-equivalences -/

section EquivalencePreservation

universe w' w w₁ w₂ v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
variable {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}

private def functorCompIdIso {F : NullhomotopyFunctor Θ₁ Θ₂} {G : NullhomotopyFunctor Θ₂ Θ₁}
    (η : F.comp G ≅ NullhomotopyFunctor.id Θ₁) :
    F.toFunctor ⋙ G.toFunctor ≅ 𝟭 A where
  hom := η.hom.toNatTrans
  inv := η.inv.toNatTrans
  hom_inv_id := congrArg NullhomotopyNatTrans.toNatTrans η.hom_inv_id
  inv_hom_id := congrArg NullhomotopyNatTrans.toNatTrans η.inv_hom_id

private lemma heq_mapNullhomotopy_of_heq_local {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    {Θa : NullhomotopyStructure C₁} {Θb : NullhomotopyStructure C₂}
    (M : NullhomotopyFunctor Θa Θb) {X Y : C₁} {g₁ g₂ : X ⟶ Y}
    {φ₁ : Θa.hom g₁} {φ₂ : Θa.hom g₂} (hg : g₁ = g₂) (hφ : HEq φ₁ φ₂) :
    HEq (M.mapNullhomotopy φ₁) (M.mapNullhomotopy φ₂) := by
  subst hg; cases hφ; rfl

private lemma functor_isEquivalence_of_nullhomotopyEquiv
    (F : NullhomotopyFunctor Θ₁ Θ₂) (G : NullhomotopyFunctor Θ₂ Θ₁)
    (η : F.comp G ≅ NullhomotopyFunctor.id Θ₁)
    (ε : G.comp F ≅ NullhomotopyFunctor.id Θ₂) :
    F.toFunctor.IsEquivalence :=
  Functor.IsEquivalence.mk' G.toFunctor (functorCompIdIso η).symm (functorCompIdIso ε)

private lemma mapNullhomotopy_injective_of_leftInv
    (F : NullhomotopyFunctor Θ₁ Θ₂) (G : NullhomotopyFunctor Θ₂ Θ₁)
    (η : F.comp G ≅ NullhomotopyFunctor.id Θ₁) {X Y : A} (g : X ⟶ Y) :
    Function.Injective (fun φ : Θ₁.hom g ↦ F.mapNullhomotopy φ) := by
  intro φ₁ φ₂ h
  let eη := functorCompIdIso η
  have hG : (F.comp G).mapNullhomotopy φ₁ = (F.comp G).mapNullhomotopy φ₂ :=
    congrArg G.mapNullhomotopy h
  have h1 := η.hom.naturality_nullhomotopy φ₁
  have h2 := η.hom.naturality_nullhomotopy φ₂
  rw [hG] at h1
  simp only [NullhomotopyFunctor.id_mapNullhomotopy] at h1 h2
  have hL : Θ₁.whiskerLeft (eη.hom.app X) φ₁ = Θ₁.whiskerLeft (eη.hom.app X) φ₂ :=
    h1.trans h2.symm
  have hinv : eη.inv.app X ≫ eη.hom.app X = 𝟙 X := eη.inv_hom_id_app X
  have hc1 := whiskerLeft_iso_cancel hinv φ₁
  have hc2 := whiskerLeft_iso_cancel hinv φ₂
  have hmid : HEq (Θ₁.whiskerLeft (eη.inv.app X) (Θ₁.whiskerLeft (eη.hom.app X) φ₁))
      (Θ₁.whiskerLeft (eη.inv.app X) (Θ₁.whiskerLeft (eη.hom.app X) φ₂)) := by
    rw [hL]
  exact eq_of_heq (hc1.symm.trans (hmid.trans hc2))

private lemma mapNullhomotopy_bijective_of_equivalence
    (F : NullhomotopyFunctor Θ₁ Θ₂) (G : NullhomotopyFunctor Θ₂ Θ₁)
    (η : F.comp G ≅ NullhomotopyFunctor.id Θ₁)
    (ε : G.comp F ≅ NullhomotopyFunctor.id Θ₂) {X Y : A} (g : X ⟶ Y) :
    Function.Bijective (fun φ : Θ₁.hom g ↦ F.mapNullhomotopy φ) := by
  refine ⟨mapNullhomotopy_injective_of_leftInv F G η g, fun ψ ↦ ?_⟩
  let eη := functorCompIdIso η
  have hcomm : eη.inv.app X ≫ G.toFunctor.map (F.toFunctor.map g) ≫ eη.hom.app Y = g := by
    have hnat := eη.hom.naturality g
    dsimp at hnat
    rw [hnat, ← Category.assoc, eη.inv_hom_id_app X]
    exact Category.id_comp g
  let φ : Θ₁.hom g :=
    Θ₁.congr hcomm (Θ₁.whisker (eη.inv.app X) (G.mapNullhomotopy ψ) (eη.hom.app Y))
  refine ⟨φ, mapNullhomotopy_injective_of_leftInv G F ε (F.toFunctor.map g) ?_⟩
  have hnat : HEq (Θ₁.whiskerLeft (eη.hom.app X) φ)
      (Θ₁.whiskerRight ((F.comp G).mapNullhomotopy φ) (eη.hom.app Y)) := by
    have h0 := η.hom.naturality_nullhomotopy φ
    simp only [NullhomotopyFunctor.id_mapNullhomotopy] at h0
    change Θ₁.whiskerLeft (eη.hom.app X) φ =
      Θ₁.congr _ (Θ₁.whiskerRight ((F.comp G).mapNullhomotopy φ) (eη.hom.app Y)) at h0
    rw [h0]
    exact heq_congr_eq _ _
  have hL : HEq (Θ₁.whiskerLeft (eη.hom.app X) φ)
      (Θ₁.whiskerRight (G.mapNullhomotopy ψ) (eη.hom.app Y)) := by
    refine (heq_whiskerLeft_congr_eq rfl hcomm.symm (heq_congr_eq _ _)).trans ?_
    rw [Θ₁.whisker_eq_whiskerLeft_whiskerRight]
    refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
    refine (heq_whiskerLeft_congr_eq (eη.hom_inv_id_app X) rfl HEq.rfl).trans ?_
    exact heq_whiskerLeft_id _
  have hEqR : HEq (Θ₁.whiskerRight ((F.comp G).mapNullhomotopy φ) (eη.hom.app Y))
      (Θ₁.whiskerRight (G.mapNullhomotopy ψ) (eη.hom.app Y)) := hnat.symm.trans hL
  have hcancel1 := whiskerRight_iso_cancel ((F.comp G).mapNullhomotopy φ) (eη.hom_inv_id_app Y)
  have hcancel2 := whiskerRight_iso_cancel (G.mapNullhomotopy ψ) (eη.hom_inv_id_app Y)
  exact eq_of_heq (hcancel1.symm.trans <|
    (heq_whiskerRight_congr_eq rfl hEqR rfl).trans hcancel2)

/-- Any `NullhomotopyFunctor` admitting a quasi-inverse in `NullhomotopyCat` preserves homotopy
cokernels. -/
theorem preservesHomotopyCokernels_of_equivalence
    (F : NullhomotopyFunctor Θ₁ Θ₂) (G : NullhomotopyFunctor Θ₂ Θ₁)
    (η : F.comp G ≅ NullhomotopyFunctor.id Θ₁)
    (ε : G.comp F ≅ NullhomotopyFunctor.id Θ₂) :
    PreservesHomotopyCokernels F := by
  have : F.toFunctor.IsEquivalence := functor_isEquivalence_of_nullhomotopyEquiv F G η ε
  let eε := functorCompIdIso ε
  let hbij := fun {X Y : A} (g : X ⟶ Y) ↦ mapNullhomotopy_bijective_of_equivalence F G η ε g
  intro X Y Q g q θ hc Z h ψ
  let h₁ : F.toFunctor.obj Y ⟶ F.toFunctor.obj (G.toFunctor.obj Z) := h ≫ eε.inv.app Z
  let h₀ : Y ⟶ G.toFunctor.obj Z := F.toFunctor.preimage h₁
  have hh₀ : F.toFunctor.map h₀ = h₁ := F.toFunctor.map_preimage h₁
  have hcomp₁ : F.toFunctor.map (g ≫ h₀) = (F.toFunctor.map g ≫ h) ≫ eε.inv.app Z := by
    rw [F.toFunctor.map_comp, hh₀, Category.assoc]
  obtain ⟨ψ₀, hψ₀⟩ := (hbij (g ≫ h₀)).surjective (Θ₂.congr hcomp₁.symm
    (Θ₂.whiskerRight ψ (eε.inv.app Z)))
  dsimp only at hψ₀
  obtain ⟨u₀, ⟨hu₀, hu₀ψ⟩, huniq₀⟩ := hc h₀ ψ₀
  refine ⟨F.toFunctor.map u₀ ≫ eε.hom.app Z, ⟨?_, ?_⟩, fun u ⟨hu, huψ⟩ ↦ ?_⟩
  · rw [← Category.assoc, ← F.toFunctor.map_comp, hu₀, hh₀, Category.assoc]
    change h ≫ (eε.inv.app Z ≫ eε.hom.app Z) = h
    rw [eε.inv_hom_id_app Z]
    exact Category.comp_id h
  · refine (heq_whiskerRight_congr_eq (F.toFunctor.map_comp g q).symm
      (heq_congr_eq _ _) rfl).trans ?_
    refine (heq_whiskerRight_comp _ _ _).trans ?_
    have hstep1 : HEq (Θ₂.whiskerRight (F.mapNullhomotopy θ) (F.toFunctor.map u₀))
        (F.mapNullhomotopy (Θ₁.whiskerRight θ u₀)) := by
      rw [F.map_whiskerRight]; exact (heq_congr_eq _ _).symm
    have heq : (g ≫ q) ≫ u₀ = g ≫ h₀ := by rw [Category.assoc, hu₀]
    have hstep2 := heq_mapNullhomotopy_of_heq_local F heq hu₀ψ
    have hstep3 : HEq (F.mapNullhomotopy ψ₀) (Θ₂.whiskerRight ψ (eε.inv.app Z)) :=
      (heq_of_eq hψ₀).trans (heq_congr_eq _ _)
    refine (heq_whiskerRight_congr_eq (by rw [← F.toFunctor.map_comp, Category.assoc, hu₀, hcomp₁])
      (hstep1.trans (hstep2.trans hstep3)) rfl).trans ?_
    exact whiskerRight_iso_cancel ψ (eε.inv_hom_id_app Z)
  · let u' : Q ⟶ G.toFunctor.obj Z := F.toFunctor.preimage (u ≫ eε.inv.app Z)
    have hu' : F.toFunctor.map u' = u ≫ eε.inv.app Z := F.toFunctor.map_preimage _
    have hqu' : q ≫ u' = h₀ := F.toFunctor.map_injective (by
      rw [F.toFunctor.map_comp, hu', ← Category.assoc, hu, hh₀])
    have hu'ψ : HEq (Θ₁.whiskerRight θ u') ψ₀ := by
      have hhe : (g ≫ q) ≫ u' = g ≫ h₀ := by rw [Category.assoc, hqu']
      refine (Θ₁.congr_eq_iff_heq hhe).1 ((hbij (g ≫ h₀)).injective ?_)
      rw [F.map_congr, F.map_whiskerRight, Θ₂.congr_congr, hψ₀]
      apply eq_of_heq
      refine (heq_congr_eq _ _).trans ?_
      refine (heq_whiskerRight_congr_eq rfl HEq.rfl hu').trans ?_
      refine (heq_whiskerRight_comp _ _ _).trans ?_
      refine (heq_whiskerRight_congr_eq (by rw [F.toFunctor.map_comp, Category.assoc, hu])
        ((heq_whiskerRight_congr_eq (F.toFunctor.map_comp g q) (heq_congr_eq _ _).symm rfl).trans
          huψ) rfl).trans (heq_congr_eq _ _).symm
    have heq := huniq₀ u' ⟨hqu', hu'ψ⟩
    calc
      u = u ≫ (eε.inv.app Z ≫ eε.hom.app Z) := by
        rw [eε.inv_hom_id_app Z]; exact (Category.comp_id u).symm
      _ = (u ≫ eε.inv.app Z) ≫ eε.hom.app Z := (Category.assoc _ _ _).symm
      _ = F.toFunctor.map u' ≫ eε.hom.app Z := by rw [hu']
      _ = F.toFunctor.map u₀ ≫ eε.hom.app Z := by rw [heq]

/-- Any `NullhomotopyFunctor` admitting a quasi-inverse in `NullhomotopyCat` preserves homotopy
kernels. -/
theorem preservesHomotopyKernels_of_equivalence
    (F : NullhomotopyFunctor Θ₁ Θ₂) (G : NullhomotopyFunctor Θ₂ Θ₁)
    (η : F.comp G ≅ NullhomotopyFunctor.id Θ₁)
    (ε : G.comp F ≅ NullhomotopyFunctor.id Θ₂) :
    PreservesHomotopyKernels F := by
  rw [preservesHomotopyKernels_iff_preservesHomotopyCokernels_op]
  exact preservesHomotopyCokernels_of_equivalence F.op G.op
    (NullhomotopyFunctor.opIso η) (NullhomotopyFunctor.opIso ε)

/-- Any `NullhomotopyFunctor` admitting a quasi-inverse in `NullhomotopyCat` preserves `Θ`-strong
colimits. -/
theorem isStrongColimit_mapCocone_of_equivalence
    (F : NullhomotopyFunctor Θ₁ Θ₂) (G : NullhomotopyFunctor Θ₂ Θ₁)
    (η : F.comp G ≅ NullhomotopyFunctor.id Θ₁)
    (ε : G.comp F ≅ NullhomotopyFunctor.id Θ₂)
    {D : Type w} [Category.{w'} D] {K : D ⥤ A} {c : Cocone K}
    (hs : IsStrongColimit Θ₁ c) :
    IsStrongColimit Θ₂ (F.toFunctor.mapCocone c) := by
  have : F.toFunctor.IsEquivalence := functor_isEquivalence_of_nullhomotopyEquiv F G η ε
  let eε := functorCompIdIso ε
  let hbij := fun {X Y : A} (g : X ⟶ Y) ↦ mapNullhomotopy_bijective_of_equivalence F G η ε g
  refine ⟨⟨isColimitOfPreserves F.toFunctor hs.1.some⟩, fun Z τ t ht ↦ ?_⟩
  let t₀ : c.pt ⟶ G.toFunctor.obj Z := F.toFunctor.preimage (t ≫ eε.inv.app Z)
  have ht₀ : F.toFunctor.map t₀ = t ≫ eε.inv.app Z := F.toFunctor.map_preimage _
  choose χ hχ using fun d : D ↦
    (hbij (F.toFunctor.preimage (τ.toNatTrans.app d ≫ eε.inv.app Z))).surjective
      (Θ₂.congr (F.toFunctor.map_preimage _).symm
        (Θ₂.whiskerRight (τ.hom d) (eε.inv.app Z)))
  let τ₀ : NaturalNullhomotopy Θ₁ K ((Functor.const D).obj (G.toFunctor.obj Z)) :=
    { toNatTrans :=
        { app d := F.toFunctor.preimage (τ.toNatTrans.app d ≫ eε.inv.app Z)
          naturality {d₁ d₂} u := F.toFunctor.map_injective (by
            have hnat := τ.toNatTrans.naturality u
            dsimp at hnat ⊢
            rw [F.toFunctor.map_comp, F.toFunctor.map_comp, F.toFunctor.map_preimage,
              F.toFunctor.map_preimage, F.toFunctor.map_id, Category.comp_id, ← Category.assoc,
              hnat, Category.comp_id]) }
      hom d := χ d
      naturality_hom {d₁ d₂} u := by
        apply (hbij _).injective
        dsimp only
        rw [F.map_whiskerRight, F.map_congr, F.map_whiskerLeft, Θ₂.congr_congr]
        apply eq_of_heq
        have hL : HEq (Θ₂.whiskerLeft (F.toFunctor.map (K.map u)) (F.mapNullhomotopy (χ d₂)))
            (Θ₂.whiskerRight (Θ₂.whiskerLeft (F.toFunctor.map (K.map u)) (τ.hom d₂))
              (eε.inv.app Z)) :=
          (heq_whiskerLeft_congr_eq rfl (F.toFunctor.map_preimage _)
            ((heq_of_eq (hχ d₂)).trans (heq_congr_eq _ _))).trans
            (heq_whiskerRight_whiskerLeft _ _ _).symm
        have hR : HEq (Θ₂.whiskerRight (F.mapNullhomotopy (χ d₁))
            (F.toFunctor.map (𝟙 (G.toFunctor.obj Z))))
            (Θ₂.whiskerRight (τ.hom d₁) (eε.inv.app Z)) :=
          (heq_whiskerRight_congr_eq (F.toFunctor.map_preimage _)
            ((heq_of_eq (hχ d₁)).trans (heq_congr_eq _ _))
            (F.toFunctor.map_id _)).trans (heq_whiskerRight_id _)
        have hnat := τ.heq_naturality u
        have hmid : HEq (Θ₂.whiskerRight (Θ₂.whiskerLeft (F.toFunctor.map (K.map u)) (τ.hom d₂))
            (eε.inv.app Z)) (Θ₂.whiskerRight (τ.hom d₁) (eε.inv.app Z)) := by
          have hw := τ.toNatTrans.naturality u
          dsimp at hw
          rw [Category.comp_id] at hw
          exact heq_whiskerRight_congr_eq hw (hnat.symm.trans (heq_whiskerRight_id (τ.hom d₁))) rfl
        exact (heq_congr_eq _ _).trans <|
          hR.trans <| hmid.symm.trans <| hL.symm.trans (heq_congr_eq _ _).symm }
  have ht₀eq : ∀ d : D, c.ι.app d ≫ t₀ = τ₀.toNatTrans.app d := fun d ↦
    F.toFunctor.map_injective (by
      have htd : F.toFunctor.map (c.ι.app d) ≫ t = τ.toNatTrans.app d := ht d
      rw [F.toFunctor.map_comp, ht₀, ← Category.assoc, htd]
      exact (F.toFunctor.map_preimage _).symm)
  obtain ⟨ψ₀, hψ₀, huniq₀⟩ := hs.2 (G.toFunctor.obj Z) τ₀ t₀ ht₀eq
  have htcomp : F.toFunctor.map t₀ ≫ eε.hom.app Z = t := by
    rw [ht₀, Category.assoc]
    change t ≫ (eε.inv.app Z ≫ eε.hom.app Z) = t
    rw [eε.inv_hom_id_app Z]
    exact Category.comp_id t
  let ψ : Θ₂.hom t := Θ₂.congr htcomp (Θ₂.whiskerRight (F.mapNullhomotopy ψ₀) (eε.hom.app Z))
  refine ⟨ψ, fun d ↦ ?_, fun ψ' hψ' ↦ ?_⟩
  · refine (heq_whiskerLeft_congr_eq rfl htcomp.symm (heq_congr_eq _ _)).trans ?_
    refine (heq_whiskerRight_whiskerLeft _ _ _).symm.trans ?_
    have hstep1 : HEq (Θ₂.whiskerLeft (F.toFunctor.map (c.ι.app d)) (F.mapNullhomotopy ψ₀))
        (F.mapNullhomotopy (Θ₁.whiskerLeft (c.ι.app d) ψ₀)) := by
      rw [F.map_whiskerLeft]; exact (heq_congr_eq _ _).symm
    have hstep2 := heq_mapNullhomotopy_of_heq_local F (ht₀eq d) (hψ₀ d)
    have hstep3 : HEq (F.mapNullhomotopy (τ₀.hom d)) (Θ₂.whiskerRight (τ.hom d) (eε.inv.app Z)) :=
      (heq_of_eq (hχ d)).trans (heq_congr_eq _ _)
    refine (heq_whiskerRight_congr_eq (by rw [← F.toFunctor.map_comp, ht₀eq d,
        F.toFunctor.map_preimage]) (hstep1.trans (hstep2.trans hstep3)) rfl).trans ?_
    exact whiskerRight_iso_cancel (τ.hom d) (eε.inv_hom_id_app Z)
  · obtain ⟨ψ'₀, hψ'₀⟩ := (hbij t₀).surjective
      (Θ₂.congr ht₀.symm (Θ₂.whiskerRight ψ' (eε.inv.app Z)))
    dsimp only at hψ'₀
    have hψ'₀eq : ψ'₀ = ψ₀ := by
      refine huniq₀ ψ'₀ fun d ↦ ?_
      refine (Θ₁.congr_eq_iff_heq (ht₀eq d)).1 ((hbij _).injective ?_)
      rw [F.map_congr, F.map_whiskerLeft, Θ₂.congr_congr]
      apply eq_of_heq
      refine (heq_congr_eq _ _).trans ?_
      refine (heq_whiskerLeft_congr_eq rfl ht₀
        ((heq_of_eq hψ'₀).trans (heq_congr_eq _ _))).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).symm.trans ?_
      refine (heq_whiskerRight_congr_eq (ht d) (hψ' d) rfl).trans ?_
      exact (heq_congr_eq _ _).symm.trans (heq_of_eq (hχ d).symm)
    apply eq_of_heq
    refine (whiskerRight_iso_cancel ψ' (eε.inv_hom_id_app Z)).symm.trans ?_
    have hsub : HEq (Θ₂.whiskerRight ψ' (eε.inv.app Z)) (F.mapNullhomotopy ψ₀) := by
      rw [← hψ'₀eq, hψ'₀]; exact (heq_congr_eq _ _).symm
    exact (heq_whiskerRight_congr_eq ht₀.symm hsub rfl).trans (heq_congr_eq _ _).symm

/-- Any `NullhomotopyFunctor` admitting a quasi-inverse in `NullhomotopyCat` preserves `Θ`-strong
limits. -/
theorem isStrongLimit_mapCone_of_equivalence
    (F : NullhomotopyFunctor Θ₁ Θ₂) (G : NullhomotopyFunctor Θ₂ Θ₁)
    (η : F.comp G ≅ NullhomotopyFunctor.id Θ₁)
    (ε : G.comp F ≅ NullhomotopyFunctor.id Θ₂)
    {D : Type w} [Category.{w'} D] {K : D ⥤ A} {c : Cone K}
    (hs : IsStrongLimit Θ₁ c) :
    IsStrongLimit Θ₂ (F.toFunctor.mapCone c) := by
  rw [isStrongLimit_iff_isStrongColimit_op]
  have hsOp : IsStrongColimit Θ₁.op c.op := (isStrongLimit_iff_isStrongColimit_op Θ₁ c).1 hs
  have hsMap := isStrongColimit_mapCocone_of_equivalence F.op G.op
    (NullhomotopyFunctor.opIso η) (NullhomotopyFunctor.opIso ε) hsOp
  exact IsStrongColimit.of_isoCocone (Cocone.ext (Iso.refl _) (fun _ ↦ by simp)) hsMap

end EquivalencePreservation

/-! ## Extension bridge `\widehat{Γ'} ≅ 𝒟 ≅ \widetilde{Λ'}` for denormalization -/

section DenormalizationBridge

universe w v u

variable (A : Type u) [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A] [HasKernels A]

/-- The denormalization morphism `denormalization A` preserves homotopy cokernels. -/
theorem denormalization_preservesHomotopyCokernels :
    PreservesHomotopyCokernels (denormalization A) :=
  preservesHomotopyCokernels_of_equivalence (denormalization A) (normalization A)
    (denormalizationCompNormalizationIso A) (normalizationCompDenormalizationIso A)

/-- The denormalization morphism `denormalization A` preserves homotopy kernels. -/
theorem denormalization_preservesHomotopyKernels :
    PreservesHomotopyKernels (denormalization A) :=
  preservesHomotopyKernels_of_equivalence (denormalization A) (normalization A)
    (denormalizationCompNormalizationIso A) (normalizationCompDenormalizationIso A)

/-- Every morphism `Γ'(a)` admits a strong `Θ`-homotopy cokernel in `InternalReflGraph A`, realized
by `(denormalizationFunctor A).obj (Arrow.mk a)`. -/
theorem exists_strongHomotopyCokernel_gammaPrime :
    ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
      ∃ (Q : InternalReflGraph A) (q : (gammaPrimeFunctor A).obj Y ⟶ Q)
        (θ : (reflGraphNullhomotopyStructure A).hom ((gammaPrimeFunctor A).map a ≫ q)),
        (reflGraphNullhomotopyStructure A).IsStrongHomotopyCokernel
          ((gammaPrimeFunctor A).map a) q θ :=
  fun _ _ a ↦
    ⟨(denormalizationFunctor A).obj (Arrow.mk a), denormCokernelLeg (Arrow.mk a),
      denormCokernelNullhomotopy (Arrow.mk a),
      denormalization_isStrongHomotopyCokernel_gammaPrime (Arrow.mk a)⟩

/-- Every morphism `Λ'(a)` admits a strong `Θ`-homotopy kernel in `InternalReflGraph A`, realized
by `(denormalizationFunctor A).obj (Arrow.mk a)`. -/
theorem exists_strongHomotopyKernel_lambdaPrime [HasZeroObject A] :
    ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
      ∃ (N : InternalReflGraph A) (n : N ⟶ (lambdaPrimeFunctor A).obj X)
        (ν : (reflGraphNullhomotopyStructure A).hom (n ≫ (lambdaPrimeFunctor A).map a)),
        (reflGraphNullhomotopyStructure A).IsStrongHomotopyKernel
          n ((lambdaPrimeFunctor A).map a) ν :=
  fun _ _ a ↦
    ⟨(denormalizationFunctor A).obj (Arrow.mk a), denormKernelLeg (Arrow.mk a),
      denormKernelNullhomotopy (Arrow.mk a),
      denormalization_isStrongHomotopyKernel_lambdaPrime (Arrow.mk a)⟩

/-- Canonical isomorphism in `NullhomotopyCat` identifying the universal extension of `Γ'` along
`Γ` with the denormalization functor `denormalization A`. -/
noncomputable def arrowExtGammaPrimeIsoDenormalization [HasZeroObject A] :
    arrowExt (reflGraphNullhomotopyStructure A) (gammaPrimeFunctor A)
        (exists_strongHomotopyCokernel_gammaPrime A) ≅
      denormalization A :=
  arrowExtIsoOfPreservesHomotopyCokernels (reflGraphNullhomotopyStructure A) (gammaPrimeFunctor A)
    (exists_strongHomotopyCokernel_gammaPrime A) (denormalization A)
    (denormalization_preservesHomotopyCokernels A) (gammaCompDenormalizationIso A)

/-- Canonical isomorphism in `NullhomotopyCat` identifying the dual universal extension of `Λ'`
along `Λ` with the denormalization functor `denormalization A`. -/
noncomputable def arrowExtDualLambdaPrimeIsoDenormalization [HasZeroObject A] :
    arrowExtDual (reflGraphNullhomotopyStructure A) (lambdaPrimeFunctor A)
        (exists_strongHomotopyKernel_lambdaPrime A) ≅
      denormalization A :=
  arrowExtDualIsoOfPreservesHomotopyKernels (reflGraphNullhomotopyStructure A)
    (lambdaPrimeFunctor A) (exists_strongHomotopyKernel_lambdaPrime A) (denormalization A)
    (denormalization_preservesHomotopyKernels A) (lambdaCompDenormalizationIso A)

/-- Canonical isomorphism in `NullhomotopyCat` showing that extending `Γ'` along `Γ` and extending
`Λ'` along `Λ` both yield the denormalization functor `denormalization A`. -/
noncomputable def arrowExtGammaPrimeIsoArrowExtDualLambdaPrime [HasZeroObject A] :
    arrowExt (reflGraphNullhomotopyStructure A) (gammaPrimeFunctor A)
        (exists_strongHomotopyCokernel_gammaPrime A) ≅
      arrowExtDual (reflGraphNullhomotopyStructure A) (lambdaPrimeFunctor A)
        (exists_strongHomotopyKernel_lambdaPrime A) :=
  (arrowExtGammaPrimeIsoDenormalization A).trans (arrowExtDualLambdaPrimeIsoDenormalization A).symm

/-- When `A` has finite colimits, `gammaPrimeFunctor A` sends every finite colimit cocone in `A`
to a `reflGraphNullhomotopyStructure A`-strong colimit cocone in `InternalReflGraph A`. -/
theorem gammaPrime_isStrongColimit [HasFiniteColimits A] [HasZeroObject A]
    (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ A) {c : Cocone K} (hc : IsColimit c) :
    IsStrongColimit (reflGraphNullhomotopyStructure A) ((gammaPrimeFunctor A).mapCocone c) := by
  have hcΓ : IsColimit ((gammaFunctor A).mapCocone c) :=
    isColimitOfPreserves (gammaFunctor A) hc
  have hsΓ : IsStrongColimit (Arrow.nullhomotopyStructure A) ((gammaFunctor A).mapCocone c) :=
    isStrongColimit_arrow (K ⋙ gammaFunctor A) hcΓ
  have hsD : IsStrongColimit (reflGraphNullhomotopyStructure A)
      ((denormalizationFunctor A).mapCocone ((gammaFunctor A).mapCocone c)) :=
    isStrongColimit_mapCocone_of_equivalence (denormalization A) (normalization A)
      (denormalizationCompNormalizationIso A) (normalizationCompDenormalizationIso A) hsΓ
  let eNat : (K ⋙ gammaFunctor A) ⋙ denormalizationFunctor A ≅ K ⋙ gammaPrimeFunctor A :=
    Functor.associator K (gammaFunctor A) (denormalizationFunctor A) ≪≫
      Functor.isoWhiskerLeft K (gammaCompDenormalizationIso A)
  have hcIso : (gammaPrimeFunctor A).mapCocone c ≅
      (Cocone.precompose eNat.inv).obj
        ((denormalizationFunctor A).mapCocone ((gammaFunctor A).mapCocone c)) :=
    Cocone.ext ((gammaCompDenormalizationIso A).app c.pt).symm (fun _ ↦ by simp [eNat])
  exact IsStrongColimit.of_natIso eNat hcIso hsD

/-- When `A` has finite limits, `lambdaPrimeFunctor A` sends every finite limit cone in `A` to a
`reflGraphNullhomotopyStructure A`-strong limit cone in `InternalReflGraph A`. -/
theorem lambdaPrime_isStrongLimit [HasFiniteLimits A] [HasZeroObject A]
    (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ A) {c : Cone K} (hc : IsLimit c) :
    IsStrongLimit (reflGraphNullhomotopyStructure A) ((lambdaPrimeFunctor A).mapCone c) := by
  have hcΛ : IsLimit ((lambdaFunctor A).mapCone c) :=
    isLimitOfPreserves (lambdaFunctor A) hc
  have hsΛ : IsStrongLimit (Arrow.nullhomotopyStructure A) ((lambdaFunctor A).mapCone c) :=
    isStrongLimit_arrow (K ⋙ lambdaFunctor A) hcΛ
  have hsD : IsStrongLimit (reflGraphNullhomotopyStructure A)
      ((denormalizationFunctor A).mapCone ((lambdaFunctor A).mapCone c)) :=
    isStrongLimit_mapCone_of_equivalence (denormalization A) (normalization A)
      (denormalizationCompNormalizationIso A) (normalizationCompDenormalizationIso A) hsΛ
  let eNat : (K ⋙ lambdaFunctor A) ⋙ denormalizationFunctor A ≅ K ⋙ lambdaPrimeFunctor A :=
    Functor.associator K (lambdaFunctor A) (denormalizationFunctor A) ≪≫
      Functor.isoWhiskerLeft K (lambdaCompDenormalizationIso A)
  have hcIso : (lambdaPrimeFunctor A).mapCone c ≅
      (Cone.postcompose eNat.hom).obj
        ((denormalizationFunctor A).mapCone ((lambdaFunctor A).mapCone c)) :=
    Cone.ext ((lambdaCompDenormalizationIso A).app c.pt).symm (fun d ↦ by
      have hnat := (lambdaCompDenormalizationIso A).inv.naturality (c.π.app d)
      have h1 := congrArg (· ≫ (lambdaCompDenormalizationIso A).hom.app (K.obj d)) hnat
      dsimp at h1
      rw [Category.assoc, (lambdaCompDenormalizationIso A).inv_hom_id_app, Category.comp_id] at h1
      simpa [eNat] using h1)
  exact IsStrongLimit.of_natIso (reflGraphNullhomotopyStructure A) eNat hcIso hsD

/-- Under `[HasFiniteColimits A]`, `denormalization A` sends every `Θ_Δ`-homotopy cokernel to a
strong `Θ`-homotopy cokernel in `InternalReflGraph A`. -/
theorem denormalization_sendsHomotopyCokernelsToStrong [HasFiniteColimits A] [HasZeroObject A] :
    SendsHomotopyCokernelsToStrong (denormalization A) := by
  have hExt : SendsHomotopyCokernelsToStrong
      (arrowExt (reflGraphNullhomotopyStructure A) (gammaPrimeFunctor A)
        (exists_strongHomotopyCokernel_gammaPrime A)) := by
    obtain ⟨Fhat, eF, hStrong, _, hUniq⟩ := propExt.{0} (reflGraphNullhomotopyStructure A)
      (gammaPrimeFunctor A) (exists_strongHomotopyCokernel_gammaPrime A)
      (gammaPrime_isStrongColimit A)
    have hM := (hUniq (denormalization A) (gammaCompDenormalizationIso A)
      (denormalization_preservesHomotopyCokernels A)).exists.choose
    exact sendsHomotopyCokernelsToStrong_of_iso
      (hM.trans (arrowExtGammaPrimeIsoDenormalization A).symm) hStrong
  exact sendsHomotopyCokernelsToStrong_of_iso (arrowExtGammaPrimeIsoDenormalization A) hExt

/-- Under `[HasFiniteLimits A]`, `denormalization A` sends every `Θ_Δ`-homotopy kernel to a strong
`Θ`-homotopy kernel in `InternalReflGraph A`. -/
theorem denormalization_sendsHomotopyKernelsToStrong [HasFiniteLimits A] [HasZeroObject A] :
    SendsHomotopyKernelsToStrong (denormalization A) := by
  have hExt : SendsHomotopyKernelsToStrong
      (arrowExtDual (reflGraphNullhomotopyStructure A) (lambdaPrimeFunctor A)
        (exists_strongHomotopyKernel_lambdaPrime A)) := by
    obtain ⟨Ftilde, eF, hStrong, _, hUniq⟩ := propExtDual.{0} (reflGraphNullhomotopyStructure A)
      (lambdaPrimeFunctor A) (exists_strongHomotopyKernel_lambdaPrime A)
      (lambdaPrime_isStrongLimit A)
    have hM := (hUniq (denormalization A) (lambdaCompDenormalizationIso A)
      (denormalization_preservesHomotopyKernels A)).exists.choose
    exact sendsHomotopyKernelsToStrong_of_iso
      (hM.trans (arrowExtDualLambdaPrimeIsoDenormalization A).symm) hStrong
  exact sendsHomotopyKernelsToStrong_of_iso (arrowExtDualLambdaPrimeIsoDenormalization A) hExt

end DenormalizationBridge

end Papers.arxiv_2310_00279
