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

public import Papers.arxiv_2310_00279.ArrowExtension

/-!
# Strong Homotopy Cokernel and Finite Colimit Preservation for `arrowExt`

This module completes the formalization of Proposition `\label{PropExt}` in Section 4 of
*Completion under strong homotopy cokernels* (Enrico M. Vitale, `arXiv:2310.00279`) under standard
Lean axioms, building on `Papers.arxiv_2310_00279.ArrowExtension`:

- Steps 3 and 4: proof that `arrowExt` sends every `Θ_Δ`-homotopy cokernel to a strong
  `Θ`-homotopy cokernel (`arrowExt_isStrongHomotopyCokernel_of_isPushout`,
  `arrowExt_sendsHomotopyCokernelsToStrong`);
- Steps 6 and 7: proof that `arrowExt` sends pushouts and all finite colimits in `Arrow A` to
  `Θ`-strong colimits in `B` (`arrowExt_isPushout_of_isPushout`,
  `arrowExt_isStrongPushout_of_isPushout`, `arrowExt_isStrongColimit`,
  `arrowExt_preservesFiniteColimits`), together with the bundled universal extension theorem
  `propExt`.

## Main declarations

- `Papers.arxiv_2310_00279.arrowExt_isStrongHomotopyCokernel_of_isPushout`
- `Papers.arxiv_2310_00279.arrowExt_sendsHomotopyCokernelsToStrong`
- `Papers.arxiv_2310_00279.arrowExt_isPushout_of_isPushout`
- `Papers.arxiv_2310_00279.arrowExt_isStrongPushout_of_isPushout`
- `Papers.arxiv_2310_00279.arrowExt_isStrongColimit`
- `Papers.arxiv_2310_00279.arrowExt_preservesFiniteColimits`
- `Papers.arxiv_2310_00279.propExt`

## Source correspondence

Corresponds to `main.tex` (`\label{SecUniv1}`, `arXiv:2310.00279`):
- `\label{PropExt}` (Steps 3 & 4) -> `arrowExt_isStrongHomotopyCokernel_of_isPushout`,
  `arrowExt_sendsHomotopyCokernelsToStrong`
- `\label{PropExt}` (Steps 6 & 7) -> `arrowExt_isPushout_of_isPushout`,
  `arrowExt_isStrongPushout_of_isPushout`, `arrowExt_isStrongColimit`,
  `arrowExt_preservesFiniteColimits`, `propExt`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00279

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

/-! ## Steps 3 and 4: Preservation of homotopy cokernels as strong `Θ`-cokernels -/

section HomotopyCokernelPreservation

universe w₁ w₂ w v₁ v₂ u₁ u₂

private lemma heq_mapNullhomotopy_of_heq
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    (M : NullhomotopyFunctor Θ₁ Θ₂)
    {X Y : A} {g₁ g₂ : X ⟶ Y} (hg : g₁ = g₂) {φ₁ : Θ₁.hom g₁} {φ₂ : Θ₁.hom g₂}
    (hφ : HEq φ₁ φ₂) : HEq (M.mapNullhomotopy φ₁) (M.mapNullhomotopy φ₂) := by
  subst hg
  cases eq_of_heq hφ
  rfl

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
variable (Θ : NullhomotopyStructure.{w} B) (F : A ⥤ B)
variable (hCok : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
  ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map a ≫ q)),
    Θ.IsStrongHomotopyCokernel (F.map a) q θ)

/-- Steps 3 and 4: if a pushout square `hp : IsPushout x.hom sq.left sq' x'` in `A` is sent by `F`
to a `Θ`-strong pushout in `B`, then `arrowExt Θ F hCok` sends the canonical pushout
`Θ_Δ`-homotopy cokernel of `sq` in `Arrow A` to a strong `Θ`-homotopy cokernel in `B`. -/
theorem arrowExt_isStrongHomotopyCokernel_of_isPushout [IsReducedInterchange Θ]
    {x y : Arrow A} (sq : x ⟶ y) {P : A}
    {sq' : x.right ⟶ P} {x' : y.left ⟶ P} (hp : IsPushout x.hom sq.left sq' x')
    (hsp : Θ.IsStrongPushout (F.map x.hom) (F.map sq.left) (F.map sq') (F.map x')) :
    let z : Arrow A := Arrow.mk (hp.desc sq.right y.hom sq.w.symm)
    let q : y ⟶ z := Arrow.homMk (f := y) (g := z) x' (𝟙 y.right) (by simp [z])
    let θ : (Arrow.nullhomotopyStructure A).hom (sq ≫ q) :=
      ⟨sq', ⟨by simpa [q] using hp.w, by simp [z, q]⟩⟩
    Θ.IsStrongHomotopyCokernel ((arrowExt Θ F hCok).toFunctor.map sq)
      ((arrowExt Θ F hCok).toFunctor.map q)
      (Θ.congr ((arrowExt Θ F hCok).toFunctor.map_comp sq q)
        ((arrowExt Θ F hCok).mapNullhomotopy θ)) := by
  intro z q θ
  let θhat : Θ.hom ((arrowExtFunctor Θ F hCok).map sq ≫ (arrowExtFunctor Θ F hCok).map q) :=
    Θ.congr ((arrowExt Θ F hCok).toFunctor.map_comp sq q) ((arrowExt Θ F hCok).mapNullhomotopy θ)
  have hleg_q : arrowExtLeg Θ F hCok y ≫ (arrowExtFunctor Θ F hCok).map q =
      arrowExtLeg Θ F hCok z := by
    rw [arrowExtLeg_comp_map]
    change F.map (𝟙 y.right) ≫ arrowExtLeg Θ F hCok z = arrowExtLeg Θ F hCok z
    rw [F.map_id, Category.id_comp]
  have hnh_q : HEq (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok y)
        ((arrowExtFunctor Θ F hCok).map q))
      (Θ.whiskerLeft (F.map x') (arrowExtNullhomotopy Θ F hCok z)) :=
    heq_whiskerRight_arrowExtNullhomotopy_map Θ F hCok q
  have hleg_θ : HEq (Θ.whiskerLeft (arrowExtLeg Θ F hCok x) θhat)
      (Θ.whiskerLeft (F.map sq') (arrowExtNullhomotopy Θ F hCok z)) :=
    (heq_whiskerLeft_congr_eq rfl ((arrowExt Θ F hCok).toFunctor.map_comp sq q).symm
      (heq_congr_eq _ _)).trans (heq_whiskerLeft_arrowExtLeg_mapNullhomotopy Θ F hCok θ)
  have hsq_leg : arrowExtLeg Θ F hCok x ≫ (arrowExtFunctor Θ F hCok).map sq =
      F.map sq.right ≫ arrowExtLeg Θ F hCok y :=
    arrowExtLeg_comp_map Θ F hCok sq
  have hz_inl : F.map sq' ≫ F.map z.hom = F.map sq.right := by
    rw [← F.map_comp]; exact congrArg F.map (hp.inl_desc _ _ _)
  have hz_inr : F.map x' ≫ F.map z.hom = F.map y.hom := by
    rw [← F.map_comp]; exact congrArg F.map (hp.inr_desc _ _ _)
  have hStep3 : Θ.IsHomotopyCokernel ((arrowExtFunctor Θ F hCok).map sq)
      ((arrowExtFunctor Θ F hCok).map q) θhat := by
    intro C g φ
    dsimp only [arrowExtFunctor_obj] at g φ ⊢
    have eqL : F.map sq' ≫ (F.map z.hom ≫ arrowExtLeg Θ F hCok y ≫ g) =
        arrowExtLeg Θ F hCok x ≫ (arrowExtFunctor Θ F hCok).map sq ≫ g := by
      rw [← Category.assoc, hz_inl, ← Category.assoc, ← hsq_leg, Category.assoc]
    have eqR : F.map x' ≫ (F.map z.hom ≫ arrowExtLeg Θ F hCok y ≫ g) =
        (F.map y.hom ≫ arrowExtLeg Θ F hCok y) ≫ g := by
      rw [← Category.assoc, hz_inr, Category.assoc]
    let ψ₁ := Θ.congr eqL.symm (Θ.whiskerLeft (arrowExtLeg Θ F hCok x) φ)
    let ψ₂ := Θ.congr eqR.symm (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok y) g)
    have hcompat : HEq (Θ.whiskerLeft (F.map x.hom) ψ₁) (Θ.whiskerLeft (F.map sq.left) ψ₂) := by
      refine (heq_whiskerLeft_congr_eq rfl eqL (heq_congr_eq _ _)).trans ?_
      refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
      refine (heq_of_eq (whiskerRight_eq_whiskerLeft Θ
          (arrowExtNullhomotopy Θ F hCok x) φ).symm).trans ?_
      refine (heq_whiskerRight_comp _ _ _).trans ?_
      refine (heq_whiskerRight_congr_eq
          (by rw [Category.assoc, hsq_leg, ← Category.assoc, ← F.map_comp, ← sq.w, F.map_comp,
                Category.assoc])
          (heq_whiskerRight_arrowExtNullhomotopy_map Θ F hCok sq) rfl).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).trans ?_
      exact heq_whiskerLeft_congr_eq rfl eqR.symm (heq_congr_eq _ _).symm
    obtain ⟨φbar, ⟨hφbarL, hφbarR⟩, _⟩ :=
      hsp.2 (F.map z.hom ≫ arrowExtLeg Θ F hCok y ≫ g) ψ₁ ψ₂ hcompat
    let g' : arrowExtObj Θ F hCok z ⟶ C :=
      (arrowExt_isStrongHomotopyCokernel Θ F hCok z).1.desc (arrowExtLeg Θ F hCok y ≫ g) φbar
    have hg'_leg : arrowExtLeg Θ F hCok z ≫ g' = arrowExtLeg Θ F hCok y ≫ g :=
      (arrowExt_isStrongHomotopyCokernel Θ F hCok z).1.comp_desc _ _
    have hg'_nh : HEq (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok z) g') φbar :=
      (arrowExt_isStrongHomotopyCokernel Θ F hCok z).1.heq_whiskerRight_desc _ _
    have hq_g' : (arrowExtFunctor Θ F hCok).map q ≫ g' = g := by
      refine homotopyCokernel_hom_ext (arrowExt_isStrongHomotopyCokernel Θ F hCok y).1 ?_ ?_
      · rw [← Category.assoc, hleg_q, hg'_leg]
      · refine (heq_whiskerRight_comp _ _ _).trans ?_
        refine (heq_whiskerRight_congr_eq
            (by rw [Category.assoc, hleg_q, ← Category.assoc, hz_inr]) hnh_q rfl).trans ?_
        refine (heq_whiskerRight_whiskerLeft _ _ _).trans ?_
        refine (heq_whiskerLeft_congr_eq rfl (by rw [Category.assoc, hg'_leg]) hg'_nh).trans ?_
        exact (heq_of_eq hφbarR).trans (heq_congr_eq _ _)
    have hθ_g' : HEq (Θ.whiskerRight θhat g') φ := by
      have heq_m : ((arrowExtFunctor Θ F hCok).map sq ≫ (arrowExtFunctor Θ F hCok).map q) ≫ g' =
          (arrowExtFunctor Θ F hCok).map sq ≫ g := by rw [Category.assoc, hq_g']
      refine (heq_congr_eq heq_m _).symm.trans <| heq_of_eq ?_
      refine strongHomotopyCokernel_nullhomotopy_ext
        (arrowExt_isStrongHomotopyCokernel Θ F hCok x) (eq_of_heq ?_)
      refine (heq_whiskerLeft_congr_eq rfl heq_m.symm (heq_congr_eq _ _)).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).symm.trans ?_
      refine (heq_whiskerRight_congr_eq
          (by rw [← Category.assoc, hsq_leg, Category.assoc, hleg_q, ← hz_inl, Category.assoc])
          hleg_θ rfl).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).trans ?_
      refine (heq_whiskerLeft_congr_eq rfl (by rw [Category.assoc, hg'_leg]) hg'_nh).trans ?_
      exact (heq_of_eq hφbarL).trans (heq_congr_eq _ _)
    refine ⟨g', ⟨hq_g', hθ_g'⟩, fun gbar ⟨hgbar_q, hgbar_θ⟩ ↦ ?_⟩
    have hbar_leg : arrowExtLeg Θ F hCok z ≫ gbar = arrowExtLeg Θ F hCok y ≫ g := by
      rw [← hleg_q, Category.assoc, hgbar_q]
    refine (arrowExt_isStrongHomotopyCokernel Θ F hCok z).1.eq_desc hbar_leg ?_
    have heq_bar : (F.map z.hom ≫ arrowExtLeg Θ F hCok z) ≫ gbar =
        F.map z.hom ≫ arrowExtLeg Θ F hCok y ≫ g := by rw [Category.assoc, hbar_leg]
    refine (heq_congr_eq heq_bar _).symm.trans <| heq_of_eq ?_
    refine isStrongPushout_hom_ext_nullhomotopy hsp (eq_of_heq ?_) (eq_of_heq ?_)
    · refine (heq_whiskerLeft_congr_eq rfl heq_bar.symm (heq_congr_eq _ _)).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).symm.trans ?_
      refine (heq_whiskerRight_congr_eq
          (Eq.symm (by rw [← Category.assoc, hsq_leg, Category.assoc, hleg_q, ← hz_inl,
            Category.assoc]))
          hleg_θ.symm rfl).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).trans ?_
      refine (heq_whiskerLeft_congr_eq rfl (by rw [Category.assoc, hgbar_q]) hgbar_θ).trans ?_
      exact (heq_congr_eq _ _).symm.trans (heq_of_eq hφbarL).symm
    · refine (heq_whiskerLeft_congr_eq rfl heq_bar.symm (heq_congr_eq _ _)).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).symm.trans ?_
      refine (heq_whiskerRight_congr_eq
          (Eq.symm (by rw [Category.assoc, hleg_q, ← Category.assoc, hz_inr]))
          hnh_q.symm rfl).trans ?_
      refine (heq_whiskerRight_comp _ _ _).symm.trans ?_
      refine (heq_whiskerRight_congr_eq rfl HEq.rfl hgbar_q).trans ?_
      exact (heq_congr_eq _ _).symm.trans (heq_of_eq hφbarR).symm
  refine ⟨hStep3, fun C g φ hcompat ↦ ?_⟩
  dsimp only [arrowExt_toFunctor, arrowExtFunctor_obj] at g φ hcompat ⊢
  have eqLeg : arrowExtLeg Θ F hCok y ≫ (arrowExtFunctor Θ F hCok).map q ≫ g =
      arrowExtLeg Θ F hCok z ≫ g := by rw [← Category.assoc, hleg_q]
  let ψ : Θ.hom (arrowExtLeg Θ F hCok z ≫ g) :=
    Θ.congr eqLeg (Θ.whiskerLeft (arrowExtLeg Θ F hCok y) φ)
  have hcompat_z : HEq (Θ.whiskerLeft (F.map z.hom) ψ)
      (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok z) g) := by
    refine (heq_of_eq ?_).trans (heq_congr_eq (Category.assoc _ _ _) _)
    refine isStrongPushout_hom_ext_nullhomotopy hsp (eq_of_heq ?_) (eq_of_heq ?_)
    · refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
      refine (heq_whiskerLeft_congr_eq hz_inl eqLeg.symm (heq_congr_eq _ _)).trans ?_
      refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
      refine (heq_whiskerLeft_congr_eq hsq_leg.symm rfl HEq.rfl).trans ?_
      refine (heq_whiskerLeft_comp _ _ _).trans ?_
      refine (heq_whiskerLeft_congr_eq rfl (Category.assoc _ _ _).symm hcompat).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).symm.trans ?_
      refine (heq_whiskerRight_congr_eq
          (by rw [← Category.assoc, hsq_leg, Category.assoc, hleg_q, ← hz_inl, Category.assoc])
          hleg_θ rfl).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).trans ?_
      exact heq_whiskerLeft_congr_eq rfl (Category.assoc _ _ _) (heq_congr_eq _ _).symm
    · refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
      refine (heq_whiskerLeft_congr_eq hz_inr eqLeg.symm (heq_congr_eq _ _)).trans ?_
      refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
      refine (heq_of_eq (whiskerRight_eq_whiskerLeft Θ
          (arrowExtNullhomotopy Θ F hCok y) φ).symm).trans ?_
      refine (heq_whiskerRight_comp _ _ _).trans ?_
      refine (heq_whiskerRight_congr_eq
          (by rw [Category.assoc, hleg_q, ← Category.assoc, hz_inr]) hnh_q rfl).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).trans ?_
      exact heq_whiskerLeft_congr_eq rfl (Category.assoc _ _ _) (heq_congr_eq _ _).symm
  let φ' := (arrowExt_isStrongHomotopyCokernel Θ F hCok z).descHom g ψ hcompat_z
  have hφ'_eq : Θ.whiskerLeft (arrowExtLeg Θ F hCok z) φ' = ψ :=
    (arrowExt_isStrongHomotopyCokernel Θ F hCok z).whiskerLeft_descHom g ψ hcompat_z
  refine ⟨φ', ?_, fun φbar hφbar ↦ ?_⟩
  · refine strongHomotopyCokernel_nullhomotopy_ext
      (arrowExt_isStrongHomotopyCokernel Θ F hCok y) (eq_of_heq ?_)
    exact (heq_whiskerLeft_comp _ _ _).symm.trans <|
      (heq_whiskerLeft_congr_eq hleg_q rfl HEq.rfl).trans <|
      (heq_of_eq hφ'_eq).trans (heq_congr_eq _ _)
  · refine (arrowExt_isStrongHomotopyCokernel Θ F hCok z).eq_descHom (eq_of_heq ?_)
    exact (heq_whiskerLeft_congr_eq hleg_q.symm rfl HEq.rfl).trans <|
      (heq_whiskerLeft_comp _ _ _).trans <|
      (heq_whiskerLeft_congr_eq rfl rfl (heq_of_eq hφbar)).trans (heq_congr_eq _ _).symm

/-- Steps 3 and 4: if `A` has pushouts and `F` sends pushouts in `A` to `Θ`-strong pushouts in `B`,
then `arrowExt Θ F hCok` sends every `Θ_Δ`-homotopy cokernel to a strong `Θ`-homotopy cokernel. -/
theorem arrowExt_sendsHomotopyCokernelsToStrong [HasPushouts A] [IsReducedInterchange Θ]
    (hPush : ∀ ⦃Z X Y : A⦄ (f : Z ⟶ X) (g : Z ⟶ Y),
      Θ.IsStrongPushout (F.map f) (F.map g) (F.map (pushout.inl f g)) (F.map (pushout.inr f g))) :
    SendsHomotopyCokernelsToStrong (arrowExt Θ F hCok) := by
  intro x y Q sq q' θ' hc
  let hp := IsPushout.of_hasPushout x.hom sq.left
  let z : Arrow A := Arrow.mk (hp.desc sq.right y.hom sq.w.symm)
  let q0 : y ⟶ z := Arrow.homMk (f := y) (g := z) (pushout.inr x.hom sq.left) (𝟙 y.right)
    (by simp [z])
  let θ0 : (Arrow.nullhomotopyStructure A).hom (sq ≫ q0) :=
    ⟨pushout.inl x.hom sq.left, ⟨by simpa [q0] using hp.w, by simp [z, q0]⟩⟩
  have hs0 := arrow_isStrongHomotopyCokernel_of_isPushout sq hp
  have hsF0 := arrowExt_isStrongHomotopyCokernel_of_isPushout Θ F hCok sq hp
    (hPush x.hom sq.left)
  let e := hs0.1.uniqueIso hc
  have heq : q0 ≫ e.hom = q' := hs0.1.comp_uniqueIso_hom hc
  have heθ : HEq ((Arrow.nullhomotopyStructure A).whiskerRight θ0 e.hom) θ' :=
    hs0.1.heq_whiskerRight_uniqueIso_hom hc
  have hsF1 := hsF0.of_iso_right ((arrowExt Θ F hCok).toFunctor.mapIso e)
  have hqmap : (arrowExt Θ F hCok).toFunctor.map q0 ≫
      ((arrowExt Θ F hCok).toFunctor.mapIso e).hom = (arrowExt Θ F hCok).toFunctor.map q' := by
    change (arrowExt Θ F hCok).toFunctor.map q0 ≫ (arrowExt Θ F hCok).toFunctor.map e.hom = _
    rw [← (arrowExt Θ F hCok).toFunctor.map_comp, heq]
  refine isStrongHomotopyCokernel_congr_eq hsF1 rfl hqmap ?_
  have hm := (arrowExt Θ F hCok).map_whiskerRight θ0 e.hom
  have h1 : HEq (Θ.whiskerRight ((arrowExt Θ F hCok).mapNullhomotopy θ0)
      ((arrowExtFunctor Θ F hCok).map e.hom))
      ((arrowExt Θ F hCok).mapNullhomotopy θ') :=
    (heq_congr_eq _ _).symm.trans <|
      (heq_of_eq hm.symm).trans
        (heq_mapNullhomotopy_of_heq (arrowExt Θ F hCok) (by rw [Category.assoc, heq]) heθ)
  exact (heq_congr_eq _ _).trans <|
    (heq_whiskerRight_congr_eq ((arrowExt Θ F hCok).toFunctor.map_comp _ _).symm
      (heq_congr_eq _ _) rfl).trans <|
    h1.trans (heq_congr_eq _ _).symm

end HomotopyCokernelPreservation

/-! ## Steps 6 and 7: Strong finite colimit preservation and Proposition `\label{PropExt}` -/

section FiniteColimitPreservation

universe w' w v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
variable (Θ : NullhomotopyStructure.{w} B) (F : A ⥤ B)
variable (hCok : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
  ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map a ≫ q)),
    Θ.IsStrongHomotopyCokernel (F.map a) q θ)

private lemma pushout_compat_arrowExt {a b c p : Arrow A}
    {f : a ⟶ b} {g : a ⟶ c} {g' : b ⟶ p} {f' : c ⟶ p}
    (hsL : Θ.IsStrongPushout (F.map f.left) (F.map g.left) (F.map g'.left) (F.map f'.left))
    {W : B} {h : arrowExtObj Θ F hCok b ⟶ W} {k : arrowExtObj Θ F hCok c ⟶ W}
    (hw : (arrowExtFunctor Θ F hCok).map f ≫ h = (arrowExtFunctor Θ F hCok).map g ≫ k)
    (x : F.obj p.right ⟶ W)
    (hxL : F.map g'.right ≫ x = arrowExtLeg Θ F hCok b ≫ h)
    (hxR : F.map f'.right ≫ x = arrowExtLeg Θ F hCok c ≫ k) :
    ∃! ψ : Θ.hom (F.map p.hom ≫ x),
      HEq (Θ.whiskerLeft (F.map g'.left) ψ)
        (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok b) h) ∧
      HEq (Θ.whiskerLeft (F.map f'.left) ψ)
        (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok c) k) := by
  have eqB : F.map g'.left ≫ F.map p.hom ≫ x = (F.map b.hom ≫ arrowExtLeg Θ F hCok b) ≫ h := by
    rw [← Category.assoc, ← F.map_comp, g'.w, F.map_comp, Category.assoc, hxL, Category.assoc]
  have eqC : F.map f'.left ≫ F.map p.hom ≫ x = (F.map c.hom ≫ arrowExtLeg Θ F hCok c) ≫ k := by
    rw [← Category.assoc, ← F.map_comp, f'.w, F.map_comp, Category.assoc, hxR, Category.assoc]
  let φB := Θ.congr eqB.symm (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok b) h)
  let φC := Θ.congr eqC.symm (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok c) k)
  have hcompat : HEq (Θ.whiskerLeft (F.map f.left) φB) (Θ.whiskerLeft (F.map g.left) φC) := by
    refine (heq_whiskerLeft_congr_eq rfl eqB (heq_congr_eq _ _)).trans ?_
    refine (heq_whiskerRight_whiskerLeft _ _ _).symm.trans ?_
    refine (heq_whiskerRight_congr_eq
        (Eq.symm (by rw [Category.assoc, arrowExtLeg_comp_map, ← Category.assoc, ← F.map_comp,
          ← f.w, F.map_comp, Category.assoc]))
        (heq_whiskerRight_arrowExtNullhomotopy_map Θ F hCok f).symm rfl).trans ?_
    refine (heq_whiskerRight_comp _ _ _).symm.trans ?_
    refine (heq_whiskerRight_congr_eq rfl HEq.rfl hw).trans ?_
    refine (heq_whiskerRight_comp _ _ _).trans ?_
    refine (heq_whiskerRight_congr_eq
        (by rw [Category.assoc, arrowExtLeg_comp_map, ← Category.assoc, ← F.map_comp, ← g.w,
              F.map_comp, Category.assoc])
        (heq_whiskerRight_arrowExtNullhomotopy_map Θ F hCok g) rfl).trans ?_
    refine (heq_whiskerRight_whiskerLeft _ _ _).trans ?_
    exact heq_whiskerLeft_congr_eq rfl eqC.symm (heq_congr_eq _ _).symm
  obtain ⟨ψ, ⟨hψL, hψR⟩, huniq⟩ := hsL.2 (F.map p.hom ≫ x) φB φC hcompat
  refine ⟨ψ, ⟨(heq_of_eq hψL).trans (heq_congr_eq _ _),
      (heq_of_eq hψR).trans (heq_congr_eq _ _)⟩, fun ψ' ⟨hL, hR⟩ ↦ ?_⟩
  exact huniq ψ' ⟨eq_of_heq (hL.trans (heq_congr_eq _ _).symm),
    eq_of_heq (hR.trans (heq_congr_eq _ _).symm)⟩

/-- If a pushout square in `Arrow A` has its left component sent by `F` to a `Θ`-strong
pushout and its right component sent to a pushout in `B`, then `arrowExt Θ F hCok` sends the
pushout square to a pushout square in `B`. -/
theorem arrowExt_isPushout_of_isPushout {a b c p : Arrow A}
    {f : a ⟶ b} {g : a ⟶ c} {g' : b ⟶ p} {f' : c ⟶ p} (hp : IsPushout f g g' f')
    (hsL : Θ.IsStrongPushout (F.map f.left) (F.map g.left) (F.map g'.left) (F.map f'.left))
    (hpR : IsPushout (F.map f.right) (F.map g.right) (F.map g'.right) (F.map f'.right)) :
    IsPushout ((arrowExt Θ F hCok).toFunctor.map f) ((arrowExt Θ F hCok).toFunctor.map g)
      ((arrowExt Θ F hCok).toFunctor.map g') ((arrowExt Θ F hCok).toFunctor.map f') := by
  dsimp only [arrowExt_toFunctor]
  have hcomm : (arrowExtFunctor Θ F hCok).map f ≫ (arrowExtFunctor Θ F hCok).map g' =
      (arrowExtFunctor Θ F hCok).map g ≫ (arrowExtFunctor Θ F hCok).map f' := by
    rw [← (arrowExtFunctor Θ F hCok).map_comp, ← (arrowExtFunctor Θ F hCok).map_comp, hp.w]
  refine IsPushout.of_isColimit' ⟨hcomm⟩ (PushoutCocone.IsColimit.mk _ ?_ ?_ ?_ ?_)
  · intro s
    have hwR : F.map f.right ≫ arrowExtLeg Θ F hCok b ≫ s.inl =
        F.map g.right ≫ arrowExtLeg Θ F hCok c ≫ s.inr := by
      rw [← Category.assoc, ← arrowExtLeg_comp_map, Category.assoc, s.condition, ← Category.assoc,
        arrowExtLeg_comp_map, Category.assoc]
    let x := hpR.desc (arrowExtLeg Θ F hCok b ≫ s.inl) (arrowExtLeg Θ F hCok c ≫ s.inr) hwR
    let ψ := (pushout_compat_arrowExt Θ F hCok hsL s.condition x
      (hpR.inl_desc _ _ _) (hpR.inr_desc _ _ _)).choose
    exact (arrowExt_isStrongHomotopyCokernel Θ F hCok p).1.desc x ψ
  · intro s
    dsimp only
    have hwR : F.map f.right ≫ arrowExtLeg Θ F hCok b ≫ s.inl =
        F.map g.right ≫ arrowExtLeg Θ F hCok c ≫ s.inr := by
      rw [← Category.assoc, ← arrowExtLeg_comp_map, Category.assoc, s.condition, ← Category.assoc,
        arrowExtLeg_comp_map, Category.assoc]
    let x := hpR.desc (arrowExtLeg Θ F hCok b ≫ s.inl) (arrowExtLeg Θ F hCok c ≫ s.inr) hwR
    have hψL := (pushout_compat_arrowExt Θ F hCok hsL s.condition x
      (hpR.inl_desc _ _ _) (hpR.inr_desc _ _ _)).choose_spec.1.1
    refine homotopyCokernel_hom_ext (arrowExt_isStrongHomotopyCokernel Θ F hCok b).1 ?_ ?_
    · rw [← Category.assoc, arrowExtLeg_comp_map, Category.assoc,
        (arrowExt_isStrongHomotopyCokernel Θ F hCok p).1.comp_desc, hpR.inl_desc]
    · refine (heq_whiskerRight_comp _ _ _).trans ?_
      refine (heq_whiskerRight_congr_eq
          (by rw [Category.assoc, arrowExtLeg_comp_map, ← Category.assoc, ← F.map_comp, ← g'.w,
                F.map_comp, Category.assoc])
          (heq_whiskerRight_arrowExtNullhomotopy_map Θ F hCok g') rfl).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).trans ?_
      refine (heq_whiskerLeft_congr_eq rfl
          (by rw [Category.assoc, (arrowExt_isStrongHomotopyCokernel Θ F hCok p).1.comp_desc])
          ((arrowExt_isStrongHomotopyCokernel Θ F hCok p).1.heq_whiskerRight_desc _ _)).trans ?_
      exact hψL
  · intro s
    dsimp only
    have hwR : F.map f.right ≫ arrowExtLeg Θ F hCok b ≫ s.inl =
        F.map g.right ≫ arrowExtLeg Θ F hCok c ≫ s.inr := by
      rw [← Category.assoc, ← arrowExtLeg_comp_map, Category.assoc, s.condition, ← Category.assoc,
        arrowExtLeg_comp_map, Category.assoc]
    let x := hpR.desc (arrowExtLeg Θ F hCok b ≫ s.inl) (arrowExtLeg Θ F hCok c ≫ s.inr) hwR
    have hψR := (pushout_compat_arrowExt Θ F hCok hsL s.condition x
      (hpR.inl_desc _ _ _) (hpR.inr_desc _ _ _)).choose_spec.1.2
    refine homotopyCokernel_hom_ext (arrowExt_isStrongHomotopyCokernel Θ F hCok c).1 ?_ ?_
    · rw [← Category.assoc, arrowExtLeg_comp_map, Category.assoc,
        (arrowExt_isStrongHomotopyCokernel Θ F hCok p).1.comp_desc, hpR.inr_desc]
    · refine (heq_whiskerRight_comp _ _ _).trans ?_
      refine (heq_whiskerRight_congr_eq
          (by rw [Category.assoc, arrowExtLeg_comp_map, ← Category.assoc, ← F.map_comp, ← f'.w,
                F.map_comp, Category.assoc])
          (heq_whiskerRight_arrowExtNullhomotopy_map Θ F hCok f') rfl).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).trans ?_
      refine (heq_whiskerLeft_congr_eq rfl
          (by rw [Category.assoc, (arrowExt_isStrongHomotopyCokernel Θ F hCok p).1.comp_desc])
          ((arrowExt_isStrongHomotopyCokernel Θ F hCok p).1.heq_whiskerRight_desc _ _)).trans ?_
      exact hψR
  · intro s xbar hbarL hbarR
    dsimp only [arrowExtFunctor_obj] at xbar hbarL hbarR ⊢
    have hwR : F.map f.right ≫ arrowExtLeg Θ F hCok b ≫ s.inl =
        F.map g.right ≫ arrowExtLeg Θ F hCok c ≫ s.inr := by
      rw [← Category.assoc, ← arrowExtLeg_comp_map, Category.assoc, s.condition, ← Category.assoc,
        arrowExtLeg_comp_map, Category.assoc]
    let x := hpR.desc (arrowExtLeg Θ F hCok b ≫ s.inl) (arrowExtLeg Θ F hCok c ≫ s.inr) hwR
    have hxL : F.map g'.right ≫ x = arrowExtLeg Θ F hCok b ≫ s.inl := hpR.inl_desc _ _ _
    have hxR : F.map f'.right ≫ x = arrowExtLeg Θ F hCok c ≫ s.inr := hpR.inr_desc _ _ _
    have hbar_x : arrowExtLeg Θ F hCok p ≫ xbar = x := by
      refine hpR.hom_ext ?_ ?_
      · rw [← Category.assoc, ← arrowExtLeg_comp_map, Category.assoc, hbarL, hxL]
      · rw [← Category.assoc, ← arrowExtLeg_comp_map, Category.assoc, hbarR, hxR]
    refine (arrowExt_isStrongHomotopyCokernel Θ F hCok p).1.eq_desc hbar_x ?_
    have heq_bar : (F.map p.hom ≫ arrowExtLeg Θ F hCok p) ≫ xbar = F.map p.hom ≫ x := by
      rw [Category.assoc, hbar_x]
    have hψ := (pushout_compat_arrowExt Θ F hCok hsL s.condition x hxL hxR).choose_spec.1
    refine (heq_congr_eq heq_bar _).symm.trans <| heq_of_eq ?_
    refine isStrongPushout_hom_ext_nullhomotopy hsL (eq_of_heq ?_) (eq_of_heq ?_)
    · refine (heq_whiskerLeft_congr_eq rfl heq_bar.symm (heq_congr_eq _ _)).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).symm.trans ?_
      refine (heq_whiskerRight_congr_eq
          (Eq.symm (by rw [Category.assoc, arrowExtLeg_comp_map, ← Category.assoc, ← F.map_comp,
            ← g'.w, F.map_comp, Category.assoc]))
          (heq_whiskerRight_arrowExtNullhomotopy_map Θ F hCok g').symm rfl).trans ?_
      refine (heq_whiskerRight_comp _ _ _).symm.trans ?_
      refine (heq_whiskerRight_congr_eq rfl HEq.rfl hbarL).trans ?_
      exact hψ.1.symm
    · refine (heq_whiskerLeft_congr_eq rfl heq_bar.symm (heq_congr_eq _ _)).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).symm.trans ?_
      refine (heq_whiskerRight_congr_eq
          (Eq.symm (by rw [Category.assoc, arrowExtLeg_comp_map, ← Category.assoc, ← F.map_comp,
            ← f'.w, F.map_comp, Category.assoc]))
          (heq_whiskerRight_arrowExtNullhomotopy_map Θ F hCok f').symm rfl).trans ?_
      refine (heq_whiskerRight_comp _ _ _).symm.trans ?_
      refine (heq_whiskerRight_congr_eq rfl HEq.rfl hbarR).trans ?_
      exact hψ.2.symm

/-- Under reduced interchange, if a pushout square in `Arrow A` has both left and right
components sent by `F` to `Θ`-strong pushouts in `B`, then `arrowExt Θ F hCok` sends it to a
`Θ`-strong pushout in `B`. -/
theorem arrowExt_isStrongPushout_of_isPushout [IsReducedInterchange Θ] {a b c p : Arrow A}
    {f : a ⟶ b} {g : a ⟶ c} {g' : b ⟶ p} {f' : c ⟶ p} (hp : IsPushout f g g' f')
    (hsL : Θ.IsStrongPushout (F.map f.left) (F.map g.left) (F.map g'.left) (F.map f'.left))
    (hsR : Θ.IsStrongPushout (F.map f.right) (F.map g.right) (F.map g'.right) (F.map f'.right)) :
    Θ.IsStrongPushout ((arrowExt Θ F hCok).toFunctor.map f) ((arrowExt Θ F hCok).toFunctor.map g)
      ((arrowExt Θ F hCok).toFunctor.map g') ((arrowExt Θ F hCok).toFunctor.map f') := by
  dsimp only [arrowExt_toFunctor]
  refine ⟨arrowExt_isPushout_of_isPushout Θ F hCok hp hsL hsR.1, fun W x' α β hcompat ↦ ?_⟩
  dsimp only [arrowExtFunctor_obj] at x' α β hcompat ⊢
  let x : F.obj p.right ⟶ W := arrowExtLeg Θ F hCok p ≫ x'
  have eqB : F.map g'.right ≫ x =
      arrowExtLeg Θ F hCok b ≫ (arrowExtFunctor Θ F hCok).map g' ≫ x' := by
    rw [← Category.assoc, ← arrowExtLeg_comp_map, Category.assoc]
  have eqC : F.map f'.right ≫ x =
      arrowExtLeg Θ F hCok c ≫ (arrowExtFunctor Θ F hCok).map f' ≫ x' := by
    rw [← Category.assoc, ← arrowExtLeg_comp_map, Category.assoc]
  let α' : Θ.hom (F.map g'.right ≫ x) := Θ.congr eqB.symm (Θ.whiskerLeft (arrowExtLeg Θ F hCok b) α)
  let β' : Θ.hom (F.map f'.right ≫ x) := Θ.congr eqC.symm (Θ.whiskerLeft (arrowExtLeg Θ F hCok c) β)
  have hcompatR : HEq (Θ.whiskerLeft (F.map f.right) α') (Θ.whiskerLeft (F.map g.right) β') := by
    refine (heq_whiskerLeft_congr_eq rfl eqB (heq_congr_eq _ _)).trans ?_
    refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
    refine (heq_whiskerLeft_congr_eq (arrowExtLeg_comp_map Θ F hCok f).symm rfl HEq.rfl).trans ?_
    refine (heq_whiskerLeft_comp _ _ _).trans ?_
    refine (heq_whiskerLeft_congr_eq rfl
        (by rw [← Category.assoc, ← (arrowExtFunctor Θ F hCok).map_comp, hp.w,
              (arrowExtFunctor Θ F hCok).map_comp, Category.assoc]) hcompat).trans ?_
    refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
    refine (heq_whiskerLeft_congr_eq (arrowExtLeg_comp_map Θ F hCok g) rfl HEq.rfl).trans ?_
    refine (heq_whiskerLeft_comp _ _ _).trans ?_
    exact heq_whiskerLeft_congr_eq rfl eqC.symm (heq_congr_eq _ _).symm
  obtain ⟨ab, ⟨habL, habR⟩, _⟩ := hsR.2 x α' β' hcompatR
  have hcompat_p : HEq (Θ.whiskerLeft (F.map p.hom) ab)
      (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok p) x') := by
    refine (heq_of_eq ?_).trans (heq_congr_eq (Category.assoc _ _ _) _)
    refine isStrongPushout_hom_ext_nullhomotopy hsL (eq_of_heq ?_) (eq_of_heq ?_)
    · refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
      refine (heq_whiskerLeft_congr_eq
          (by rw [← F.map_comp, g'.w, F.map_comp]) rfl HEq.rfl).trans ?_
      refine (heq_whiskerLeft_comp _ _ _).trans ?_
      refine (heq_whiskerLeft_congr_eq rfl eqB
          ((heq_of_eq habL).trans (heq_congr_eq _ _))).trans ?_
      refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
      refine (heq_of_eq (whiskerRight_eq_whiskerLeft Θ
          (arrowExtNullhomotopy Θ F hCok b) α).symm).trans ?_
      refine (heq_whiskerRight_comp _ _ _).trans ?_
      refine (heq_whiskerRight_congr_eq
          (by rw [Category.assoc, arrowExtLeg_comp_map, ← Category.assoc, ← F.map_comp, ← g'.w,
                F.map_comp, Category.assoc])
          (heq_whiskerRight_arrowExtNullhomotopy_map Θ F hCok g') rfl).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).trans ?_
      exact heq_whiskerLeft_congr_eq rfl (Category.assoc _ _ _) (heq_congr_eq _ _).symm
    · refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
      refine (heq_whiskerLeft_congr_eq
          (by rw [← F.map_comp, f'.w, F.map_comp]) rfl HEq.rfl).trans ?_
      refine (heq_whiskerLeft_comp _ _ _).trans ?_
      refine (heq_whiskerLeft_congr_eq rfl eqC
          ((heq_of_eq habR).trans (heq_congr_eq _ _))).trans ?_
      refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
      refine (heq_of_eq (whiskerRight_eq_whiskerLeft Θ
          (arrowExtNullhomotopy Θ F hCok c) β).symm).trans ?_
      refine (heq_whiskerRight_comp _ _ _).trans ?_
      refine (heq_whiskerRight_congr_eq
          (by rw [Category.assoc, arrowExtLeg_comp_map, ← Category.assoc, ← F.map_comp, ← f'.w,
                F.map_comp, Category.assoc])
          (heq_whiskerRight_arrowExtNullhomotopy_map Θ F hCok f') rfl).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).trans ?_
      exact heq_whiskerLeft_congr_eq rfl (Category.assoc _ _ _) (heq_congr_eq _ _).symm
  let η : Θ.hom x' := (arrowExt_isStrongHomotopyCokernel Θ F hCok p).descHom x' ab hcompat_p
  have hη_eq : Θ.whiskerLeft (arrowExtLeg Θ F hCok p) η = ab :=
    (arrowExt_isStrongHomotopyCokernel Θ F hCok p).whiskerLeft_descHom x' ab hcompat_p
  refine ⟨η, ⟨?_, ?_⟩, fun η' ⟨hη'L, hη'R⟩ ↦ ?_⟩
  · refine strongHomotopyCokernel_nullhomotopy_ext
      (arrowExt_isStrongHomotopyCokernel Θ F hCok b) (eq_of_heq ?_)
    exact (heq_whiskerLeft_comp _ _ _).symm.trans <|
      (heq_whiskerLeft_congr_eq (arrowExtLeg_comp_map Θ F hCok g') rfl HEq.rfl).trans <|
      (heq_whiskerLeft_comp _ _ _).trans <|
      (heq_whiskerLeft_congr_eq rfl rfl (heq_of_eq hη_eq)).trans <|
      (heq_of_eq habL).trans (heq_congr_eq _ _)
  · refine strongHomotopyCokernel_nullhomotopy_ext
      (arrowExt_isStrongHomotopyCokernel Θ F hCok c) (eq_of_heq ?_)
    exact (heq_whiskerLeft_comp _ _ _).symm.trans <|
      (heq_whiskerLeft_congr_eq (arrowExtLeg_comp_map Θ F hCok f') rfl HEq.rfl).trans <|
      (heq_whiskerLeft_comp _ _ _).trans <|
      (heq_whiskerLeft_congr_eq rfl rfl (heq_of_eq hη_eq)).trans <|
      (heq_of_eq habR).trans (heq_congr_eq _ _)
  · refine (arrowExt_isStrongHomotopyCokernel Θ F hCok p).eq_descHom ?_
    refine isStrongPushout_hom_ext_nullhomotopy hsR (eq_of_heq ?_) (eq_of_heq ?_)
    · exact (heq_whiskerLeft_comp _ _ _).symm.trans <|
        (heq_whiskerLeft_congr_eq (arrowExtLeg_comp_map Θ F hCok g').symm rfl HEq.rfl).trans <|
        (heq_whiskerLeft_comp _ _ _).trans <|
        (heq_whiskerLeft_congr_eq rfl rfl (heq_of_eq hη'L)).trans <|
        (heq_congr_eq _ _).symm.trans (heq_of_eq habL).symm
    · exact (heq_whiskerLeft_comp _ _ _).symm.trans <|
        (heq_whiskerLeft_congr_eq (arrowExtLeg_comp_map Θ F hCok f').symm rfl HEq.rfl).trans <|
        (heq_whiskerLeft_comp _ _ _).trans <|
        (heq_whiskerLeft_congr_eq rfl rfl (heq_of_eq hη'R)).trans <|
        (heq_congr_eq _ _).symm.trans (heq_of_eq habR).symm

private lemma isStrongPushout_map_of_hColim
    (hColim : ∀ (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ A)
      {c : Cocone K}, IsColimit c → IsStrongColimit Θ (F.mapCocone c))
    {W X Y P : A} {f : W ⟶ X} {g : W ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P}
    (hp : IsPushout f g inl inr) :
    Θ.IsStrongPushout (F.map f) (F.map g) (F.map inl) (F.map inr) := by
  have hs := hColim WalkingSpan (span f g) hp.isColimit
  let e : (span f g ⋙ F) ≅ span (F.map f) (F.map g) := diagramIsoSpan (span f g ⋙ F)
  let cF : PushoutCocone (F.map f) (F.map g) :=
    PushoutCocone.mk (F.map inl) (F.map inr) (by simp only [← F.map_comp, hp.w])
  have hc : cF ≅ (Cocone.precompose e.inv).obj (F.mapCocone (PushoutCocone.mk inl inr hp.w)) :=
    Cocone.ext (Iso.refl _) (by rintro (_ | (_ | _)) <;> simp [e, cF])
  exact (isStrongColimit_pushoutCocone_iff Θ (F.map f) (F.map g) (F.map inl) (F.map inr)
    (by simp only [← F.map_comp, hp.w])).1 (IsStrongColimit.of_natIso e hc hs)

/-- Under `[HasFiniteColimits A]`, `[IsReducedInterchange Θ]`, strongness of images
of finite colimits under `F`, and existence of strong `Θ`-cokernels on images of arrows,
`arrowExt Θ F hCok` sends every finite colimit cocone in `Arrow A` to a `Θ`-strong colimit in `B`.
-/
theorem arrowExt_isStrongColimit [HasFiniteColimits A] [IsReducedInterchange Θ]
    (hColim : ∀ (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ A)
      {c : Cocone K}, IsColimit c → IsStrongColimit Θ (F.mapCocone c)) :
    ∀ {J : Type w'} [SmallCategory J] [FinCategory J] (K : J ⥤ Arrow A)
      {c : Cocone K}, IsColimit c →
      IsStrongColimit Θ ((arrowExt Θ F hCok).toFunctor.mapCocone c) := by
  have hsInitF0 := hColim (Discrete.{0} PEmpty) (Functor.empty.{0} A) (colimit.isColimit _)
  let hInitF : IsInitial (F.obj (⊥_ A)) := (isColimitEquivIsInitialOfIsEmpty B _) hsInitF0.1.some
  have hsInitF : IsStrongInitial Θ hInitF := IsStrongColimit.isStrongInitial_of_isEmpty hsInitF0
  have hInitΓ : IsInitial ((gammaFunctor A).obj (⊥_ A)) :=
    IsInitial.ofUniqueHom
      (fun y ↦ Arrow.homMk (initial.to y.left) (initial.to y.right) (initial.hom_ext _ _))
      (fun y m ↦ Arrow.hom_ext _ _ (initial.hom_ext _ _) (initial.hom_ext _ _))
  let eInitArr : (gammaFunctor A).obj (⊥_ A) ≅ ⊥_ (Arrow A) :=
    hInitΓ.uniqueUpToIso initialIsInitial
  let eInitObj : (arrowExt Θ F hCok).toFunctor.obj (⊥_ (Arrow A)) ≅ F.obj (⊥_ A) :=
    ((arrowExt Θ F hCok).toFunctor.mapIso eInitArr.symm).trans
      ((gammaCompArrowExtIso Θ F hInitF hsInitF hCok).app (⊥_ A))
  have hInitHat : IsInitial ((arrowExt Θ F hCok).toFunctor.obj (⊥_ (Arrow A))) :=
    hInitF.ofIso eInitObj.symm
  have : PreservesColimitsOfShape (Discrete.{0} PEmpty) (arrowExt Θ F hCok).toFunctor := by
    refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
    let e0 : ⊥_ (Arrow A) ≅ c.pt :=
      initialIsInitial.uniqueUpToIso ((isColimitEquivIsInitialOfIsEmpty (Arrow A) c) hc)
    exact ⟨(isColimitEquivIsInitialOfIsEmpty B _).symm
      (hInitHat.ofIso ((arrowExt Θ F hCok).toFunctor.mapIso e0))⟩
  have hsInitHat : IsStrongInitial Θ
      (isColimitOfHasInitialOfPreservesColimit (arrowExt Θ F hCok).toFunctor) :=
    (isStrongInitial_iff_of_iso hInitF _ eInitObj.symm).1 hsInitF
  intro J _ _ K c hc
  exact isStrongColimit_mapCocone_of_preserves_initial_pushout Θ (arrowExt Θ F hCok).toFunctor
    hsInitHat
    (fun _ _ _ f g ↦
      let hp := IsPushout.of_hasPushout f g
      arrowExt_isStrongPushout_of_isPushout Θ F hCok hp
        (isStrongPushout_map_of_hColim Θ F hColim (hp.map Arrow.leftFunc))
        (isStrongPushout_map_of_hColim Θ F hColim (hp.map Arrow.rightFunc)))
    K hc

/-- `arrowExt Θ F hCok` preserves finite colimits when `F` sends finite colimits to `Θ`-strong
colimits. -/
theorem arrowExt_preservesFiniteColimits [HasFiniteColimits A] [IsReducedInterchange Θ]
    (hColim : ∀ (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ A)
      {c : Cocone K}, IsColimit c → IsStrongColimit Θ (F.mapCocone c)) :
    PreservesFiniteColimits (arrowExt Θ F hCok).toFunctor :=
  preservesFiniteColimits_of_isStrongColimit Θ (arrowExt Θ F hCok).toFunctor
    (fun _ _ _ K _ hc ↦ arrowExt_isStrongColimit Θ F hCok hColim K hc)

include hCok in
/-- Universal extension of a functor `F : A ⥤ B` along `Γ : A ⥤ Arrow A`: if `A` has finite
colimits, `(B, Θ)` satisfies reduced interchange, `F` sends finite colimits to `Θ`-strong colimits,
and every `F.map a` admits a strong `Θ`-cokernel, then there exists an essentially unique morphism
`Fhat : (Arrow A, Θ_Δ) → (B, Θ)` sending `Θ_Δ`-cokernels to strong `Θ`-cokernels with
`gammaFunctor A ⋙ Fhat.toFunctor ≅ F`; moreover, `Fhat` sends finite colimits to `Θ`-strong
colimits. -/
theorem propExt [HasFiniteColimits A] [IsReducedInterchange Θ]
    (hColim : ∀ (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ A)
      {c : Cocone K}, IsColimit c → IsStrongColimit Θ (F.mapCocone c)) :
    ∃ (Fhat : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
      (eF : gammaFunctor A ⋙ Fhat.toFunctor ≅ F),
      SendsHomotopyCokernelsToStrong Fhat ∧
      (∀ (J : Type w') [SmallCategory J] [FinCategory J] (K : J ⥤ Arrow A)
        {c : Cocone K}, IsColimit c → IsStrongColimit Θ (Fhat.toFunctor.mapCocone c)) ∧
      (∀ (M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
        (eM : gammaFunctor A ⋙ M.toFunctor ≅ F),
        PreservesHomotopyCokernels M →
          ∃! α : Fhat ≅ M,
            Functor.whiskerLeft (gammaFunctor A) α.hom.toNatTrans ≫ eM.hom = eF.hom) := by
  have hsInitF0 := hColim (Discrete.{0} PEmpty) (Functor.empty.{0} A) (colimit.isColimit _)
  let hInitF : IsInitial (F.obj (⊥_ A)) := (isColimitEquivIsInitialOfIsEmpty B _) hsInitF0.1.some
  have hsInitF : IsStrongInitial Θ hInitF := IsStrongColimit.isStrongInitial_of_isEmpty hsInitF0
  refine ⟨arrowExt Θ F hCok, gammaCompArrowExtIso Θ F hInitF hsInitF hCok,
    arrowExt_sendsHomotopyCokernelsToStrong Θ F hCok
      (fun _ _ _ f g ↦ isStrongPushout_map_of_hColim Θ F hColim (IsPushout.of_hasPushout f g)),
    fun _ _ _ K _ hc ↦ arrowExt_isStrongColimit Θ F hCok hColim K hc,
    fun M eM hM ↦ existsUnique_arrowExt_iso Θ F hInitF hsInitF hCok M hM eM⟩

end FiniteColimitPreservation

end Papers.arxiv_2310_00279
