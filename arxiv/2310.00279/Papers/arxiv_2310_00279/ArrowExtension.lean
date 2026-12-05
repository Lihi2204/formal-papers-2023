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

public import Papers.arxiv_2310_00279.StrongColimitTransfer

/-!
# Universal Extension of Functors Along `Γ : A → Arrow A`

This module formalizes the construction and essential uniqueness parts of Section 4 of
*Completion under strong homotopy cokernels* (Enrico M. Vitale, `arXiv:2310.00279`) under standard
Lean axioms:

- homotopy cokernel preservation predicates `PreservesHomotopyCokernels` and
  `SendsHomotopyCokernelsToStrong` on `NullhomotopyFunctor`, with isomorphism invariance;
- Step 1: construction of `arrowExt : (Arrow A, Θ_Δ) → (B, Θ)` (`\widehat{F}`) choosing strong
  `Θ`-cokernels (`arrowExtObj`, `arrowExtLeg`, `arrowExtNullhomotopy`, `arrowExtFunctor`,
  `arrowExt`);
- Steps 5 and 2: the extension isomorphism `gammaCompArrowExtIso : Γ ⋙ \widehat{F} ≅ F` and
  2-categorical essential uniqueness (`arrowExtIsoOfPreservesHomotopyCokernels`,
  `whiskerLeft_gamma_arrowExtIsoOfPreserves`, `existsUnique_arrowExt_iso`).

Steps 3, 4, 6, 7 (strong homotopy cokernel preservation, strong finite colimit preservation, and
the bundled universal extension theorem `propExt`) are formalized in
`Papers.arxiv_2310_00279.ArrowExtensionColimits`.

## Main declarations

- `Papers.arxiv_2310_00279.PreservesHomotopyCokernels`,
  `Papers.arxiv_2310_00279.SendsHomotopyCokernelsToStrong`,
  `Papers.arxiv_2310_00279.preservesHomotopyCokernels_of_iso`,
  `Papers.arxiv_2310_00279.sendsHomotopyCokernelsToStrong_of_iso`
- `Papers.arxiv_2310_00279.arrowExtObj`, `arrowExtLeg`, `arrowExtNullhomotopy`,
  `arrowExt_isStrongHomotopyCokernel`, `arrowExtFunctor`, `arrowExt`
- `Papers.arxiv_2310_00279.gammaCompArrowExtIso`,
  `Papers.arxiv_2310_00279.arrowExtIsoOfPreservesHomotopyCokernels`,
  `Papers.arxiv_2310_00279.whiskerLeft_gamma_arrowExtIsoOfPreserves`,
  `Papers.arxiv_2310_00279.existsUnique_arrowExt_iso`

## Source correspondence

Corresponds to `main.tex` (`\label{SecUniv1}`, `arXiv:2310.00279`):
- `\label{PropExt}` (Step 1) -> `arrowExtObj`, `arrowExtLeg`, `arrowExtNullhomotopy`,
  `arrowExtFunctor`, `arrowExt`
- `\label{PropExt}` (Steps 2 & 5) -> `gammaCompArrowExtIso`,
  `arrowExtIsoOfPreservesHomotopyCokernels`, `whiskerLeft_gamma_arrowExtIsoOfPreserves`,
  `existsUnique_arrowExt_iso`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_00279

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

/-! ## Homotopy cokernel preservation predicates -/

section PreservationPredicates

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
variable {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}

private lemma heq_mapNullhomotopy_of_heq (M : NullhomotopyFunctor Θ₁ Θ₂)
    {X Y : A} {g₁ g₂ : X ⟶ Y} (hg : g₁ = g₂) {φ₁ : Θ₁.hom g₁} {φ₂ : Θ₁.hom g₂}
    (hφ : HEq φ₁ φ₂) : HEq (M.mapNullhomotopy φ₁) (M.mapNullhomotopy φ₂) := by
  subst hg
  cases eq_of_heq hφ
  rfl

private lemma isHomotopyCokernel_congr_eq {X Y Q : B} {g₁ g₂ : X ⟶ Y} {q₁ q₂ : Y ⟶ Q}
    {θ₁ : Θ₂.hom (g₁ ≫ q₁)} (hc : Θ₂.IsHomotopyCokernel g₁ q₁ θ₁) (hg : g₁ = g₂) (hq : q₁ = q₂)
    {θ₂ : Θ₂.hom (g₂ ≫ q₂)} (hθ : HEq θ₁ θ₂) :
    Θ₂.IsHomotopyCokernel g₂ q₂ θ₂ := by
  subst hg hq
  cases eq_of_heq hθ
  exact hc

private lemma isHomotopyCokernel_of_iso_mid {X Y Y' Q : B} {g : X ⟶ Y} {q : Y ⟶ Q}
    {θ : Θ₂.hom (g ≫ q)} (hc : Θ₂.IsHomotopyCokernel g q θ) (e : Y ≅ Y') :
    Θ₂.IsHomotopyCokernel (g ≫ e.hom) (e.inv ≫ q) (Θ₂.congr (by simp) θ) := by
  intro Z h ψ
  let ψ' : Θ₂.hom (g ≫ e.hom ≫ h) := Θ₂.congr (Category.assoc g e.hom h) ψ
  refine ⟨hc.desc (e.hom ≫ h) ψ', ⟨by simp, ?_⟩, fun u ⟨hu, hθ⟩ ↦ ?_⟩
  · exact (heq_whiskerRight_congr_eq (by simp) (heq_congr_eq _ _) rfl).trans <|
      (hc.heq_whiskerRight_desc _ _).trans (heq_congr_eq _ _)
  · refine hc.eq_desc ((e.inv_comp_eq).1 (by simpa [Category.assoc] using hu)) ?_
    exact (heq_whiskerRight_congr_eq (by simp) (heq_congr_eq _ _) rfl).symm.trans <|
      hθ.trans (heq_congr_eq _ _).symm

/-- A morphism `M : NullhomotopyFunctor Θ₁ Θ₂` preserves homotopy cokernels if it sends every
`Θ₁`-homotopy cokernel to a `Θ₂`-homotopy cokernel. -/
def PreservesHomotopyCokernels (M : NullhomotopyFunctor Θ₁ Θ₂) : Prop :=
  ∀ ⦃X Y Q : A⦄ {g : X ⟶ Y} {q : Y ⟶ Q} {θ : Θ₁.hom (g ≫ q)},
    Θ₁.IsHomotopyCokernel g q θ →
      Θ₂.IsHomotopyCokernel (M.toFunctor.map g) (M.toFunctor.map q)
        (Θ₂.congr (M.toFunctor.map_comp g q) (M.mapNullhomotopy θ))

lemma preservesHomotopyCokernels_def (M : NullhomotopyFunctor Θ₁ Θ₂) :
    PreservesHomotopyCokernels M =
      (∀ ⦃X Y Q : A⦄ {g : X ⟶ Y} {q : Y ⟶ Q} {θ : Θ₁.hom (g ≫ q)},
        Θ₁.IsHomotopyCokernel g q θ →
          Θ₂.IsHomotopyCokernel (M.toFunctor.map g) (M.toFunctor.map q)
            (Θ₂.congr (M.toFunctor.map_comp g q) (M.mapNullhomotopy θ))) := rfl

lemma preservesHomotopyCokernels_iff (M : NullhomotopyFunctor Θ₁ Θ₂) :
    PreservesHomotopyCokernels M ↔
      ∀ ⦃X Y Q : A⦄ {g : X ⟶ Y} {q : Y ⟶ Q} {θ : Θ₁.hom (g ≫ q)},
        Θ₁.IsHomotopyCokernel g q θ →
          Θ₂.IsHomotopyCokernel (M.toFunctor.map g) (M.toFunctor.map q)
            (Θ₂.congr (M.toFunctor.map_comp g q) (M.mapNullhomotopy θ)) := Iff.rfl

/-- A morphism `M : NullhomotopyFunctor Θ₁ Θ₂` sends homotopy cokernels to strong homotopy
cokernels if it sends every `Θ₁`-homotopy cokernel to a strong `Θ₂`-homotopy cokernel. -/
def SendsHomotopyCokernelsToStrong (M : NullhomotopyFunctor Θ₁ Θ₂) : Prop :=
  ∀ ⦃X Y Q : A⦄ {g : X ⟶ Y} {q : Y ⟶ Q} {θ : Θ₁.hom (g ≫ q)},
    Θ₁.IsHomotopyCokernel g q θ →
      Θ₂.IsStrongHomotopyCokernel (M.toFunctor.map g) (M.toFunctor.map q)
        (Θ₂.congr (M.toFunctor.map_comp g q) (M.mapNullhomotopy θ))

lemma sendsHomotopyCokernelsToStrong_def (M : NullhomotopyFunctor Θ₁ Θ₂) :
    SendsHomotopyCokernelsToStrong M =
      (∀ ⦃X Y Q : A⦄ {g : X ⟶ Y} {q : Y ⟶ Q} {θ : Θ₁.hom (g ≫ q)},
        Θ₁.IsHomotopyCokernel g q θ →
          Θ₂.IsStrongHomotopyCokernel (M.toFunctor.map g) (M.toFunctor.map q)
            (Θ₂.congr (M.toFunctor.map_comp g q) (M.mapNullhomotopy θ))) := rfl

lemma sendsHomotopyCokernelsToStrong_iff (M : NullhomotopyFunctor Θ₁ Θ₂) :
    SendsHomotopyCokernelsToStrong M ↔
      ∀ ⦃X Y Q : A⦄ {g : X ⟶ Y} {q : Y ⟶ Q} {θ : Θ₁.hom (g ≫ q)},
        Θ₁.IsHomotopyCokernel g q θ →
          Θ₂.IsStrongHomotopyCokernel (M.toFunctor.map g) (M.toFunctor.map q)
            (Θ₂.congr (M.toFunctor.map_comp g q) (M.mapNullhomotopy θ)) := Iff.rfl

/-- Sending homotopy cokernels to strong homotopy cokernels implies preserving homotopy cokernels.
-/
theorem SendsHomotopyCokernelsToStrong.preservesHomotopyCokernels
    {M : NullhomotopyFunctor Θ₁ Θ₂} (hM : SendsHomotopyCokernelsToStrong M) :
    PreservesHomotopyCokernels M :=
  fun _ _ _ _ _ _ hc ↦ (hM hc).1

private def natIsoOfNullhomotopyIso {M N : NullhomotopyFunctor Θ₁ Θ₂} (e : M ≅ N) :
    M.toFunctor ≅ N.toFunctor where
  hom := e.hom.toNatTrans
  inv := e.inv.toNatTrans
  hom_inv_id := congrArg NullhomotopyNatTrans.toNatTrans e.hom_inv_id
  inv_hom_id := congrArg NullhomotopyNatTrans.toNatTrans e.inv_hom_id

private lemma heq_iso_transport_nullhomotopy {M N : NullhomotopyFunctor Θ₁ Θ₂} (e : M ≅ N)
    {X Y Q : A} {g : X ⟶ Y} {q : Y ⟶ Q} (θ : Θ₁.hom (g ≫ q)) :
    let eN := natIsoOfNullhomotopyIso e
    HEq (Θ₂.whiskerRight (Θ₂.whiskerLeft (eN.inv.app X) (M.mapNullhomotopy θ)) (eN.hom.app Q))
      (N.mapNullhomotopy θ) := by
  intro eN
  have hnat : HEq (Θ₂.whiskerLeft (eN.hom.app X) (N.mapNullhomotopy θ))
      (Θ₂.whiskerRight (M.mapNullhomotopy θ) (eN.hom.app Q)) := by
    change HEq (Θ₂.whiskerLeft (e.hom.toNatTrans.app X) (N.mapNullhomotopy θ))
      (Θ₂.whiskerRight (M.mapNullhomotopy θ) (e.hom.toNatTrans.app Q))
    rw [e.hom.naturality_nullhomotopy θ]
    exact heq_congr_eq _ _
  exact (heq_whiskerRight_whiskerLeft (eN.inv.app X) (M.mapNullhomotopy θ) (eN.hom.app Q)).trans <|
    (heq_whiskerLeft_congr_eq rfl (e.hom.toNatTrans.naturality (g ≫ q)) hnat.symm).trans
      (whiskerLeft_iso_cancel (eN.inv_hom_id_app X) (N.mapNullhomotopy θ))

/-- `PreservesHomotopyCokernels` is invariant under isomorphisms in `NullhomotopyFunctor Θ₁ Θ₂`. -/
theorem preservesHomotopyCokernels_of_iso {M N : NullhomotopyFunctor Θ₁ Θ₂} (e : M ≅ N)
    (hM : PreservesHomotopyCokernels M) : PreservesHomotopyCokernels N := by
  intro X Y Q g q θ hc
  let eN := natIsoOfNullhomotopyIso e
  have h1 := ((hM hc).of_iso_left (eN.app X).symm)
  have h2 := isHomotopyCokernel_of_iso_mid h1 (eN.app Y)
  have h3 := h2.of_iso_right (eN.app Q)
  have hg : (eN.inv.app X ≫ M.toFunctor.map g) ≫ eN.hom.app Y = N.toFunctor.map g := by
    rw [Category.assoc, eN.hom.naturality g, ← Category.assoc, eN.inv_hom_id_app X,
      Category.id_comp]
  have hq : (eN.inv.app Y ≫ M.toFunctor.map q) ≫ eN.hom.app Q = N.toFunctor.map q := by
    simp [Category.assoc]
  refine isHomotopyCokernel_congr_eq h3 hg hq ?_
  exact (heq_congr_eq _ _).trans <|
    (heq_whiskerRight_congr_eq (by simp [Category.assoc])
      ((heq_congr_eq _ _).trans <| (heq_congr_eq _ _).trans <|
        heq_whiskerLeft_congr_eq rfl (M.toFunctor.map_comp g q).symm (heq_congr_eq _ _)) rfl).trans
      ((heq_iso_transport_nullhomotopy e θ).trans (heq_congr_eq _ _).symm)

/-- `SendsHomotopyCokernelsToStrong` is invariant under isomorphisms in
`NullhomotopyFunctor Θ₁ Θ₂`. -/
theorem sendsHomotopyCokernelsToStrong_of_iso {M N : NullhomotopyFunctor Θ₁ Θ₂} (e : M ≅ N)
    (hM : SendsHomotopyCokernelsToStrong M) : SendsHomotopyCokernelsToStrong N := by
  intro X Y Q g q θ hc
  let eN := natIsoOfNullhomotopyIso e
  have h1 := ((hM hc).of_iso_left (eN.app X).symm)
  have h2 := isStrongHomotopyCokernel_of_iso_mid h1 (eN.app Y)
  have h3 := h2.of_iso_right (eN.app Q)
  have hg : (eN.inv.app X ≫ M.toFunctor.map g) ≫ eN.hom.app Y = N.toFunctor.map g := by
    rw [Category.assoc, eN.hom.naturality g, ← Category.assoc, eN.inv_hom_id_app X,
      Category.id_comp]
  have hq : (eN.inv.app Y ≫ M.toFunctor.map q) ≫ eN.hom.app Q = N.toFunctor.map q := by
    simp [Category.assoc]
  refine isStrongHomotopyCokernel_congr_eq h3 hg hq ?_
  exact (heq_congr_eq _ _).trans <|
    (heq_whiskerRight_congr_eq (by simp [Category.assoc])
      ((heq_congr_eq _ _).trans <| (heq_congr_eq _ _).trans <|
        heq_whiskerLeft_congr_eq rfl (M.toFunctor.map_comp g q).symm (heq_congr_eq _ _)) rfl).trans
      ((heq_iso_transport_nullhomotopy e θ).trans (heq_congr_eq _ _).symm)

end PreservationPredicates

/-! ## Step 1: Construction of `arrowExt` (`\widehat{F}`) -/

section Construction

universe w v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
variable (Θ : NullhomotopyStructure.{w} B) (F : A ⥤ B)
variable (hCok : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
  ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map a ≫ q)),
    Θ.IsStrongHomotopyCokernel (F.map a) q θ)

/-- The underlying functor `Arrow A ⥤ B` of the universal extension `\widehat{F}`. -/
noncomputable def arrowExtFunctor : Arrow A ⥤ B where
  obj a := (hCok a.hom).choose
  map {a b} sq :=
    homotopyCokernelMap
      (by rw [← F.map_comp, ← F.map_comp, sq.w] : F.map sq.left ≫ F.map b.hom =
        F.map a.hom ≫ F.map sq.right)
      (hCok a.hom).choose_spec.choose_spec.choose_spec.1
      (hCok b.hom).choose_spec.choose_spec.choose
  map_id a := by
    refine (eq_homotopyCokernelMap _ (hCok a.hom).choose_spec.choose_spec.choose_spec.1 _
      (by simp) ?_).symm
    exact (heq_whiskerRight_id _).trans <|
      (heq_whiskerLeft_id _).symm.trans
        (heq_whiskerLeft_congr_eq (F.map_id a.left).symm rfl HEq.rfl)
  map_comp {a b c} sq₁ sq₂ := by
    refine (eq_homotopyCokernelMap _ (hCok a.hom).choose_spec.choose_spec.choose_spec.1 _
      ?_ ?_).symm
    · rw [← Category.assoc, comp_homotopyCokernelMap, Category.assoc, comp_homotopyCokernelMap,
        ← Category.assoc, ← F.map_comp]; rfl
    · exact (heq_whiskerRight_comp _ _ _).trans <|
        (heq_whiskerRight_congr_eq
          (by rw [Category.assoc, comp_homotopyCokernelMap, ← Category.assoc, ← F.map_comp,
                ← sq₁.w, F.map_comp, Category.assoc])
          (heq_whiskerRight_homotopyCokernelMap _ _ _) rfl).trans <|
        (heq_whiskerRight_whiskerLeft _ _ _).trans <|
        (heq_whiskerLeft_congr_eq rfl
          (by rw [Category.assoc, comp_homotopyCokernelMap, ← Category.assoc, ← F.map_comp,
                ← sq₂.w, F.map_comp, Category.assoc])
          (heq_whiskerRight_homotopyCokernelMap _ _ _)).trans <|
        (heq_whiskerLeft_comp _ _ _).symm.trans
          (heq_whiskerLeft_congr_eq (F.map_comp sq₁.left sq₂.left).symm rfl HEq.rfl)

/-- Chosen strong `Θ`-homotopy cokernel object of `F.map a.hom` for `a : Arrow A`. -/
noncomputable abbrev arrowExtObj (a : Arrow A) : B := (arrowExtFunctor Θ F hCok).obj a

/-- Chosen cokernel leg `F.obj a.right ⟶ arrowExtObj Θ F hCok a`. -/
noncomputable def arrowExtLeg (a : Arrow A) : F.obj a.right ⟶ arrowExtObj Θ F hCok a :=
  (hCok a.hom).choose_spec.choose

/-- Chosen structural nullhomotopy on `F.map a.hom ≫ arrowExtLeg Θ F hCok a`. -/
noncomputable def arrowExtNullhomotopy (a : Arrow A) :
    Θ.hom (F.map a.hom ≫ arrowExtLeg Θ F hCok a) :=
  (hCok a.hom).choose_spec.choose_spec.choose

/-- The chosen data `(arrowExtObj, arrowExtLeg, arrowExtNullhomotopy)` forms a strong
`Θ`-homotopy cokernel of `F.map a.hom`. -/
theorem arrowExt_isStrongHomotopyCokernel (a : Arrow A) :
    Θ.IsStrongHomotopyCokernel (F.map a.hom) (arrowExtLeg Θ F hCok a)
      (arrowExtNullhomotopy Θ F hCok a) :=
  (hCok a.hom).choose_spec.choose_spec.choose_spec

lemma arrowExtFunctor_obj (a : Arrow A) :
    (arrowExtFunctor Θ F hCok).obj a = arrowExtObj Θ F hCok a := rfl

@[reassoc (attr := simp)]
lemma arrowExtLeg_comp_map {a b : Arrow A} (sq : a ⟶ b) :
    arrowExtLeg Θ F hCok a ≫ (arrowExtFunctor Θ F hCok).map sq =
      F.map sq.right ≫ arrowExtLeg Θ F hCok b :=
  comp_homotopyCokernelMap (by rw [← F.map_comp, ← F.map_comp, sq.w])
    (arrowExt_isStrongHomotopyCokernel Θ F hCok a).1 (arrowExtNullhomotopy Θ F hCok b)

lemma heq_whiskerRight_arrowExtNullhomotopy_map {a b : Arrow A} (sq : a ⟶ b) :
    HEq (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok a) ((arrowExtFunctor Θ F hCok).map sq))
      (Θ.whiskerLeft (F.map sq.left) (arrowExtNullhomotopy Θ F hCok b)) :=
  heq_whiskerRight_homotopyCokernelMap (by rw [← F.map_comp, ← F.map_comp, sq.w])
    (arrowExt_isStrongHomotopyCokernel Θ F hCok a).1 (arrowExtNullhomotopy Θ F hCok b)

/-- The extension `arrowExt : (Arrow A, Θ_Δ) → (B, Θ)` (`\widehat{F}`) of `F : A ⥤ B` along `Γ`,
constructed by choosing strong `Θ`-homotopy cokernels on objects, induced cokernel maps on arrows,
and induced diagonal nullhomotopies on `Θ_Δ`-nullhomotopies. -/
noncomputable def arrowExt : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ where
  toFunctor := arrowExtFunctor Θ F hCok
  mapNullhomotopy {a b sq} φ :=
    strongHomotopyCokernelMapNullhomotopy
      (by rw [← F.map_comp, ← F.map_comp, sq.w])
      (arrowExt_isStrongHomotopyCokernel Θ F hCok a)
      (arrowExtNullhomotopy Θ F hCok b)
      (F.map φ.1)
      (by rw [← F.map_comp, φ.2.1])
      (by rw [← F.map_comp, φ.2.2])
  map_whisker {w x y z sq} sq₁ φ sq₂ := by
    refine (eq_strongHomotopyCokernelMapNullhomotopy _
      (arrowExt_isStrongHomotopyCokernel Θ F hCok w)
      (arrowExtNullhomotopy Θ F hCok z) _ _ _ ?_).symm
    have hcomp : ((arrowExtFunctor Θ F hCok).map sq₁ ≫
        (arrowExtFunctor Θ F hCok).map sq ≫ (arrowExtFunctor Θ F hCok).map sq₂) =
        (arrowExtFunctor Θ F hCok).map (sq₁ ≫ sq ≫ sq₂) := by simp
    refine (heq_whiskerLeft_congr_eq rfl hcomp.symm (heq_congr_eq _ _)).trans ?_
    let φhat : Θ.hom ((arrowExtFunctor Θ F hCok).map sq) :=
      strongHomotopyCokernelMapNullhomotopy
        (by rw [← F.map_comp, ← F.map_comp, sq.w])
        (arrowExt_isStrongHomotopyCokernel Θ F hCok x)
        (arrowExtNullhomotopy Θ F hCok y) (F.map φ.1)
        (by rw [← F.map_comp, φ.2.1]) (by rw [← F.map_comp, φ.2.2])
    have hφ : HEq (Θ.whiskerLeft (arrowExtLeg Θ F hCok x) φhat)
        (Θ.whiskerLeft (F.map φ.1) (arrowExtNullhomotopy Θ F hCok y)) :=
      heq_whiskerLeft_strongHomotopyCokernelMapNullhomotopy
        (by rw [← F.map_comp, ← F.map_comp, sq.w])
        (arrowExt_isStrongHomotopyCokernel Θ F hCok x)
        (arrowExtNullhomotopy Θ F hCok y) (F.map φ.1)
        (by rw [← F.map_comp, φ.2.1]) (by rw [← F.map_comp, φ.2.2])
    have hw_eq : Θ.whisker ((arrowExtFunctor Θ F hCok).map sq₁) φhat
        ((arrowExtFunctor Θ F hCok).map sq₂) =
        Θ.whiskerLeft ((arrowExtFunctor Θ F hCok).map sq₁)
          (Θ.whiskerRight φhat ((arrowExtFunctor Θ F hCok).map sq₂)) :=
      Θ.whisker_eq_whiskerLeft_whiskerRight _ _ _
    have hstep1 : HEq (Θ.whiskerLeft (arrowExtLeg Θ F hCok w)
        (Θ.whisker ((arrowExtFunctor Θ F hCok).map sq₁) φhat
          ((arrowExtFunctor Θ F hCok).map sq₂)))
        (Θ.whiskerLeft (F.map sq₁.right)
          (Θ.whiskerLeft (arrowExtLeg Θ F hCok x)
            (Θ.whiskerRight φhat ((arrowExtFunctor Θ F hCok).map sq₂)))) := by
      refine (heq_whiskerLeft_congr_eq rfl rfl (heq_of_eq hw_eq)).trans ?_
      refine (heq_whiskerLeft_comp (arrowExtLeg Θ F hCok w)
          ((arrowExtFunctor Θ F hCok).map sq₁) _).symm.trans ?_
      refine (heq_whiskerLeft_congr_eq (arrowExtLeg_comp_map Θ F hCok sq₁) rfl HEq.rfl).trans ?_
      exact heq_whiskerLeft_comp (F.map sq₁.right) (arrowExtLeg Θ F hCok x) _
    refine hstep1.trans ?_
    have hφ2 : F.map sq.right = F.map φ.1 ≫ F.map y.hom := by
      rw [← F.map_comp, φ.2.2]
    refine (heq_whiskerLeft_congr_eq rfl (Category.assoc _ _ _).symm
        (heq_whiskerRight_whiskerLeft (arrowExtLeg Θ F hCok x) φhat
          ((arrowExtFunctor Θ F hCok).map sq₂)).symm).trans ?_
    refine (heq_whiskerLeft_congr_eq rfl
        (by simp only [arrowExtLeg_comp_map, hφ2, Category.assoc])
        (heq_whiskerRight_congr_eq
          (by rw [arrowExtLeg_comp_map, hφ2, Category.assoc]) hφ rfl)).trans ?_
    refine (heq_whiskerLeft_congr_eq rfl (Category.assoc _ _ _)
        (heq_whiskerRight_whiskerLeft (F.map φ.1) (arrowExtNullhomotopy Θ F hCok y)
          ((arrowExtFunctor Θ F hCok).map sq₂))).trans ?_
    refine (heq_whiskerLeft_congr_eq rfl
        (by
          rw [Category.assoc, arrowExtLeg_comp_map, ← Category.assoc (F.map y.hom),
            ← F.map_comp, ← sq₂.w, F.map_comp, Category.assoc])
        (heq_whiskerLeft_congr_eq rfl
          (by rw [Category.assoc, arrowExtLeg_comp_map, ← Category.assoc, ← F.map_comp, ← sq₂.w,
                F.map_comp, Category.assoc])
          (heq_whiskerRight_arrowExtNullhomotopy_map Θ F hCok sq₂))).trans ?_
    refine (heq_whiskerLeft_congr_eq rfl (Category.assoc _ _ _).symm
        (heq_whiskerLeft_comp _ _ _).symm).trans ?_
    refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
    exact heq_whiskerLeft_congr_eq
      (by simp [Arrow.nullhomotopyStructure_whisker_val]) rfl HEq.rfl

@[simp]
lemma arrowExt_toFunctor : (arrowExt Θ F hCok).toFunctor = arrowExtFunctor Θ F hCok := rfl

lemma heq_whiskerLeft_arrowExtLeg_mapNullhomotopy {a b : Arrow A} {sq : a ⟶ b}
    (φ : (Arrow.nullhomotopyStructure A).hom sq) :
    HEq (Θ.whiskerLeft (arrowExtLeg Θ F hCok a) ((arrowExt Θ F hCok).mapNullhomotopy φ))
      (Θ.whiskerLeft (F.map φ.1) (arrowExtNullhomotopy Θ F hCok b)) :=
  heq_whiskerLeft_strongHomotopyCokernelMapNullhomotopy _
    (arrowExt_isStrongHomotopyCokernel Θ F hCok a) (arrowExtNullhomotopy Θ F hCok b)
    (F.map φ.1) (by rw [← F.map_comp, φ.2.1]) (by rw [← F.map_comp, φ.2.2])

end Construction

/-! ## Steps 5 and 2: Extension `Γ ⋙ \widehat{F} ≅ F` and essential uniqueness -/

section ExtensionAndUniqueness

universe w v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] [HasInitial A]
variable {B : Type u₂} [Category.{v₂} B] (Θ : NullhomotopyStructure.{w} B) (F : A ⥤ B)

lemma isHomotopyCokernel_gamma_trivial (hInit : IsInitial (F.obj (⊥_ A)))
    (hsInit : IsStrongInitial Θ hInit) (X : A) :
    Θ.IsHomotopyCokernel (F.map (initial.to X)) (𝟙 (F.obj X))
      (Θ.congr (by rw [Category.comp_id]; exact hInit.hom_ext _ _)
        (hsInit.unique (F.obj X)).default) := by
  have h1 := isHomotopyCokernel_of_isStrongInitial Θ hsInit (F.obj X)
  exact isHomotopyCokernel_congr_eq h1 (hInit.hom_ext _ _) rfl
    ((heq_congr_eq _ _).trans (heq_congr_eq _ _).symm)

/-- Natural isomorphism `gammaFunctor A ⋙ (arrowExt Θ F hCok).toFunctor ≅ F` whenever `F`
sends the initial object of `A` to a `Θ`-strong initial object of `B`. -/
noncomputable def gammaCompArrowExtIso (hInit : IsInitial (F.obj (⊥_ A)))
    (hsInit : IsStrongInitial Θ hInit)
    (hCok : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
      ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map a ≫ q)),
        Θ.IsStrongHomotopyCokernel (F.map a) q θ) :
    gammaFunctor A ⋙ (arrowExt Θ F hCok).toFunctor ≅ F :=
  let app (X : A) : arrowExtObj Θ F hCok ((gammaFunctor A).obj X) ≅ F.obj X :=
    let hcA := (arrowExt_isStrongHomotopyCokernel Θ F hCok ((gammaFunctor A).obj X)).1
    let hcT := isHomotopyCokernel_gamma_trivial Θ F hInit hsInit X
    let eX := hcA.uniqueIso hcT
    { hom := eX.hom
      inv := arrowExtLeg Θ F hCok ((gammaFunctor A).obj X)
      hom_inv_id := by
        have hinv : eX.inv = arrowExtLeg Θ F hCok ((gammaFunctor A).obj X) := by
          rw [← Category.id_comp eX.inv]
          exact hcA.comp_uniqueIso_inv hcT
        rw [← hinv, eX.hom_inv_id]
      inv_hom_id := hcA.comp_uniqueIso_hom hcT }
  NatIso.ofComponents app
    (fun {X Y} f ↦ by
      dsimp only [Functor.comp_obj, Functor.comp_map, arrowExt_toFunctor, arrowExtFunctor_obj]
      let eX := app X
      let eY := app Y
      have hXinv : eX.inv = arrowExtLeg Θ F hCok ((gammaFunctor A).obj X) := rfl
      have hYinv : eY.inv = arrowExtLeg Θ F hCok ((gammaFunctor A).obj Y) := rfl
      have hcomm : eX.inv ≫ (arrowExtFunctor Θ F hCok).map ((gammaFunctor A).map f) =
          F.map f ≫ eY.inv := by
        rw [hXinv, hYinv]
        exact arrowExtLeg_comp_map Θ F hCok ((gammaFunctor A).map f)
      calc
        (arrowExtFunctor Θ F hCok).map ((gammaFunctor A).map f) ≫ eY.hom
          = (eX.hom ≫ eX.inv) ≫ (arrowExtFunctor Θ F hCok).map ((gammaFunctor A).map f) ≫ eY.hom :=
            by rw [eX.hom_inv_id, Category.id_comp]
        _ = eX.hom ≫ (eX.inv ≫ (arrowExtFunctor Θ F hCok).map ((gammaFunctor A).map f)) ≫ eY.hom :=
            by simp only [Category.assoc]
        _ = eX.hom ≫ (F.map f ≫ eY.inv) ≫ eY.hom := by rw [hcomm]
        _ = eX.hom ≫ F.map f := by rw [Category.assoc, eY.inv_hom_id, Category.comp_id])

@[simp]
lemma gammaCompArrowExtIso_inv_app (hInit : IsInitial (F.obj (⊥_ A)))
    (hsInit : IsStrongInitial Θ hInit)
    (hCok : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
      ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map a ≫ q)),
        Θ.IsStrongHomotopyCokernel (F.map a) q θ) (X : A) :
    (gammaCompArrowExtIso Θ F hInit hsInit hCok).inv.app X =
      arrowExtLeg Θ F hCok ((gammaFunctor A).obj X) := rfl

@[reassoc (attr := simp)]
lemma arrowExtLeg_gamma_comp_hom (hInit : IsInitial (F.obj (⊥_ A)))
    (hsInit : IsStrongInitial Θ hInit)
    (hCok : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
      ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map a ≫ q)),
        Θ.IsStrongHomotopyCokernel (F.map a) q θ) (X : A) :
    arrowExtLeg Θ F hCok ((gammaFunctor A).obj X) ≫
        (gammaCompArrowExtIso Θ F hInit hsInit hCok).hom.app X = 𝟙 (F.obj X) :=
  (gammaCompArrowExtIso Θ F hInit hsInit hCok).inv_hom_id_app X

lemma isHomotopyCokernel_of_preserves_gamma
    (M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
    (hM : PreservesHomotopyCokernels M)
    (e : gammaFunctor A ⋙ M.toFunctor ≅ F) (a : Arrow A) :
    Θ.IsHomotopyCokernel (F.map a.hom)
      (e.inv.app a.right ≫ M.toFunctor.map (gammaCokernelLeg A a.hom))
      (Θ.congr
        (by
          rw [M.toFunctor.map_comp, ← Category.assoc]
          change (e.inv.app a.left ≫ (gammaFunctor A ⋙ M.toFunctor).map a.hom) ≫
              M.toFunctor.map (gammaCokernelLeg A a.hom) =
            F.map a.hom ≫ e.inv.app a.right ≫ M.toFunctor.map (gammaCokernelLeg A a.hom)
          rw [← e.inv.naturality a.hom, Category.assoc])
        (Θ.whiskerLeft (e.inv.app a.left)
          (M.mapNullhomotopy (gammaCokernelNullhomotopy A a.hom)))) := by
  have hcM := hM (isStrongHomotopyCokernel_gamma A a.hom).1
  have h1 := hcM.of_iso_left (e.app a.left).symm
  have h2 := isHomotopyCokernel_of_iso_mid h1 (e.app a.right)
  have hg : (e.inv.app a.left ≫ M.toFunctor.map ((gammaFunctor A).map a.hom)) ≫
      e.hom.app a.right = F.map a.hom := by
    change (e.inv.app a.left ≫ (gammaFunctor A ⋙ M.toFunctor).map a.hom) ≫ e.hom.app a.right =
      F.map a.hom
    rw [Category.assoc, e.hom.naturality a.hom, ← Category.assoc, e.inv_hom_id_app a.left,
      Category.id_comp]
  refine isHomotopyCokernel_congr_eq h2 hg rfl ?_
  exact (heq_congr_eq _ _).trans <|
    (heq_congr_eq _ _).trans <|
    (heq_whiskerLeft_congr_eq rfl (M.toFunctor.map_comp _ _).symm (heq_congr_eq _ _)).trans
      (heq_congr_eq _ _).symm

/-- Component isomorphism `arrowExtObj Θ F hCok a ≅ M.toFunctor.obj a` induced by uniqueness of
homotopy cokernels when `M` preserves homotopy cokernels. -/
noncomputable def arrowExtIsoComponent
    (hCok : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
      ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map a ≫ q)),
        Θ.IsStrongHomotopyCokernel (F.map a) q θ)
    (M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
    (hM : PreservesHomotopyCokernels M)
    (e : gammaFunctor A ⋙ M.toFunctor ≅ F) (a : Arrow A) :
    arrowExtObj Θ F hCok a ≅ M.toFunctor.obj a :=
  (arrowExt_isStrongHomotopyCokernel Θ F hCok a).1.uniqueIso
    (isHomotopyCokernel_of_preserves_gamma Θ F M hM e a)

lemma arrowExtLeg_comp_component_hom
    (hCok : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
      ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map a ≫ q)),
        Θ.IsStrongHomotopyCokernel (F.map a) q θ)
    (M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
    (hM : PreservesHomotopyCokernels M)
    (e : gammaFunctor A ⋙ M.toFunctor ≅ F) (a : Arrow A) :
    arrowExtLeg Θ F hCok a ≫ (arrowExtIsoComponent Θ F hCok M hM e a).hom =
      e.inv.app a.right ≫ M.toFunctor.map (gammaCokernelLeg A a.hom) :=
  (arrowExt_isStrongHomotopyCokernel Θ F hCok a).1.comp_uniqueIso_hom _

lemma heq_whiskerRight_component_hom
    (hCok : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
      ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map a ≫ q)),
        Θ.IsStrongHomotopyCokernel (F.map a) q θ)
    (M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
    (hM : PreservesHomotopyCokernels M)
    (e : gammaFunctor A ⋙ M.toFunctor ≅ F) (a : Arrow A) :
    HEq (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok a)
          (arrowExtIsoComponent Θ F hCok M hM e a).hom)
      (Θ.whiskerLeft (e.inv.app a.left)
        (M.mapNullhomotopy (gammaCokernelNullhomotopy A a.hom))) :=
  ((arrowExt_isStrongHomotopyCokernel Θ F hCok a).1.heq_whiskerRight_uniqueIso_hom _).trans
    (heq_congr_eq _ _)

lemma arrowExtHomOfPreserves_naturality
    (hCok : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
      ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map a ≫ q)),
        Θ.IsStrongHomotopyCokernel (F.map a) q θ)
    (M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
    (hM : PreservesHomotopyCokernels M)
    (e : gammaFunctor A ⋙ M.toFunctor ≅ F) {a b : Arrow A} (sq : a ⟶ b) :
    (arrowExtFunctor Θ F hCok).map sq ≫ (arrowExtIsoComponent Θ F hCok M hM e b).hom =
      (arrowExtIsoComponent Θ F hCok M hM e a).hom ≫ M.toFunctor.map sq := by
  suffices ∀ {al ar bl br : A} (ah : al ⟶ ar) (bh : bl ⟶ br)
      (sq : Arrow.mk ah ⟶ Arrow.mk bh),
      (arrowExtFunctor Θ F hCok).map sq ≫
          (arrowExtIsoComponent Θ F hCok M hM e (Arrow.mk bh)).hom =
        (arrowExtIsoComponent Θ F hCok M hM e (Arrow.mk ah)).hom ≫ M.toFunctor.map sq by
    exact this a.hom b.hom sq
  intro al ar bl br ah bh sq
  let a : Arrow A := Arrow.mk ah
  let b : Arrow A := Arrow.mk bh
  refine homotopyCokernel_hom_ext (arrowExt_isStrongHomotopyCokernel Θ F hCok a).1 ?_ ?_
  · calc
      arrowExtLeg Θ F hCok a ≫
          (arrowExtFunctor Θ F hCok).map sq ≫ (arrowExtIsoComponent Θ F hCok M hM e b).hom
        = (arrowExtLeg Θ F hCok a ≫ (arrowExtFunctor Θ F hCok).map sq) ≫
            (arrowExtIsoComponent Θ F hCok M hM e b).hom := (Category.assoc _ _ _).symm
      _ = F.map sq.right ≫ arrowExtLeg Θ F hCok b ≫
            (arrowExtIsoComponent Θ F hCok M hM e b).hom := by
          rw [arrowExtLeg_comp_map, Category.assoc]
      _ = F.map sq.right ≫ e.inv.app br ≫ M.toFunctor.map (gammaCokernelLeg A bh) := by
          exact congrArg (F.map sq.right ≫ ·) (arrowExtLeg_comp_component_hom Θ F hCok M hM e b)
      _ = (e.inv.app ar ≫ M.toFunctor.map ((gammaFunctor A).map sq.right)) ≫
            M.toFunctor.map (gammaCokernelLeg A bh) := by
          rw [← Category.assoc]
          exact congrArg (· ≫ M.toFunctor.map (gammaCokernelLeg A bh)) (e.inv.naturality sq.right)
      _ = e.inv.app ar ≫ M.toFunctor.map (gammaCokernelLeg A ah ≫ sq) := by
          rw [Category.assoc, ← M.toFunctor.map_comp, ← gammaCokernelLeg_naturality A sq]
      _ = (e.inv.app ar ≫ M.toFunctor.map (gammaCokernelLeg A ah)) ≫ M.toFunctor.map sq := by
          rw [M.toFunctor.map_comp, Category.assoc]
      _ = arrowExtLeg Θ F hCok a ≫
            (arrowExtIsoComponent Θ F hCok M hM e a).hom ≫ M.toFunctor.map sq := by
          rw [← Category.assoc]
          exact congrArg (· ≫ M.toFunctor.map sq)
            (arrowExtLeg_comp_component_hom Θ F hCok M hM e a).symm
  · have hnatB : e.inv.app bl ≫ M.toFunctor.map ((gammaFunctor A).map bh ≫
          gammaCokernelLeg A bh) =
        (F.map bh ≫ e.inv.app br) ≫ M.toFunctor.map (gammaCokernelLeg A bh) := by
      rw [M.toFunctor.map_comp, ← Category.assoc]
      exact congrArg (· ≫ M.toFunctor.map (gammaCokernelLeg A bh)) (e.inv.naturality bh).symm
    have hnatA : e.inv.app al ≫ M.toFunctor.map ((gammaFunctor A).map ah ≫
          gammaCokernelLeg A ah) =
        (F.map ah ≫ e.inv.app ar) ≫ M.toFunctor.map (gammaCokernelLeg A ah) := by
      rw [M.toFunctor.map_comp, ← Category.assoc]
      exact congrArg (· ≫ M.toFunctor.map (gammaCokernelLeg A ah)) (e.inv.naturality ah).symm
    have hL : HEq (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok a)
        ((arrowExtFunctor Θ F hCok).map sq ≫ (arrowExtIsoComponent Θ F hCok M hM e b).hom))
        (Θ.whiskerLeft (e.inv.app al)
          (M.mapNullhomotopy ((Arrow.nullhomotopyStructure A).whiskerLeft
            ((gammaFunctor A).map sq.left) (gammaCokernelNullhomotopy A bh)))) := by
      refine (heq_whiskerRight_comp _ _ _).trans ?_
      refine (heq_whiskerRight_congr_eq
          (by rw [Category.assoc, arrowExtLeg_comp_map, ← Category.assoc, ← F.map_comp,
                ← sq.w, F.map_comp, Category.assoc])
          (heq_whiskerRight_arrowExtNullhomotopy_map Θ F hCok sq) rfl).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).trans ?_
      refine (heq_whiskerLeft_congr_eq rfl
          (by
            rw [Category.assoc]
            change F.map bh ≫ (arrowExtLeg Θ F hCok b ≫
              (arrowExtIsoComponent Θ F hCok M hM e b).hom) = _
            rw [arrowExtLeg_comp_component_hom, ← Category.assoc]
            exact hnatB.symm)
          (heq_whiskerRight_component_hom Θ F hCok M hM e b)).trans ?_
      refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
      refine (heq_whiskerLeft_congr_eq (e.inv.naturality sq.left) rfl HEq.rfl).trans ?_
      refine (heq_whiskerLeft_comp _ _ _).trans ?_
      rw [M.map_whiskerLeft]
      exact heq_whiskerLeft_congr_eq rfl (M.toFunctor.map_comp _ _).symm (heq_congr_eq _ _).symm
    have hR : HEq (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok a)
        ((arrowExtIsoComponent Θ F hCok M hM e a).hom ≫ M.toFunctor.map sq))
        (Θ.whiskerLeft (e.inv.app al)
          (M.mapNullhomotopy ((Arrow.nullhomotopyStructure A).whiskerRight
            (gammaCokernelNullhomotopy A ah) sq))) := by
      refine (heq_whiskerRight_comp _ _ _).trans ?_
      refine (heq_whiskerRight_congr_eq
          (by
            rw [Category.assoc]
            change F.map ah ≫ (arrowExtLeg Θ F hCok a ≫
              (arrowExtIsoComponent Θ F hCok M hM e a).hom) = _
            rw [arrowExtLeg_comp_component_hom, ← Category.assoc]
            exact hnatA.symm)
          (heq_whiskerRight_component_hom Θ F hCok M hM e a) rfl).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).trans ?_
      rw [M.map_whiskerRight]
      exact heq_whiskerLeft_congr_eq rfl (M.toFunctor.map_comp _ _).symm (heq_congr_eq _ _).symm
    have heq_m : ((gammaFunctor A).map ah ≫ gammaCokernelLeg A ah) ≫ sq =
        (gammaFunctor A).map sq.left ≫ (gammaFunctor A).map bh ≫
          gammaCokernelLeg A bh := by
      have hsqw : sq.left ≫ bh = ah ≫ sq.right := sq.w
      rw [Category.assoc, gammaCokernelLeg_naturality A sq, ← Functor.map_comp_assoc, ← hsqw,
        Functor.map_comp_assoc]
    have hmid := heq_mapNullhomotopy_of_heq M heq_m (gammaCokernelNullhomotopy_whiskerRight A sq)
    exact hL.trans <| (heq_whiskerLeft_congr_eq rfl
      (congrArg M.toFunctor.map heq_m).symm hmid.symm).trans hR.symm

/-- Canonical morphism `arrowExt Θ F hCok ⟶ M` for any morphism `M` preserving homotopy cokernels
equipped with `e : gammaFunctor A ⋙ M.toFunctor ≅ F`. -/
noncomputable def arrowExtHomOfPreserves
    (hCok : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
      ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map a ≫ q)),
        Θ.IsStrongHomotopyCokernel (F.map a) q θ)
    (M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
    (hM : PreservesHomotopyCokernels M)
    (e : gammaFunctor A ⋙ M.toFunctor ≅ F) :
    arrowExt Θ F hCok ⟶ M where
  toNatTrans :=
    { app a := (arrowExtIsoComponent Θ F hCok M hM e a).hom
      naturality {a b} sq := arrowExtHomOfPreserves_naturality Θ F hCok M hM e sq }
  naturality_nullhomotopy {a b sq} φ := by
    suffices ∀ {al ar bl br : A} (ah : al ⟶ ar) (bh : bl ⟶ br)
        (sq : Arrow.mk ah ⟶ Arrow.mk bh) (φ : (Arrow.nullhomotopyStructure A).hom sq),
        Θ.whiskerLeft (arrowExtIsoComponent Θ F hCok M hM e (Arrow.mk ah)).hom
            (M.mapNullhomotopy φ) =
          Θ.congr (arrowExtHomOfPreserves_naturality Θ F hCok M hM e sq)
            (Θ.whiskerRight ((arrowExt Θ F hCok).mapNullhomotopy φ)
              (arrowExtIsoComponent Θ F hCok M hM e (Arrow.mk bh)).hom) by
      exact this a.hom b.hom sq φ
    intro al ar bl br ah bh sq φ
    let a : Arrow A := Arrow.mk ah
    let b : Arrow A := Arrow.mk bh
    let αa := (arrowExtIsoComponent Θ F hCok M hM e a).hom
    let αb := (arrowExtIsoComponent Θ F hCok M hM e b).hom
    have hnat : (arrowExtFunctor Θ F hCok).map sq ≫ αb = αa ≫ M.toFunctor.map sq :=
      arrowExtHomOfPreserves_naturality Θ F hCok M hM e sq
    have hnatB : e.inv.app bl ≫ M.toFunctor.map ((gammaFunctor A).map bh ≫
          gammaCokernelLeg A bh) =
        (F.map bh ≫ e.inv.app br) ≫ M.toFunctor.map (gammaCokernelLeg A bh) := by
      rw [M.toFunctor.map_comp, ← Category.assoc]
      exact congrArg (· ≫ M.toFunctor.map (gammaCokernelLeg A bh)) (e.inv.naturality bh).symm
    have hφ_left : ah ≫ φ.1 = sq.left := φ.2.1
    have hφ_right : φ.1 ≫ bh = sq.right := φ.2.2
    have hL : HEq (Θ.whiskerLeft (arrowExtLeg Θ F hCok a)
        (Θ.whiskerLeft αa (M.mapNullhomotopy φ)))
        (Θ.whiskerLeft (F.map φ.1)
          (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok b) αb)) := by
      refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
      refine (heq_whiskerLeft_congr_eq (arrowExtLeg_comp_component_hom Θ F hCok M hM e a)
          rfl HEq.rfl).trans ?_
      refine (heq_whiskerLeft_comp _ _ _).trans ?_
      have hM1 : HEq (Θ.whiskerLeft (M.toFunctor.map (gammaCokernelLeg A ah))
          (M.mapNullhomotopy φ))
          (M.mapNullhomotopy ((Arrow.nullhomotopyStructure A).whiskerLeft
            (gammaCokernelLeg A ah) φ)) := by
        rw [M.map_whiskerLeft]; exact (heq_congr_eq _ _).symm
      have heq_g : (gammaCokernelLeg A ah ≫ sq : (gammaFunctor A).obj ar ⟶ b) =
          (gammaFunctor A).map φ.1 ≫ (gammaFunctor A).map bh ≫
            gammaCokernelLeg A bh := by
        apply Arrow.hom_ext
        · exact initial.hom_ext _ _
        · simpa [gammaCokernelLeg_right] using hφ_right.symm
      have hM2 := heq_mapNullhomotopy_of_heq M heq_g (gammaCokernel_whiskerLeft_nullhomotopy A φ)
      have hM3 : HEq (M.mapNullhomotopy ((Arrow.nullhomotopyStructure A).whiskerLeft
          ((gammaFunctor A).map φ.1) (gammaCokernelNullhomotopy A bh)))
          (Θ.whiskerLeft (M.toFunctor.map ((gammaFunctor A).map φ.1))
            (M.mapNullhomotopy (gammaCokernelNullhomotopy A bh))) := by
        rw [M.map_whiskerLeft]; exact heq_congr_eq _ _
      refine (heq_whiskerLeft_congr_eq rfl
          (by rw [← M.toFunctor.map_comp, heq_g, M.toFunctor.map_comp])
          (hM1.trans (hM2.trans hM3))).trans ?_
      refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
      refine (heq_whiskerLeft_congr_eq (e.inv.naturality φ.1).symm rfl HEq.rfl).trans ?_
      refine (heq_whiskerLeft_comp _ _ _).trans ?_
      exact heq_whiskerLeft_congr_eq rfl
        (by
          rw [Category.assoc]
          change e.inv.app bl ≫ M.toFunctor.map ((gammaFunctor A).map bh ≫ gammaCokernelLeg A bh) =
            F.map bh ≫ (arrowExtLeg Θ F hCok b ≫ αb)
          rw [arrowExtLeg_comp_component_hom, ← Category.assoc]
          exact hnatB)
        (heq_whiskerRight_component_hom Θ F hCok M hM e b).symm
    have hφ2 : F.map sq.right = F.map φ.1 ≫ F.map bh := by
      rw [← F.map_comp, hφ_right]
    have hR : HEq (Θ.whiskerLeft (arrowExtLeg Θ F hCok a)
        (Θ.congr hnat (Θ.whiskerRight ((arrowExt Θ F hCok).mapNullhomotopy φ) αb)))
        (Θ.whiskerLeft (F.map φ.1)
          (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok b) αb)) := by
      refine (heq_whiskerLeft_congr_eq rfl hnat.symm (heq_congr_eq _ _)).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).symm.trans ?_
      refine (heq_whiskerRight_congr_eq
          (by
            dsimp only [arrowExt_toFunctor]
            rw [arrowExtLeg_comp_map, hφ2, Category.assoc]
            rfl)
          (heq_whiskerLeft_arrowExtLeg_mapNullhomotopy Θ F hCok φ) rfl).trans ?_
      exact heq_whiskerRight_whiskerLeft _ _ _
    have hcompat : HEq (Θ.whiskerLeft (F.map ah)
        (Θ.whiskerLeft (arrowExtLeg Θ F hCok a) (Θ.whiskerLeft αa (M.mapNullhomotopy φ))))
        (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok a) (αa ≫ M.toFunctor.map sq)) := by
      refine (heq_whiskerLeft_congr_eq rfl
          (by
            rw [← Category.assoc, arrowExtLeg_comp_component_hom, Category.assoc]
            have heq_g : (gammaFunctor A).map φ.1 ≫ (gammaFunctor A).map bh ≫
                gammaCokernelLeg A bh =
                (gammaCokernelLeg A ah ≫ sq : (gammaFunctor A).obj ar ⟶ b) := by
              apply Arrow.hom_ext
              · exact initial.hom_ext _ _
              · simpa [gammaCokernelLeg_right] using hφ_right
            rw [← M.toFunctor.map_comp]
            change e.inv.app ar ≫ M.toFunctor.map (gammaCokernelLeg A ah ≫ sq) =
              F.map φ.1 ≫ (F.map bh ≫ arrowExtLeg Θ F hCok b) ≫ αb
            rw [← heq_g, M.toFunctor.map_comp, ← Category.assoc]
            change (e.inv.app ar ≫ (gammaFunctor A ⋙ M.toFunctor).map φ.1) ≫
                M.toFunctor.map ((gammaFunctor A).map bh ≫ gammaCokernelLeg A bh) = _
            have hnatφ : F.map φ.1 ≫ e.inv.app bl =
                e.inv.app ar ≫ (gammaFunctor A ⋙ M.toFunctor).map φ.1 := e.inv.naturality φ.1
            have hcompb : arrowExtLeg Θ F hCok b ≫ αb =
                e.inv.app br ≫ M.toFunctor.map (gammaCokernelLeg A bh) :=
              arrowExtLeg_comp_component_hom Θ F hCok M hM e b
            rw [← hnatφ, Category.assoc, hnatB, Category.assoc, ← hcompb, Category.assoc])
          hL).trans ?_
      refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
      refine (heq_whiskerLeft_congr_eq (by rw [← F.map_comp, hφ_left]) rfl HEq.rfl).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).symm.trans ?_
      refine (heq_whiskerRight_congr_eq
          (Eq.symm (by rw [Category.assoc, arrowExtLeg_comp_map, ← Category.assoc, ← F.map_comp,
                ← sq.w, F.map_comp, Category.assoc]))
          (heq_whiskerRight_arrowExtNullhomotopy_map Θ F hCok sq).symm rfl).trans ?_
      exact (heq_whiskerRight_comp _ _ _).symm.trans
        (heq_whiskerRight_congr_eq rfl HEq.rfl hnat)
    have hsA := arrowExt_isStrongHomotopyCokernel Θ F hCok a
    exact (hsA.eq_descHom (e := hcompat) rfl).trans
      (hsA.eq_descHom (e := hcompat) (eq_of_heq (hR.trans hL.symm))).symm

/-- Any `M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ` preserving homotopy
cokernels and extending `F` along `Γ` is canonically isomorphic to `arrowExt Θ F hCok`. -/
noncomputable def arrowExtIsoOfPreservesHomotopyCokernels
    (hCok : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
      ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map a ≫ q)),
        Θ.IsStrongHomotopyCokernel (F.map a) q θ)
    (M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
    (hM : PreservesHomotopyCokernels M)
    (e : gammaFunctor A ⋙ M.toFunctor ≅ F) :
    arrowExt Θ F hCok ≅ M := by
  let α := arrowExtHomOfPreserves Θ F hCok M hM e
  have hIsoNT : IsIso α.toNatTrans :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ α.toNatTrans
      (fun a ↦ (arrowExtIsoComponent Θ F hCok M hM e a).isIso_hom)
  have : IsIso α := NullhomotopyNatTrans.isIso_of_isIso_toNatTrans α
  exact asIso α

@[reassoc, simp]
lemma arrowExtLeg_comp_isoOfPreserves_hom
    (hCok : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
      ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map a ≫ q)),
        Θ.IsStrongHomotopyCokernel (F.map a) q θ)
    (M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
    (hM : PreservesHomotopyCokernels M)
    (e : gammaFunctor A ⋙ M.toFunctor ≅ F) (a : Arrow A) :
    arrowExtLeg Θ F hCok a ≫
        (arrowExtIsoOfPreservesHomotopyCokernels Θ F hCok M hM e).hom.toNatTrans.app a =
      e.inv.app a.right ≫ M.toFunctor.map (gammaCokernelLeg A a.hom) := by
  change arrowExtLeg Θ F hCok a ≫ (arrowExtHomOfPreserves Θ F hCok M hM e).toNatTrans.app a = _
  exact arrowExtLeg_comp_component_hom Θ F hCok M hM e a

lemma heq_whiskerRight_arrowExtNullhomotopy_isoOfPreserves_hom
    (hCok : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
      ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map a ≫ q)),
        Θ.IsStrongHomotopyCokernel (F.map a) q θ)
    (M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
    (hM : PreservesHomotopyCokernels M)
    (e : gammaFunctor A ⋙ M.toFunctor ≅ F) (a : Arrow A) :
    HEq (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok a)
          ((arrowExtIsoOfPreservesHomotopyCokernels Θ F hCok M hM e).hom.toNatTrans.app a))
      (Θ.whiskerLeft (e.inv.app a.left)
        (M.mapNullhomotopy (gammaCokernelNullhomotopy A a.hom))) :=
  heq_whiskerRight_component_hom Θ F hCok M hM e a

/-- The canonical isomorphism `arrowExtIsoOfPreservesHomotopyCokernels` is compatible with the
extension isomorphisms along `gammaFunctor A`. -/
theorem whiskerLeft_gamma_arrowExtIsoOfPreserves (hInit : IsInitial (F.obj (⊥_ A)))
    (hsInit : IsStrongInitial Θ hInit)
    (hCok : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
      ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map a ≫ q)),
        Θ.IsStrongHomotopyCokernel (F.map a) q θ)
    (M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
    (hM : PreservesHomotopyCokernels M)
    (e : gammaFunctor A ⋙ M.toFunctor ≅ F) :
    Functor.whiskerLeft (gammaFunctor A)
        (arrowExtIsoOfPreservesHomotopyCokernels Θ F hCok M hM e).hom.toNatTrans ≫ e.hom =
      (gammaCompArrowExtIso Θ F hInit hsInit hCok).hom := by
  ext X
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  have hleg : gammaCokernelLeg A (initial.to X) = 𝟙 ((gammaFunctor A).obj X) :=
    Arrow.hom_ext _ _ (initial.hom_ext _ _) rfl
  have hmap_leg : M.toFunctor.map (gammaCokernelLeg A (initial.to X)) =
      𝟙 (M.toFunctor.obj ((gammaFunctor A).obj X)) := by
    rw [← M.toFunctor.map_id]
    exact congrArg M.toFunctor.map hleg
  have h1 : (gammaCompArrowExtIso Θ F hInit hsInit hCok).inv.app X ≫
      ((arrowExtIsoOfPreservesHomotopyCokernels Θ F hCok M hM e).hom.toNatTrans.app
        ((gammaFunctor A).obj X) ≫ e.hom.app X) =
      𝟙 (F.obj X) := by
    rw [← Category.assoc]
    have hcomp : (gammaCompArrowExtIso Θ F hInit hsInit hCok).inv.app X ≫
        (arrowExtIsoOfPreservesHomotopyCokernels Θ F hCok M hM e).hom.toNatTrans.app
          ((gammaFunctor A).obj X) =
        e.inv.app X ≫ M.toFunctor.map (gammaCokernelLeg A (initial.to X)) :=
      arrowExtLeg_comp_isoOfPreserves_hom Θ F hCok M hM e ((gammaFunctor A).obj X)
    rw [hcomp, hmap_leg]
    change (e.inv.app X ≫ 𝟙 ((gammaFunctor A ⋙ M.toFunctor).obj X)) ≫ e.hom.app X = 𝟙 (F.obj X)
    rw [Category.comp_id, e.inv_hom_id_app X]
  calc
    (arrowExtIsoOfPreservesHomotopyCokernels Θ F hCok M hM e).hom.toNatTrans.app
        ((gammaFunctor A).obj X) ≫ e.hom.app X
      = ((gammaCompArrowExtIso Θ F hInit hsInit hCok).hom.app X ≫
          (gammaCompArrowExtIso Θ F hInit hsInit hCok).inv.app X) ≫
          (arrowExtIsoOfPreservesHomotopyCokernels Θ F hCok M hM e).hom.toNatTrans.app
            ((gammaFunctor A).obj X) ≫ e.hom.app X := by
        rw [(gammaCompArrowExtIso Θ F hInit hsInit hCok).hom_inv_id_app X, Category.id_comp]
    _ = (gammaCompArrowExtIso Θ F hInit hsInit hCok).hom.app X ≫
          ((gammaCompArrowExtIso Θ F hInit hsInit hCok).inv.app X ≫
            ((arrowExtIsoOfPreservesHomotopyCokernels Θ F hCok M hM e).hom.toNatTrans.app
              ((gammaFunctor A).obj X) ≫ e.hom.app X)) := Category.assoc _ _ _
    _ = (gammaCompArrowExtIso Θ F hInit hsInit hCok).hom.app X := by
        rw [h1, Category.comp_id]

/-- Essential uniqueness of `arrowExt Θ F hCok`: there is a unique isomorphism
`α : arrowExt Θ F hCok ≅ M` compatible with the extension isomorphisms along `gammaFunctor A`. -/
theorem existsUnique_arrowExt_iso (hInit : IsInitial (F.obj (⊥_ A)))
    (hsInit : IsStrongInitial Θ hInit)
    (hCok : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
      ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map a ≫ q)),
        Θ.IsStrongHomotopyCokernel (F.map a) q θ)
    (M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
    (hM : PreservesHomotopyCokernels M)
    (e : gammaFunctor A ⋙ M.toFunctor ≅ F) :
    ∃! α : arrowExt Θ F hCok ≅ M,
      Functor.whiskerLeft (gammaFunctor A) α.hom.toNatTrans ≫ e.hom =
        (gammaCompArrowExtIso Θ F hInit hsInit hCok).hom := by
  refine ⟨arrowExtIsoOfPreservesHomotopyCokernels Θ F hCok M hM e,
    whiskerLeft_gamma_arrowExtIsoOfPreserves Θ F hInit hsInit hCok M hM e,
    fun β hβ ↦ ?_⟩
  apply Iso.ext
  apply NullhomotopyNatTrans.hom_ext
  intro a
  suffices ∀ {al ar : A} (ah : al ⟶ ar),
      β.hom.toNatTrans.app (Arrow.mk ah) =
        (arrowExtIsoOfPreservesHomotopyCokernels Θ F hCok M hM e).hom.toNatTrans.app
          (Arrow.mk ah) by
    exact this a.hom
  intro al ar ah
  let a : Arrow A := Arrow.mk ah
  have hβ_leg : ∀ X : A, arrowExtLeg Θ F hCok ((gammaFunctor A).obj X) ≫
      β.hom.toNatTrans.app ((gammaFunctor A).obj X) = e.inv.app X := fun X ↦ by
    have hX := congrArg (fun τ : gammaFunctor A ⋙ (arrowExt Θ F hCok).toFunctor ⟶ F ↦ τ.app X) hβ
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hX
    have hinv : (gammaCompArrowExtIso Θ F hInit hsInit hCok).inv.app X =
        arrowExtLeg Θ F hCok ((gammaFunctor A).obj X) := rfl
    rw [← hinv]
    calc
      (gammaCompArrowExtIso Θ F hInit hsInit hCok).inv.app X ≫
          β.hom.toNatTrans.app ((gammaFunctor A).obj X)
        = ((gammaCompArrowExtIso Θ F hInit hsInit hCok).inv.app X ≫
            (β.hom.toNatTrans.app ((gammaFunctor A).obj X) ≫ e.hom.app X)) ≫ e.inv.app X := by
          have he : e.hom.app X ≫ e.inv.app X = 𝟙 (M.toFunctor.obj ((gammaFunctor A).obj X)) :=
            e.hom_inv_id_app X
          simp only [Category.assoc, he, Category.comp_id]
      _ = ((gammaCompArrowExtIso Θ F hInit hsInit hCok).inv.app X ≫
            (gammaCompArrowExtIso Θ F hInit hsInit hCok).hom.app X) ≫ e.inv.app X := by
          rw [hX]
      _ = e.inv.app X := by
          rw [(gammaCompArrowExtIso Θ F hInit hsInit hCok).inv_hom_id_app X, Category.id_comp]
  have hleg_eq : arrowExtLeg Θ F hCok ((gammaFunctor A).obj ar) ≫
      (arrowExt Θ F hCok).toFunctor.map (gammaCokernelLeg A ah) = arrowExtLeg Θ F hCok a := by
    dsimp only [arrowExt_toFunctor]
    rw [arrowExtLeg_comp_map]
    change F.map (𝟙 ar) ≫ arrowExtLeg Θ F hCok a = arrowExtLeg Θ F hCok a
    rw [F.map_id, Category.id_comp]
  have h1 : arrowExtLeg Θ F hCok a ≫ β.hom.toNatTrans.app a =
      e.inv.app ar ≫ M.toFunctor.map (gammaCokernelLeg A ah) := by
    exact (congrArg (· ≫ β.hom.toNatTrans.app a) hleg_eq.symm).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (arrowExtLeg Θ F hCok ((gammaFunctor A).obj ar) ≫ ·)
        (β.hom.toNatTrans.naturality (gammaCokernelLeg A ah))).trans <|
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ M.toFunctor.map (gammaCokernelLeg A ah)) (hβ_leg ar))
  have h2 : HEq (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok a) (β.hom.toNatTrans.app a))
      (Θ.whiskerLeft (e.inv.app al)
        (M.mapNullhomotopy (gammaCokernelNullhomotopy A ah))) := by
    have hnat : HEq (Θ.whiskerLeft (β.hom.toNatTrans.app ((gammaFunctor A).obj al))
          (M.mapNullhomotopy (gammaCokernelNullhomotopy A ah)))
        (Θ.whiskerRight ((arrowExt Θ F hCok).mapNullhomotopy (gammaCokernelNullhomotopy A ah))
          (β.hom.toNatTrans.app a)) := by
      rw [β.hom.naturality_nullhomotopy (gammaCokernelNullhomotopy A ah)]
      exact heq_congr_eq _ _
    have hL : HEq (Θ.whiskerLeft (arrowExtLeg Θ F hCok ((gammaFunctor A).obj al))
        (Θ.whiskerLeft (β.hom.toNatTrans.app ((gammaFunctor A).obj al))
          (M.mapNullhomotopy (gammaCokernelNullhomotopy A ah))))
        (Θ.whiskerLeft (e.inv.app al)
          (M.mapNullhomotopy (gammaCokernelNullhomotopy A ah))) :=
      (heq_whiskerLeft_comp _ _ _).symm.trans
        (heq_whiskerLeft_congr_eq (hβ_leg al) rfl HEq.rfl)
    have hR : HEq (Θ.whiskerLeft (arrowExtLeg Θ F hCok ((gammaFunctor A).obj al))
        (Θ.whiskerRight ((arrowExt Θ F hCok).mapNullhomotopy (gammaCokernelNullhomotopy A ah))
          (β.hom.toNatTrans.app a)))
        (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCok a) (β.hom.toNatTrans.app a)) := by
      refine (heq_whiskerRight_whiskerLeft _ _ _).symm.trans ?_
      have hγ : HEq (Θ.whiskerLeft (arrowExtLeg Θ F hCok ((gammaFunctor A).obj al))
          ((arrowExt Θ F hCok).mapNullhomotopy (gammaCokernelNullhomotopy A ah)))
          (arrowExtNullhomotopy Θ F hCok a) :=
        (heq_whiskerLeft_arrowExtLeg_mapNullhomotopy Θ F hCok _).trans <|
          (heq_whiskerLeft_congr_eq (F.map_id al) rfl HEq.rfl).trans (heq_whiskerLeft_id _)
      exact heq_whiskerRight_congr_eq
        (by
          dsimp only [arrowExt_toFunctor]
          rw [arrowExtLeg_comp_map]
          change F.map (ah ≫ 𝟙 ar) ≫ arrowExtLeg Θ F hCok a = F.map ah ≫ arrowExtLeg Θ F hCok a
          rw [Category.comp_id]) hγ rfl
    exact hR.symm.trans <|
      (heq_whiskerLeft_congr_eq rfl
        (β.hom.toNatTrans.naturality ((gammaFunctor A).map ah ≫ gammaCokernelLeg A ah))
        hnat.symm).trans hL
  refine homotopyCokernel_hom_ext (arrowExt_isStrongHomotopyCokernel Θ F hCok a).1
    (h1.trans (arrowExtLeg_comp_isoOfPreserves_hom Θ F hCok M hM e a).symm)
    (h2.trans (heq_whiskerRight_arrowExtNullhomotopy_isoOfPreserves_hom Θ F hCok M hM e a).symm)

end ExtensionAndUniqueness

end Papers.arxiv_2310_00279
