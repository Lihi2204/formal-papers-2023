module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mayeux, "Dilatations of categories",
   arXiv:2305.11303 (v2), https://arxiv.org/abs/2305.11303. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Yoneda
public import Papers.arxiv_2305_11303.BasicProperties

/-!
# Universal Property and Functoriality of Dilatations

Formalizes Section 3 (`L680-764`) of Arnaud Mayeux's "Dilatations of categories"
(`arXiv:2305.11303v2`), working under standard Lean axioms (`Dil_Cat_12112024arxiv.tex`).

## Main declarations

* `IsRegOver`, `CatOverReg`, `CatOverReg.Hom`, `dilatationCatOverReg`, `idCatOverReg`,
  `locFunctorOfLe`, `faithful_Q_of_le`, `isRegOver_of_le`
  (`Def 3.6`, `Fact \ref{obecjtreg}`, `Fact \ref{factr}`).
* `DilatationExcProp`, `dilatationLift`, `prop_uni_existsUnique`, `prop_uni_hom_existsUnique`,
  `reprFunctor`, `reprFunctor_corepresentableBy`, `reprFunctor_coyonedaIso`,
  `isCorepresentable_reprFunctor` (`Thm \ref{uni}`, `Fact \ref{factbd}`, `Prop \ref{repre}`).
* `subcenterFunctorOfMap`, `Center.restrict`, `subcenterInclusionFunctor`,
  `full_subcenterInclusionFunctor_of_minimal`, `faithful_subcenterInclusionFunctor_of_loc`
  (`Prop \ref{fi}`).

## Formalization notes

None for this module.
-/

public section

universe w w₁ w₂ v' u' v'' u'' v u

namespace Papers.arxiv_2305_11303

open CategoryTheory CategoryTheory.Category CategoryTheory.Localization
open CategoryTheory.Localization.Construction

/-- A functor `F : C ⥤ D` is `W`-regular if `(W.map F).Q : D ⥤ (W.map F).Localization` is
faithful. -/
@[expose] def IsRegOver {C : Type u} [Category.{v} C] (W : MorphismProperty C)
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) : Prop := ((W.map F).Q).Faithful
@[simp] theorem isRegOver_iff {C : Type u} [Category.{v} C] (W : MorphismProperty C)
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    IsRegOver W F ↔ ((W.map F).Q).Faithful := Iff.rfl
theorem isRegOver_of_isInvertedBy {C : Type u} [Category.{v} C] {W : MorphismProperty C}
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) (hInv : W.IsInvertedBy F) : IsRegOver W F :=
  (isRegOver_iff W F).mpr <| Functor.Faithful.of_comp_eq <|
    Localization.Construction.fac (𝟭 D) fun _ _ _ hf ↦
      (MorphismProperty.IsInvertedBy.iff_map_le_isomorphisms W F).mp hInv _ hf

private theorem mono_map_of_isRegOver {C : Type u} [Category.{v} C] {W : MorphismProperty C}
    {D : Type u'} [Category.{v'} D] {F : C ⥤ D} (hF : IsRegOver W F)
    {Z Y : C} (d : Z ⟶ Y) (hd : W d) : Mono (F.map d) := by
  have : ((W.map F).Q).Faithful := (isRegOver_iff W F).mp hF
  have : IsIso ((W.map F).Q.map (F.map d)) :=
    (W.map F).Q_inverts _ (MorphismProperty.map_mem_map W F d hd)
  exact ((W.map F).Q).mono_of_mono_map inferInstance

/-- A `W`-regular category over `C`: a category `obj` with `functor : C ⥤ obj` such that
`(W.map functor).Q` is faithful. -/
structure CatOverReg.{v₁, u₁, v₂, u₂} (C : Type u₂) [Category.{v₂} C]
    (W : MorphismProperty C) : Type (max u₂ v₂ (u₁ + 1) (v₁ + 1)) where
  /-- Underlying category of objects. -/
  obj : Type u₁
  /-- Category structure on `obj`. -/
  [category : Category.{v₁} obj]
  /-- Structure functor from `C`. -/
  functor : C ⥤ obj
  /-- Regularity condition: `(W.map functor).Q` is faithful. -/
  reg : IsRegOver W functor

section
variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}

instance instCategoryCatOverRegObj (D : CatOverReg.{v', u', v, u} C W) : Category.{v'} D.obj :=
  D.category

/-- A morphism in `CatOverReg.{v', u', v, u} C W` is a functor commuting strictly over `C`. -/
@[ext] structure CatOverReg.Hom (D₁ D₂ : CatOverReg.{v', u', v, u} C W) : Type (max u' v') where
  /-- Underlying functor between target categories. -/
  toFunctor : D₁.obj ⥤ D₂.obj
  /-- Strict commutativity over `C`. -/
  w : D₁.functor ⋙ toFunctor = D₂.functor

instance instCategoryCatOverReg : Category.{max u' v'} (CatOverReg.{v', u', v, u} C W) where
  Hom := CatOverReg.Hom
  id D := { toFunctor := 𝟭 D.obj, w := Functor.comp_id D.functor }
  comp φ ψ := { toFunctor := φ.toFunctor ⋙ ψ.toFunctor, w := by rw [← Functor.assoc, φ.w, ψ.w] }

@[ext] theorem CatOverReg.hom_ext {D₁ D₂ : CatOverReg.{v', u', v, u} C W} {φ ψ : D₁ ⟶ D₂}
    (h : φ.toFunctor = ψ.toFunctor) : φ = ψ := CatOverReg.Hom.ext h
@[simp] theorem CatOverReg.id_toFunctor (D : CatOverReg.{v', u', v, u} C W) :
    (𝟙 D : D ⟶ D).toFunctor = 𝟭 D.obj := rfl
@[simp] theorem CatOverReg.comp_toFunctor {D₁ D₂ D₃ : CatOverReg.{v', u', v, u} C W}
    (φ : D₁ ⟶ D₂) (ψ : D₂ ⟶ D₃) : (φ ≫ ψ).toFunctor = φ.toFunctor ⋙ ψ.toFunctor := rfl

theorem isRegOver_theta (M : Center.{w, v, u} C) : IsRegOver M.denoms (Dilatation.theta M) :=
  (isRegOver_iff M.denoms _).mpr <| Functor.Faithful.of_comp_eq <|
    Localization.Construction.fac (Dilatation.toLocalization M) <| by
      rw [MorphismProperty.IsInvertedBy.map_iff, Dilatation.theta_comp_toLocalization M]
      exact M.denoms.Q_inverts

/-- Every dilatation `Dilatation M` with `Dilatation.theta M` belongs to
`CatOverReg.{max u v, u, v, u} C M.denoms`. -/
@[expose] noncomputable def dilatationCatOverReg (M : Center.{w, v, u} C) :
    CatOverReg.{max u v, u, v, u} C M.denoms where
  obj := Dilatation M; functor := Dilatation.theta M; reg := isRegOver_theta M

@[simp] theorem dilatationCatOverReg_obj (M : Center.{w, v, u} C) :
    (dilatationCatOverReg M).obj = Dilatation M := rfl
@[simp] theorem dilatationCatOverReg_functor (M : Center.{w, v, u} C) :
    (dilatationCatOverReg M).functor = Dilatation.theta M := rfl

theorem isRegOver_id (h : W.Q.Faithful) : IsRegOver W (𝟭 C) :=
  (isRegOver_iff W (𝟭 C)).mpr <| Functor.Faithful.of_comp_eq <|
    Localization.Construction.fac W.Q
      ((MorphismProperty.IsInvertedBy.map_iff W (𝟭 C) W.Q).mpr W.Q_inverts)

/-- When `W.Q` is faithful, `(C, 𝟭 C)` is a `W`-regular category over `C`. -/
@[expose] def idCatOverReg (h : W.Q.Faithful) : CatOverReg.{v, u, v, u} C W where
  obj := C; functor := 𝟭 C; reg := isRegOver_id h

/-- When every morphism in `W` is an isomorphism in `C`, `(C, 𝟭 C)` belongs to `CatOverReg`. -/
@[expose] def idCatOverReg_of_le_isomorphisms (h : W ≤ MorphismProperty.isomorphisms C) :
    CatOverReg.{v, u, v, u} C W :=
  idCatOverReg <| Functor.Faithful.of_comp_eq <|
    Localization.Construction.fac (𝟭 C) fun _ _ _ hf ↦ h _ hf

variable {W₁ W₂ : MorphismProperty C}

/-- The canonical functor `W₁.Localization ⥤ W₂.Localization` induced by `W₁ ≤ W₂`. -/
@[expose] noncomputable def locFunctorOfLe (h : W₁ ≤ W₂) : W₁.Localization ⥤ W₂.Localization :=
  Localization.Construction.lift W₂.Q
    (MorphismProperty.IsInvertedBy.of_le W₁ W₂ W₂.Q W₂.Q_inverts h)

theorem q_comp_locFunctorOfLe (h : W₁ ≤ W₂) : W₁.Q ⋙ locFunctorOfLe h = W₂.Q :=
  Localization.Construction.fac W₂.Q _
@[simp] theorem locFunctorOfLe_obj (h : W₁ ≤ W₂) (X : C) :
    (locFunctorOfLe h).obj (W₁.Q.obj X) = W₂.Q.obj X := rfl

theorem locFunctorOfLe_map_Q (h : W₁ ≤ W₂) {X Y : C} (a : X ⟶ Y) :
    (locFunctorOfLe h).map (W₁.Q.map a) =
      eqToHom (locFunctorOfLe_obj h X) ≫ W₂.Q.map a ≫ eqToHom (locFunctorOfLe_obj h Y).symm :=
  Functor.congr_hom (q_comp_locFunctorOfLe h) a

theorem locFunctorOfLe_map_wInv (h : W₁ ≤ W₂) {X Y : C} (d : X ⟶ Y) (hd : W₁ d) :
    (locFunctorOfLe h).map (wInv d hd) =
      eqToHom (locFunctorOfLe_obj h Y) ≫ wInv d (h d hd) ≫
        eqToHom (locFunctorOfLe_obj h X).symm := by
  have : IsIso (W₁.Q.map d) := (wIso d hd).isIso_hom
  have hw₁ : wInv d hd ≫ W₁.Q.map d = 𝟙 (W₁.Q.obj Y) := (wIso d hd).inv_hom_id
  have hw₂ : wInv d (h d hd) ≫ W₂.Q.map d = 𝟙 (W₂.Q.obj Y) := (wIso d (h d hd)).inv_hom_id
  apply (cancel_mono ((locFunctorOfLe h).map (W₁.Q.map d))).mp
  rw [← Functor.map_comp, hw₁, CategoryTheory.Functor.map_id, locFunctorOfLe_map_Q]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (wInv d (h d hd)), hw₂, Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem faithful_Q_of_le (h : W₁ ≤ W₂) (h₂ : W₂.Q.Faithful) : W₁.Q.Faithful :=
  have : (W₁.Q ⋙ locFunctorOfLe h).Faithful := by rw [q_comp_locFunctorOfLe h]; exact h₂
  Functor.Faithful.of_comp W₁.Q (locFunctorOfLe h)

theorem isRegOver_of_le (h : W₁ ≤ W₂) {D : Type u'} [Category.{v'} D] {F : C ⥤ D}
    (hF : IsRegOver W₂ F) : IsRegOver W₁ F :=
  faithful_Q_of_le (MorphismProperty.monotone_map F h) hF
end

section UniversalProperty
variable {C : Type u} [Category.{v} C]

/-- Regularity/excitation sieve condition for `F : C ⥤ D'` with respect to `M`:
`S^{D'}_{F(N_i)} ≤ S^{D'}_{F(d_i)}` for all `i : M.index`. -/
def DilatationExcProp (M : Center.{w, v, u} C) {D' : Type u'} [Category.{v'} D']
    (F : C ⥤ D') : Prop :=
  ∀ i : M.index, (M.sieve i).functorPushforward F ≤ generatedSieveOver (F.map (M.denom i))

theorem dilatationExcProp_iff_exists_lift (M : Center.{w, v, u} C)
    {D' : Type u'} [Category.{v'} D'] (F : C ⥤ D') :
    DilatationExcProp M F ↔ ∀ (i : M.index) {X : C} (n : X ⟶ M.cod i), M.sieve i n →
      ∃ t : F.obj X ⟶ F.obj (M.dom i), t ≫ F.map (M.denom i) = F.map n := by
  constructor
  · intro h i X n hn
    have hm : (M.sieve i).functorPushforward F (F.map n) :=
      ⟨X, n, 𝟙 _, hn, (Category.id_comp _).symm⟩
    obtain ⟨t, ht⟩ := (generatedSieveOver_apply (F.map (M.denom i)) (F.map n)).mp (h i _ hm)
    exact ⟨t, ht.symm⟩
  · rintro h i A f ⟨X, n, s, hn, rfl⟩
    obtain ⟨t, ht⟩ := h i n hn
    rw [generatedSieveOver_apply]
    exact ⟨s ≫ t, by rw [← ht, Category.assoc]⟩
theorem dilatationExcProp_theta (M : Center.{w, v, u} C) :
    DilatationExcProp M (Dilatation.theta M) := Dilatation.prop_exc M
theorem dilatationExcProp_comp {M : Center.{w, v, u} C} {D' : Type u'} [Category.{v'} D']
    {F : C ⥤ D'} (hF : DilatationExcProp M F) {E' : Type u''} [Category.{v''} E'] (G : D' ⥤ E') :
    DilatationExcProp M (F ⋙ G) := by
  intro i; rw [Sieve.functorPushforward_comp]
  exact (Sieve.functorPushforward_monotone G _ (hF i)).trans
    (sieve_functorPushforward_generatedSieveOver G (F.map (M.denom i))).le

theorem dilatationLift_unique (M : Center.{w, v, u} C)
    (D : CatOverReg.{v', u', v, u} C M.denoms) {F₁ F₂ : Dilatation M ⥤ D.obj}
    (h₁ : Dilatation.theta M ⋙ F₁ = D.functor)
    (h₂ : Dilatation.theta M ⋙ F₂ = D.functor) : F₁ = F₂ := by
  have hcomp : Dilatation.theta M ⋙ F₁ = Dilatation.theta M ⋙ F₂ := h₁.trans h₂.symm
  have hobj : ∀ A : Dilatation M, F₁.obj A = F₂.obj A := fun A ↦ by
    rcases A with ⟨⟨⟨X⟩⟩⟩; exact Functor.congr_obj hcomp X
  have h_ofHom : ∀ {X Y : C} (a : X ⟶ Y), F₁.map (Dilatation.ofHom M a) =
      eqToHom (hobj (Dilatation.mkObj M X)) ≫ F₂.map (Dilatation.ofHom M a) ≫
        eqToHom (hobj (Dilatation.mkObj M Y)).symm := fun a ↦ by
    simpa only [Functor.comp_obj, Functor.comp_map, Dilatation.theta_obj,
      Dilatation.theta_map] using Functor.congr_hom hcomp a
  refine CategoryTheory.Functor.ext hobj fun {A B} m ↦
    Dilatation.induction_hom M (P := fun {A B} m ↦
      F₁.map m = eqToHom (hobj A) ≫ F₂.map m ≫ eqToHom (hobj B).symm)
      (fun a ↦ h_ofHom a) ?_ ?_ m
  · intro X i n hn
    have h₁' : F₁.map ((Dilatation.theta M).map (M.denom i)) =
        eqToHom (Functor.congr_obj h₁ (M.dom i)) ≫ D.functor.map (M.denom i) ≫
          eqToHom (Functor.congr_obj h₁ (M.cod i)).symm := by
      simpa [Functor.comp_map] using Functor.congr_hom h₁ (M.denom i)
    have := mono_map_of_isRegOver D.reg (M.denom i) (Center.denoms.mk i)
    have : Mono (F₁.map (Dilatation.ofHom M (M.denom i))) := by
      change Mono (F₁.map ((Dilatation.theta M).map (M.denom i))); rw [h₁']; infer_instance
    have hθd : F₂.map (Dilatation.ofHom M (M.denom i)) ≫
          eqToHom (hobj (Dilatation.mkObj M (M.cod i))).symm =
        eqToHom (hobj (Dilatation.mkObj M (M.dom i))).symm ≫
          F₁.map (Dilatation.ofHom M (M.denom i)) := by
      rw [h_ofHom (M.denom i), ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    apply (cancel_mono (F₁.map (Dilatation.ofHom M (M.denom i)))).mp
    rw [← F₁.map_comp, Dilatation.frac_comp_ofHom, h_ofHom n,
      ← Dilatation.frac_comp_ofHom M i n hn, F₂.map_comp, Category.assoc, hθd,
      Category.assoc, Category.assoc]
  · intro _ _ _ _ _ hf hg
    rw [F₁.map_comp, F₂.map_comp, hf, hg]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private theorem dilatationLift_exists (M : Center.{w, v, u} C)
    (D : CatOverReg.{v', u', v, u} C M.denoms) (hExc : DilatationExcProp M D.functor) :
    ∃ F' : Dilatation M ⥤ D.obj, Dilatation.theta M ⋙ F' = D.functor := by
  let F := D.functor; let WD := M.denoms.map F
  have hFaith : WD.Q.Faithful := (isRegOver_iff M.denoms F).mp D.reg
  have hInv : M.denoms.IsInvertedBy (F ⋙ WD.Q) :=
    (MorphismProperty.IsInvertedBy.map_iff M.denoms F WD.Q).mp WD.Q_inverts
  let H := Dilatation.toLocalization M ⋙ Localization.Construction.lift (F ⋙ WD.Q) hInv
  have hThetaH : Dilatation.theta M ⋙ H = F ⋙ WD.Q := by
    rw [← Functor.assoc, Dilatation.theta_comp_toLocalization M]
    exact Localization.Construction.fac (F ⋙ WD.Q) hInv
  have hObj : ∀ A : Dilatation M, H.obj A = WD.Q.obj (F.obj (Dilatation.objEquiv M A)) :=
    fun A ↦ Localization.Construction.lift_obj (F ⋙ WD.Q) hInv A.obj
  let e (X : C) := eqToHom (congrArg F.obj (Dilatation.objEquiv_mkObj M X))
  let e' (X : C) := eqToHom (congrArg F.obj (Dilatation.objEquiv_mkObj M X)).symm
  have hH_ofHom : ∀ {X Y : C} (a : X ⟶ Y),
      eqToHom (hObj (Dilatation.mkObj M X)).symm ≫ H.map (Dilatation.ofHom M a) ≫
        eqToHom (hObj (Dilatation.mkObj M Y)) = WD.Q.map (e X ≫ F.map a ≫ e' Y) := by
    intro X Y a
    have hc : H.map (Dilatation.ofHom M a) =
        eqToHom (show H.obj (Dilatation.mkObj M X) = WD.Q.obj (F.obj X) from
          Functor.congr_obj hThetaH X) ≫ WD.Q.map (F.map a) ≫
          eqToHom (show WD.Q.obj (F.obj Y) = H.obj (Dilatation.mkObj M Y) from
            (Functor.congr_obj hThetaH Y).symm) :=
      Eq.trans (by rfl) ((Functor.congr_hom hThetaH a).trans (by rfl))
    rw [hc, WD.Q.map_comp, WD.Q.map_comp, eqToHom_map, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hLift : ∀ {A B : Dilatation M} (m : A ⟶ B),
      ∃ m' : F.obj (Dilatation.objEquiv M A) ⟶ F.obj (Dilatation.objEquiv M B),
        WD.Q.map m' = eqToHom (hObj A).symm ≫ H.map m ≫ eqToHom (hObj B) := fun m ↦ by
    refine Dilatation.induction_hom M (P := fun {A B} m ↦
      ∃ m' : F.obj (Dilatation.objEquiv M A) ⟶ F.obj (Dilatation.objEquiv M B),
        WD.Q.map m' = eqToHom (hObj A).symm ≫ H.map m ≫ eqToHom (hObj B))
      (fun a ↦ ⟨e _ ≫ F.map a ≫ e' _, (hH_ofHom a).symm⟩) ?_ ?_ m
    · intro X i n hn
      obtain ⟨t, ht⟩ := (dilatationExcProp_iff_exists_lift M F).mp hExc i n hn
      refine ⟨e X ≫ t ≫ e' (M.dom i), ?_⟩
      have : IsIso (WD.Q.map (F.map (M.denom i))) :=
        WD.Q_inverts _ (M.denoms.map_mem_map F _ (Center.denoms.mk i))
      have : IsIso (WD.Q.map (e (M.dom i) ≫ F.map (M.denom i) ≫ e' (M.cod i))) := by
        rw [WD.Q.map_comp, WD.Q.map_comp]; infer_instance
      apply (cancel_mono (WD.Q.map (e (M.dom i) ≫ F.map (M.denom i) ≫ e' (M.cod i)))).mp
      rw [← WD.Q.map_comp, Category.assoc, Category.assoc,
        show e' (M.dom i) ≫ e (M.dom i) ≫ F.map (M.denom i) ≫ e' (M.cod i) =
          F.map (M.denom i) ≫ e' (M.cod i) from by
            simp only [e', e, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp],
        ← Category.assoc t, ht, ← hH_ofHom n, ← hH_ofHom (M.denom i),
        ← Dilatation.frac_comp_ofHom M i n hn, H.map_comp]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · rintro _ _ _ _ _ ⟨m₁', hm₁⟩ ⟨m₂', hm₂⟩
      refine ⟨m₁' ≫ m₂', ?_⟩
      rw [WD.Q.map_comp, H.map_comp, hm₁, hm₂]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  let F' : Dilatation M ⥤ D.obj :=
    { obj := fun A ↦ F.obj (Dilatation.objEquiv M A)
      map := fun m ↦ (hLift m).choose
      map_id := fun A ↦ WD.Q.map_injective <| by
        rw [(hLift (𝟙 A)).choose_spec, H.map_id, WD.Q.map_id]
        simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
      map_comp := fun m₁ m₂ ↦ WD.Q.map_injective <| by
        rw [(hLift (m₁ ≫ m₂)).choose_spec, H.map_comp, WD.Q.map_comp,
          (hLift m₁).choose_spec, (hLift m₂).choose_spec]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
  refine ⟨F', CategoryTheory.Functor.ext
    (fun X ↦ congrArg F.obj (Dilatation.objEquiv_mkObj M X)) fun X Y a ↦ WD.Q.map_injective ?_⟩
  exact (Eq.trans (by rfl) (hLift (Dilatation.ofHom M a)).choose_spec).trans (hH_ofHom a)

/-- The canonical lifted functor `Dilatation M ⥤ D.obj` given by Theorem `\ref{uni}`. -/
noncomputable def dilatationLift (M : Center.{w, v, u} C) (D : CatOverReg.{v', u', v, u} C M.denoms)
    (hExc : DilatationExcProp M D.functor) : Dilatation M ⥤ D.obj :=
  (dilatationLift_exists M D hExc).choose
theorem theta_comp_dilatationLift (M : Center.{w, v, u} C)
    (D : CatOverReg.{v', u', v, u} C M.denoms) (hExc : DilatationExcProp M D.functor) :
    Dilatation.theta M ⋙ dilatationLift M D hExc = D.functor :=
  (dilatationLift_exists M D hExc).choose_spec

/-- Universal property of dilatations (`Thm \ref{uni}`). -/
theorem prop_uni_existsUnique (M : Center.{w, v, u} C) (D : CatOverReg.{v', u', v, u} C M.denoms)
    (hExc : DilatationExcProp M D.functor) :
    ∃! F' : Dilatation M ⥤ D.obj, Dilatation.theta M ⋙ F' = D.functor :=
  ⟨dilatationLift M D hExc, theta_comp_dilatationLift M D hExc,
    fun _ hF'' ↦ dilatationLift_unique M D hF'' (theta_comp_dilatationLift M D hExc)⟩

theorem prop_uni_hom_existsUnique (M : Center.{w, v, u} C)
    (D : CatOverReg.{max u v, u, v, u} C M.denoms) (hExc : DilatationExcProp M D.functor) :
    ∃! _ : dilatationCatOverReg M ⟶ D, True :=
  have h := prop_uni_existsUnique M D hExc
  ⟨⟨h.choose, h.choose_spec.1⟩, trivial,
    fun φ _ ↦ CatOverReg.hom_ext (h.unique φ.w h.choose_spec.1)⟩

theorem dilatationExcProp_of_hom (M : Center.{w, v, u} C)
    {D : CatOverReg.{max u v, u, v, u} C M.denoms} (φ : dilatationCatOverReg M ⟶ D) :
    DilatationExcProp M D.functor := by
  rw [← φ.w]; exact dilatationExcProp_comp (dilatationExcProp_theta M) φ.toFunctor

/-- The representable functor `CatOverReg.{max u v, u, v, u} C M.denoms ⥤ Type (max u v)` sending
`D` to `{*}` if `DilatationExcProp M D.functor` holds and `∅` otherwise (`Prop \ref{repre}`). -/
@[expose] def reprFunctor (M : Center.{w, v, u} C) :
    CatOverReg.{max u v, u, v, u} C M.denoms ⥤ Type (max u v) where
  obj D := ULift.{max u v} (PLift (DilatationExcProp M D.functor))
  map φ := TypeCat.ofHom fun x ↦
    ⟨⟨by rw [← φ.w]; exact dilatationExcProp_comp x.down.down φ.toFunctor⟩⟩
  map_id _ := by ext x; exact Subsingleton.elim _ _
  map_comp _ _ := by ext x; exact Subsingleton.elim _ _

@[simp] theorem reprFunctor_obj (M : Center.{w, v, u} C)
    (D : CatOverReg.{max u v, u, v, u} C M.denoms) :
    (reprFunctor M).obj D = ULift.{max u v} (PLift (DilatationExcProp M D.functor)) := rfl
instance instSubsingletonReprFunctorObj (M : Center.{w, v, u} C)
    (D : CatOverReg.{max u v, u, v, u} C M.denoms) : Subsingleton ((reprFunctor M).obj D) := by
  rw [reprFunctor_obj]; infer_instance

/-- `reprFunctor M` is corepresented by `dilatationCatOverReg M` (`Prop \ref{repre}`). -/
noncomputable def reprFunctor_corepresentableBy (M : Center.{w, v, u} C) :
    (reprFunctor M).CorepresentableBy (dilatationCatOverReg M) where
  homEquiv {D} :=
    { toFun := fun φ ↦ ⟨⟨dilatationExcProp_of_hom M φ⟩⟩
      invFun := fun x ↦ (prop_uni_hom_existsUnique M D x.down.down).choose
      left_inv := fun φ ↦
        ((prop_uni_hom_existsUnique M D (dilatationExcProp_of_hom M φ)).unique trivial
          (prop_uni_hom_existsUnique M D (dilatationExcProp_of_hom M φ)).choose_spec.1).symm
      right_inv := fun x ↦ Subsingleton.elim _ x }
  homEquiv_comp _ _ := Subsingleton.elim _ _

/-- Natural isomorphism `coyoneda.obj (Opposite.op (dilatationCatOverReg M)) ≅ reprFunctor M`. -/
noncomputable def reprFunctor_coyonedaIso (M : Center.{w, v, u} C) :
    coyoneda.obj (Opposite.op (dilatationCatOverReg M)) ≅ reprFunctor M :=
  (reprFunctor_corepresentableBy M).toIso
theorem isCorepresentable_reprFunctor (M : Center.{w, v, u} C) :
    (reprFunctor M).IsCorepresentable := (reprFunctor_corepresentableBy M).isCorepresentable

end UniversalProperty

variable {C : Type u} [Category.{v} C]

private theorem isDilFraction_eqToHom_comp {M : Center.{w, v, u} C}
    {A₁ A₂ B₁ B₂ : M.denoms.Localization} (hA : A₁ = A₂) (hB : B₁ = B₂) {g : A₂ ⟶ B₂}
    (hg : IsDilFraction M g) : IsDilFraction M (eqToHom hA ≫ g ≫ eqToHom hB.symm) := by
  subst hA hB; simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hg

section GenericMap
variable {M₁ : Center.{w₁, v, u} C} {M₂ : Center.{w₂, v, u} C}
  (hW : M₁.denoms ≤ M₂.denoms)
  (hfrac : ∀ {A B : M₁.denoms.Localization} {f : A ⟶ B},
    IsDilFraction M₁ f → IsDilFraction M₂ ((locFunctorOfLe hW).map f))

/-- Canonical functor `Dilatation M₁ ⥤ Dilatation M₂` induced by `M₁.denoms ≤ M₂.denoms` when
`locFunctorOfLe hW` preserves fractions. -/
@[expose] noncomputable def subcenterFunctorOfMap : Dilatation M₁ ⥤ Dilatation M₂ where
  obj X := ⟨(locFunctorOfLe hW).obj X.obj⟩
  map f := ⟨(locFunctorOfLe hW).map f.hom, hfrac f.property⟩
  map_id X := WideSubcategory.hom_ext _ ((locFunctorOfLe hW).map_id X.obj)
  map_comp f g := WideSubcategory.hom_ext _ ((locFunctorOfLe hW).map_comp f.hom g.hom)

theorem subcenterFunctorOfMap_comp_toLocalization :
    subcenterFunctorOfMap hW hfrac ⋙ Dilatation.toLocalization M₂ =
      Dilatation.toLocalization M₁ ⋙ locFunctorOfLe hW := rfl

theorem theta_comp_subcenterFunctorOfMap :
    Dilatation.theta M₁ ⋙ subcenterFunctorOfMap hW hfrac = Dilatation.theta M₂ :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y a ↦ by
    apply WideSubcategory.hom_ext
    have hmap := locFunctorOfLe_map_Q hW a
    change (locFunctorOfLe hW).map (M₁.denoms.Q.map a) =
      𝟙 (M₂.denoms.Q.obj X) ≫ M₂.denoms.Q.map a ≫ 𝟙 (M₂.denoms.Q.obj Y) at hmap ⊢
    rw [hmap, Category.id_comp, Category.comp_id]

theorem faithful_subcenterFunctorOfMap_of_loc (hloc : (locFunctorOfLe hW).Faithful) :
    (subcenterFunctorOfMap hW hfrac).Faithful :=
  have : (subcenterFunctorOfMap hW hfrac ⋙ Dilatation.toLocalization M₂).Faithful := by
    rw [subcenterFunctorOfMap_comp_toLocalization]
    exact Functor.Faithful.comp (Dilatation.toLocalization M₁) _
  Functor.Faithful.of_comp (subcenterFunctorOfMap hW hfrac) (Dilatation.toLocalization M₂)
end GenericMap

/-- Restrict a center `M` to a subset `K : Set M.index` of indices. -/
@[expose] def Center.restrict (M : Center.{w, v, u} C) (K : Set M.index) : Center.{w, v, u} C where
  index := K; dom k := M.dom k.1; cod k := M.cod k.1
  denom k := M.denom k.1; sieve k := M.sieve k.1
theorem Center.restrict_denoms_le (M : Center.{w, v, u} C) (K : Set M.index) :
    (M.restrict K).denoms ≤ M.denoms := by rintro _ _ _ ⟨k⟩; exact Center.denoms.mk k.1

section Restrict
variable (M : Center.{w, v, u} C) (K : Set M.index)

theorem isDilFraction_locFunctorOfLe_restrict {A B : (M.restrict K).denoms.Localization}
    {f : A ⟶ B} (hf : IsDilFraction (M.restrict K) f) :
    IsDilFraction M ((locFunctorOfLe (M.restrict_denoms_le K)).map f) := by
  induction hf with
  | @ofHom X Y a =>
    rw [locFunctorOfLe_map_Q]
    exact isDilFraction_eqToHom_comp (locFunctorOfLe_obj _ X) (locFunctorOfLe_obj _ Y)
      (IsDilFraction.ofHom a)
  | @single X k n hn =>
    rw [Functor.map_comp, locFunctorOfLe_map_Q, locFunctorOfLe_map_wInv]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hmem := isDilFraction_eqToHom_comp (locFunctorOfLe_obj (M.restrict_denoms_le K) X)
      (locFunctorOfLe_obj (M.restrict_denoms_le K) (M.dom k.1))
      (IsDilFraction.single (M := M) k.1 n hn)
    rw [Category.assoc] at hmem; exact hmem
  | comp _ _ ih₁ ih₂ => rw [Functor.map_comp]; exact IsDilFraction.comp ih₁ ih₂

/-- Canonical functor `Dilatation (M.restrict K) ⥤ Dilatation M` (`Prop \ref{fi}`). -/
@[expose] noncomputable def subcenterInclusionFunctor :
    Dilatation (M.restrict K) ⥤ Dilatation M :=
  subcenterFunctorOfMap (M.restrict_denoms_le K) (isDilFraction_locFunctorOfLe_restrict M K)

theorem subcenterInclusionFunctor_comp_toLocalization :
    subcenterInclusionFunctor M K ⋙ Dilatation.toLocalization M =
      Dilatation.toLocalization (M.restrict K) ⋙ locFunctorOfLe (M.restrict_denoms_le K) := rfl
theorem theta_comp_subcenterInclusionFunctor :
    Dilatation.theta (M.restrict K) ⋙ subcenterInclusionFunctor M K = Dilatation.theta M :=
  theta_comp_subcenterFunctorOfMap _ _

private theorem eq_locFunctorOfLe_obj {W₁ W₂ : MorphismProperty C} (h : W₁ ≤ W₂)
    (A : W₂.Localization) : A = (locFunctorOfLe h).obj (W₁.Q.obj A.as.obj) := by
  rcases A with ⟨⟨_⟩⟩; rfl

private theorem locFunctorOfLe_conj_Q {W₁ W₂ : MorphismProperty C} (h : W₁ ≤ W₂)
    {X Y : C} (a : X ⟶ Y) (hX : W₁.Q.obj (W₂.Q.obj X).as.obj = W₁.Q.obj X := rfl)
    (hY : W₁.Q.obj Y = W₁.Q.obj (W₂.Q.obj Y).as.obj := rfl) :
    eqToHom (eq_locFunctorOfLe_obj h (W₂.Q.obj X)) ≫
      (locFunctorOfLe h).map (eqToHom hX ≫ W₁.Q.map a ≫ eqToHom hY) ≫
        eqToHom (eq_locFunctorOfLe_obj h (W₂.Q.obj Y)).symm = W₂.Q.map a := by
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, locFunctorOfLe_map_Q]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, Category.comp_id]

private theorem locFunctorOfLe_conj_single {W₁ W₂ : MorphismProperty C} (h : W₁ ≤ W₂)
    {X Z Y : C} (d : Z ⟶ Y) (hd : W₁ d) (n : X ⟶ Y)
    (hX : W₁.Q.obj (W₂.Q.obj X).as.obj = W₁.Q.obj X := rfl)
    (hZ : W₁.Q.obj Z = W₁.Q.obj (W₂.Q.obj Z).as.obj := rfl) :
    eqToHom (eq_locFunctorOfLe_obj h (W₂.Q.obj X)) ≫
      (locFunctorOfLe h).map (eqToHom hX ≫ (W₁.Q.map n ≫ wInv d hd) ≫ eqToHom hZ) ≫
        eqToHom (eq_locFunctorOfLe_obj h (W₂.Q.obj Z)).symm = W₂.Q.map n ≫ wInv d (h d hd) := by
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    locFunctorOfLe_map_Q, locFunctorOfLe_map_wInv]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, Category.comp_id]

private theorem exists_preimage_isDilFraction_restrict
    (hmin : ∀ i : M.index, i ∉ K → M.sieve i ≤ generatedSieveOver (M.denom i))
    {A B : M.denoms.Localization} {g : A ⟶ B} (hg : IsDilFraction M g) :
    ∃ g₀ : (M.restrict K).denoms.Q.obj A.as.obj ⟶ (M.restrict K).denoms.Q.obj B.as.obj,
      IsDilFraction (M.restrict K) g₀ ∧
        eqToHom (eq_locFunctorOfLe_obj (M.restrict_denoms_le K) A) ≫
          (locFunctorOfLe (M.restrict_denoms_le K)).map g₀ ≫
            eqToHom (eq_locFunctorOfLe_obj (M.restrict_denoms_le K) B).symm = g := by
  induction hg with
  | @ofHom X Y a =>
    exact ⟨_, isDilFraction_eqToHom_comp rfl rfl (IsDilFraction.ofHom a),
      locFunctorOfLe_conj_Q (M.restrict_denoms_le K) a⟩
  | @single X i n hn =>
    by_cases hi : i ∈ K
    · exact ⟨_, isDilFraction_eqToHom_comp rfl rfl
          (IsDilFraction.single (M := M.restrict K) ⟨i, hi⟩ n hn),
        locFunctorOfLe_conj_single (M.restrict_denoms_le K) (M.denom i)
          (Center.denoms.mk (M := M.restrict K) ⟨i, hi⟩) n⟩
    · rcases (generatedSieveOver_apply (M.denom i) n).mp (hmin i hi _ hn) with ⟨m, rfl⟩
      refine ⟨_, isDilFraction_eqToHom_comp rfl rfl (IsDilFraction.ofHom m), ?_⟩
      have hw₂ : M.denoms.Q.map (M.denom i) ≫ wInv (M.denom i) (Center.denoms.mk i) =
          𝟙 (M.denoms.Q.obj (M.dom i)) := (wIso (M.denom i) (Center.denoms.mk i)).hom_inv_id
      rw [M.denoms.Q.map_comp, Category.assoc, hw₂, Category.comp_id]
      exact locFunctorOfLe_conj_Q (M.restrict_denoms_le K) m
  | comp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨g₀, hg₀, rfl⟩; rcases ih₂ with ⟨g₁, hg₁, rfl⟩
    refine ⟨g₀ ≫ g₁, IsDilFraction.comp hg₀ hg₁, ?_⟩
    rw [Functor.map_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- If `M.sieve i ≤ generatedSieveOver (M.denom i)` for all `i ∉ K`, then
`subcenterInclusionFunctor M K` is full (`Prop \ref{fi}` (1)). -/
theorem full_subcenterInclusionFunctor_of_minimal
    (hmin : ∀ i : M.index, i ∉ K → M.sieve i ≤ generatedSieveOver (M.denom i)) :
    (subcenterInclusionFunctor M K).Full where
  map_surjective {X Y} f := by
    obtain ⟨g₀, hg₀, hmap⟩ := exists_preimage_isDilFraction_restrict M K hmin f.property
    have hX : (M.restrict K).denoms.Q.obj ((subcenterInclusionFunctor M K).obj X).obj.as.obj =
        X.obj := by rcases X with ⟨⟨⟨_⟩⟩⟩; rfl
    have hY : (M.restrict K).denoms.Q.obj ((subcenterInclusionFunctor M K).obj Y).obj.as.obj =
        Y.obj := by rcases Y with ⟨⟨⟨_⟩⟩⟩; rfl
    refine ⟨⟨_, isDilFraction_eqToHom_comp hX.symm hY.symm hg₀⟩, WideSubcategory.hom_ext _ ?_⟩
    change (locFunctorOfLe (M.restrict_denoms_le K)).map (eqToHom hX.symm ≫ g₀ ≫ eqToHom hY) = f.hom
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]; exact Eq.trans (by rfl) hmap
theorem full_subcenterInclusionFunctor_of_eq_generatedSieveOver
    (heq : ∀ i : M.index, i ∉ K → M.sieve i = generatedSieveOver (M.denom i)) :
    (subcenterInclusionFunctor M K).Full :=
  full_subcenterInclusionFunctor_of_minimal M K fun i hi ↦ (heq i hi).le

/-- If `locFunctorOfLe (M.restrict_denoms_le K)` is faithful, then `subcenterInclusionFunctor M K`
is faithful (`Prop \ref{fi}` (2)). -/
theorem faithful_subcenterInclusionFunctor_of_loc
    (hloc : (locFunctorOfLe (M.restrict_denoms_le K)).Faithful) :
    (subcenterInclusionFunctor M K).Faithful :=
  faithful_subcenterFunctorOfMap_of_loc _ _ hloc

end Restrict
end Papers.arxiv_2305_11303
