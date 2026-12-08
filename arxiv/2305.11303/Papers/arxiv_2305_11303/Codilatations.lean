module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mayeux, "Dilatations of categories",
   arXiv:2305.11303 (v2), https://arxiv.org/abs/2305.11303. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11303.Prerequisites.CategoryTheory.Functor.Cosieve.Basic
public import Papers.arxiv_2305_11303.UniversalProperty

/-!
# Codilatations of Categories

Formalizes Section 4 ("Codilatations of categories", `L857-913`) of Arnaud
Mayeux's "Dilatations of categories" (`arXiv:2305.11303v2`), working under standard Lean axioms
(`Dil_Cat_12112024arxiv.tex`).

## Main declarations

* `Cocenter`, `CocenterDenoms`, `Cocenter.denoms`, `Cocenter.denoms.mk` (`Def 4.1`).
* `Cocenter.toOpCenter`, `Cocenter.toOpCenter_denoms` (`Fact 4.2`).
* `Codilatation` (`Def 4.3`).
* `opLocalizationEquiv`, `q_rightOp_comp_opLocalizationEquiv_functor`, `isRegOver_op_iff`:
  canonical equivalence `(W.op.Localization)ᵒᵖ ≌ W.Localization` and opposite invariance of
  regularity.
* `Codilatation.upsilon`, `Codilatation.frac`, `Codilatation.upsilon_map_comp_frac`,
  `codilatation_propdil_existsUnique` (`Prop 4.5 (1)`).
* `Codilatation.toLocalization`, `Codilatation.upsilon_comp_toLocalization`,
  `Codilatation.instFaithfulToLocalization` (`Prop 4.5 (2)`).
* `isRegOver_upsilon`, `codilatationCatOverReg` (`Prop 4.5 (3)`).
* `CodilatationExcProp`, `codilatationExcProp_iff_op`, `codilatation_uni_existsUnique`,
  `codilatationReprFunctor`, `codilatationReprFunctor_corepresentableBy`,
  `codilatationReprFunctor_coyonedaIso`, `isCorepresentable_codilatationReprFunctor`
  (`Prop 4.5 (4)`).

## Formalization notes

None for this module.
-/

public section

universe w v u v' u' v'' u''

namespace Papers.arxiv_2305_11303

open CategoryTheory CategoryTheory.Category CategoryTheory.Localization
open CategoryTheory.Localization.Construction
open PaperLib.CategoryTheory (Cosieve Copresieve)

section Cocenter

/-- A cocenter in a category `C` is a family `{[V_i, d_i]}_{i ∈ I}` indexed by `index : Type w`,
where each `denom i : dom i ⟶ cod i` is a morphism in `C` and `cosieve i : Cosieve (dom i)` is a
cosieve from its domain. -/
structure Cocenter.{w', v₁, u₁} (C : Type u₁) [Category.{v₁} C] where
  /-- Index type of the cocenter. -/
  index : Type w'
  /-- Domain object of the `i`-th denominator. -/
  dom : index → C
  /-- Codomain object of the `i`-th denominator. -/
  cod : index → C
  /-- Denominator morphism `d_i : dom i ⟶ cod i`. -/
  denom : ∀ i : index, dom i ⟶ cod i
  /-- Cosieve `V_i` from `dom i`. -/
  cosieve : ∀ i : index, Cosieve (dom i)

variable {C : Type u} [Category.{v} C]

/-- Inductive morphism property `{d_i}_{i ∈ I}` of denominators of a cocenter `V`. -/
inductive CocenterDenoms (V : Cocenter.{w, v, u} C) : MorphismProperty C
  | mk (i : V.index) : CocenterDenoms V (V.denom i)

/-- The morphism property `{d_i}_{i ∈ I}` of denominators of a cocenter `V`. -/
@[expose] def Cocenter.denoms (V : Cocenter.{w, v, u} C) : MorphismProperty C :=
  CocenterDenoms V

/-- Constructor for membership of `V.denom i` in `V.denoms`. -/
theorem Cocenter.denoms.mk {V : Cocenter.{w, v, u} C} (i : V.index) : V.denoms (V.denom i) :=
  CocenterDenoms.mk i

/-- View a cocenter `V` in `C` as a center in the opposite category `Cᵒᵖ`, replacing each cosieve
`V.cosieve i` on `V.dom i` by its dual sieve over `Opposite.op (V.dom i)`. -/
@[expose] def Cocenter.toOpCenter (V : Cocenter.{w, v, u} C) : Center.{w, v, u} Cᵒᵖ where
  index := V.index
  dom i := Opposite.op (V.cod i)
  cod i := Opposite.op (V.dom i)
  denom i := (V.denom i).op
  sieve i := (V.cosieve i).toSieveOp

/-- The denominator class of `V.toOpCenter` in `Cᵒᵖ` is the opposite of `V.denoms`. -/
theorem Cocenter.toOpCenter_denoms (V : Cocenter.{w, v, u} C) :
    V.toOpCenter.denoms = V.denoms.op := by
  funext X Y f
  rcases X with ⟨X⟩; rcases Y with ⟨Y⟩; rcases f with ⟨f⟩
  refine propext ⟨?_, ?_⟩
  · intro hf; cases hf with | mk i => exact Cocenter.denoms.mk i
  · intro hf; cases hf with | mk i => exact Center.denoms.mk (M := V.toOpCenter) i

/-- The codilatation `C[{V_i ∘ (d_i)⁻¹}_{i ∈ I}]` of `C` with cocenter `V`, defined as the
opposite category of the dilatation of `Cᵒᵖ` with center `V.toOpCenter`. -/
abbrev Codilatation (V : Cocenter.{w, v, u} C) : Type u :=
  (Dilatation V.toOpCenter)ᵒᵖ

end Cocenter

section OppositeLocalization

variable {C : Type u} [Category.{v} C]

private theorem isInvertedBy_q_op (W : MorphismProperty C) : W.op.IsInvertedBy W.Q.op := by
  intro X Y f hf
  have : IsIso (W.Q.map f.unop) := W.Q_inverts f.unop hf
  change IsIso (W.Q.map f.unop).op; infer_instance

private theorem isInvertedBy_q_op_rightOp (W : MorphismProperty C) :
    W.IsInvertedBy W.op.Q.rightOp := by
  intro X Y f hf
  have : IsIso (W.op.Q.map f.op) := W.op.Q_inverts f.op hf
  change IsIso (W.op.Q.map f.op).op; infer_instance

private theorem rightOp_comp_leftOp_eq_unop {A : Type u} [Category.{v} A]
    {B : Type u'} [Category.{v'} B] {D : Type u''} [Category.{v''} D]
    (F : Aᵒᵖ ⥤ B) (G : B ⥤ Dᵒᵖ) : F.rightOp ⋙ G.leftOp = (F ⋙ G).unop := rfl

private theorem op_comp_leftOp_eq_leftOp {A : Type u} [Category.{v} A]
    {B : Type u'} [Category.{v'} B] {D : Type u''} [Category.{v''} D]
    (F : A ⥤ B) (G : B ⥤ Dᵒᵖ) : F.op ⋙ G.leftOp = (F ⋙ G).leftOp := rfl

/-- Canonical equivalence `(W.op.Localization)ᵒᵖ ≌ W.Localization` identifying the opposite of the
localization of `Cᵒᵖ` at `W.op` with the localization of `C` at `W`. -/
noncomputable def opLocalizationEquiv (W : MorphismProperty C) :
    (W.op.Localization)ᵒᵖ ≌ W.Localization :=
  let F₀ : W.op.Localization ⥤ (W.Localization)ᵒᵖ :=
    Localization.Construction.lift W.Q.op (isInvertedBy_q_op W)
  let F : (W.op.Localization)ᵒᵖ ⥤ W.Localization := F₀.leftOp
  let G : W.Localization ⥤ (W.op.Localization)ᵒᵖ :=
    Localization.Construction.lift W.op.Q.rightOp (isInvertedBy_q_op_rightOp W)
  have hF : W.op.Q.rightOp ⋙ F = W.Q := by
    change W.op.Q.rightOp ⋙ F₀.leftOp = W.Q
    rw [rightOp_comp_leftOp_eq_unop, Localization.Construction.fac W.Q.op (isInvertedBy_q_op W)]
    rfl
  have hG : W.Q ⋙ G = W.op.Q.rightOp :=
    Localization.Construction.fac W.op.Q.rightOp (isInvertedBy_q_op_rightOp W)
  have hGF : G ⋙ F = 𝟭 W.Localization := by
    apply Localization.Construction.uniq
    rw [← Functor.assoc, hG, hF, Functor.comp_id]
  have hFG₀ : F₀ ⋙ G.leftOp = 𝟭 W.op.Localization := by
    apply Localization.Construction.uniq
    rw [← Functor.assoc, Localization.Construction.fac W.Q.op (isInvertedBy_q_op W),
      op_comp_leftOp_eq_leftOp, hG, Functor.comp_id]
    rfl
  have hFG : F ⋙ G = 𝟭 (W.op.Localization)ᵒᵖ := by
    change (F₀ ⋙ G.leftOp).op = (𝟭 W.op.Localization).op
    exact congrArg Functor.op hFG₀
  CategoryTheory.Equivalence.mk F G (eqToIso hFG.symm) (eqToIso hGF)

/-- The canonical equivalence `opLocalizationEquiv W` strictly intertwines `W.op.Q.rightOp` with
`W.Q`. -/
theorem q_rightOp_comp_opLocalizationEquiv_functor (W : MorphismProperty C) :
    W.op.Q.rightOp ⋙ (opLocalizationEquiv W).functor = W.Q := by
  change W.op.Q.rightOp ⋙
    (Localization.Construction.lift W.Q.op (isInvertedBy_q_op W)).leftOp = W.Q
  rw [rightOp_comp_leftOp_eq_unop, Localization.Construction.fac W.Q.op (isInvertedBy_q_op W)]
  rfl

private theorem map_op_eq_op_map {W : MorphismProperty C} {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) : W.op.map F.op = (W.map F).op := by
  funext X Y f
  rcases X with ⟨X⟩; rcases Y with ⟨Y⟩; rcases f with ⟨f⟩
  refine propext ⟨?_, ?_⟩
  · rintro ⟨A, B, g, hg, ⟨e⟩⟩
    exact ⟨B.unop, A.unop, g.unop, hg, ⟨Arrow.isoMk
      { hom := e.inv.right.unop, inv := e.hom.right.unop
        hom_inv_id := by rw [← unop_comp, ← Arrow.comp_right, e.hom_inv_id]; rfl
        inv_hom_id := by rw [← unop_comp, ← Arrow.comp_right, e.inv_hom_id]; rfl }
      { hom := e.inv.left.unop, inv := e.hom.left.unop
        hom_inv_id := by rw [← unop_comp, ← Arrow.comp_left, e.hom_inv_id]; rfl
        inv_hom_id := by rw [← unop_comp, ← Arrow.comp_left, e.inv_hom_id]; rfl }
      (congrArg Quiver.Hom.unop e.inv.w).symm⟩⟩
  · rintro ⟨A, B, g, hg, ⟨e⟩⟩
    exact ⟨Opposite.op B, Opposite.op A, g.op, hg, ⟨Arrow.isoMk
      { hom := e.inv.right.op, inv := e.hom.right.op
        hom_inv_id := by rw [← op_comp, ← Arrow.comp_right, e.hom_inv_id]; rfl
        inv_hom_id := by rw [← op_comp, ← Arrow.comp_right, e.inv_hom_id]; rfl }
      { hom := e.inv.left.op, inv := e.hom.left.op
        hom_inv_id := by rw [← op_comp, ← Arrow.comp_left, e.hom_inv_id]; rfl
        inv_hom_id := by rw [← op_comp, ← Arrow.comp_left, e.inv_hom_id]; rfl }
      (congrArg Quiver.Hom.op e.inv.w).symm⟩⟩

private theorem faithful_rightOp_iff {A : Type u} [Category.{v} A]
    {B : Type u'} [Category.{v'} B] (F : Aᵒᵖ ⥤ B) : F.rightOp.Faithful ↔ F.Faithful :=
  ⟨fun _ ↦ ⟨fun hfg ↦ Quiver.Hom.unop_inj (F.rightOp.map_injective (congrArg Quiver.Hom.op hfg))⟩,
   fun _ ↦ ⟨fun hfg ↦ Quiver.Hom.op_inj (F.map_injective (congrArg Quiver.Hom.unop hfg))⟩⟩

private theorem faithful_Q_op_iff {D : Type u'} [Category.{v'} D] (W : MorphismProperty D) :
    W.op.Q.Faithful ↔ W.Q.Faithful := by
  rw [← faithful_rightOp_iff W.op.Q]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← q_rightOp_comp_opLocalizationEquiv_functor W]
    exact Functor.Faithful.comp W.op.Q.rightOp (opLocalizationEquiv W).functor
  · have : (W.op.Q.rightOp ⋙ (opLocalizationEquiv W).functor).Faithful := by
      rw [q_rightOp_comp_opLocalizationEquiv_functor W]; exact h
    exact Functor.Faithful.of_comp W.op.Q.rightOp (opLocalizationEquiv W).functor

/-- Regularity of a functor over a morphism property is invariant under passing to opposite
categories. -/
theorem isRegOver_op_iff {W : MorphismProperty C} {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    IsRegOver W.op F.op ↔ IsRegOver W F := by
  rw [isRegOver_iff, isRegOver_iff, map_op_eq_op_map F]
  exact faithful_Q_op_iff (W.map F)

end OppositeLocalization

section CodilatationProperties

variable {C : Type u} [Category.{v} C]

namespace Codilatation

variable (V : Cocenter.{w, v, u} C)

/-- The canonical functor `Υ : C ⥤ Codilatation V` induced by `Dilatation.theta V.toOpCenter`. -/
@[expose] noncomputable def upsilon : C ⥤ Codilatation V where
  obj X := Opposite.op (Dilatation.mkObj V.toOpCenter (Opposite.op X))
  map a := (Dilatation.ofHom V.toOpCenter a.op).op
  map_id X := by simp
  map_comp a b := by simp

@[simp] theorem upsilon_obj (X : C) :
    (upsilon V).obj X = Opposite.op (Dilatation.mkObj V.toOpCenter (Opposite.op X)) := rfl

@[simp] theorem upsilon_map {X Y : C} (a : X ⟶ Y) :
    (upsilon V).map a = (Dilatation.ofHom V.toOpCenter a.op).op := rfl

/-- The generating cofraction `v ∘ (d_i)⁻¹ : Υ(cod i) ⟶ Υ(Y)` in `Codilatation V` for
`i : V.index` and `v : V.dom i ⟶ Y` in `V.cosieve i`. -/
@[expose] noncomputable def frac {Y : C} (i : V.index) (v : V.dom i ⟶ Y) (hv : V.cosieve i v) :
    (upsilon V).obj (V.cod i) ⟶ (upsilon V).obj Y :=
  (Dilatation.frac V.toOpCenter i v.op hv).op

/-- Composition with `Υ(d_i)` recovers `Υ(v)` from the generating cofraction `frac V i v hv`. -/
theorem upsilon_map_comp_frac {Y : C} (i : V.index) (v : V.dom i ⟶ Y) (hv : V.cosieve i v) :
    (upsilon V).map (V.denom i) ≫ frac V i v hv = (upsilon V).map v :=
  Quiver.Hom.unop_inj (Dilatation.frac_comp_ofHom V.toOpCenter i v.op hv)

private noncomputable def locEquivOfEq {A : Type u} [Category.{v} A]
    {W₁ W₂ : MorphismProperty A} (h : W₁ = W₂) : W₁.Localization ≌ W₂.Localization := by
  subst h; exact CategoryTheory.Equivalence.refl

private theorem q_comp_locEquivOfEq_functor {A : Type u} [Category.{v} A]
    {W₁ W₂ : MorphismProperty A} (h : W₁ = W₂) :
    W₁.Q ⋙ (locEquivOfEq h).functor = W₂.Q := by
  subst h; rfl

/-- Canonical functor `Codilatation V ⥤ V.denoms.Localization` obtained by dualizing
`Dilatation.toLocalization V.toOpCenter` and identifying `(V.denoms.op.Localization)ᵒᵖ` with
`V.denoms.Localization`. -/
noncomputable def toLocalization : Codilatation V ⥤ V.denoms.Localization :=
  (Dilatation.toLocalization V.toOpCenter).op ⋙
    (locEquivOfEq V.toOpCenter_denoms).functor.op ⋙
      (opLocalizationEquiv V.denoms).functor

/-- Composing `Codilatation.upsilon V` with `Codilatation.toLocalization V` yields `V.denoms.Q`. -/
theorem upsilon_comp_toLocalization : upsilon V ⋙ toLocalization V = V.denoms.Q := by
  have hu : upsilon V = (Dilatation.theta V.toOpCenter).rightOp := rfl
  have h₁ : (Dilatation.theta V.toOpCenter).rightOp ⋙
      (Dilatation.toLocalization V.toOpCenter).op = V.toOpCenter.denoms.Q.rightOp :=
    congrArg Functor.rightOp (Dilatation.theta_comp_toLocalization V.toOpCenter)
  have h₂ : V.toOpCenter.denoms.Q.rightOp ⋙ (locEquivOfEq V.toOpCenter_denoms).functor.op =
      V.denoms.op.Q.rightOp :=
    congrArg Functor.rightOp (q_comp_locEquivOfEq_functor V.toOpCenter_denoms)
  rw [hu, toLocalization, ← Functor.assoc, h₁, ← Functor.assoc, h₂,
    q_rightOp_comp_opLocalizationEquiv_functor V.denoms]

/-- The canonical functor `Codilatation V ⥤ V.denoms.Localization` is faithful. -/
instance instFaithfulToLocalization : (toLocalization V).Faithful := by
  dsimp only [toLocalization]; exact Functor.Faithful.comp _ _

end Codilatation

/-- For every `i : V.index` and `v : V.dom i ⟶ Y` in `V.cosieve i`, there exists a unique morphism
`b : Υ(cod i) ⟶ Υ(Y)` in `Codilatation V` with `Υ(d_i) ≫ b = Υ(v)`. -/
theorem codilatation_propdil_existsUnique (V : Cocenter.{w, v, u} C) {Y : C} (i : V.index)
    (v : V.dom i ⟶ Y) (hv : V.cosieve i v) :
    ∃! b : (Codilatation.upsilon V).obj (V.cod i) ⟶ (Codilatation.upsilon V).obj Y,
      (Codilatation.upsilon V).map (V.denom i) ≫ b = (Codilatation.upsilon V).map v := by
  refine ⟨Codilatation.frac V i v hv, Codilatation.upsilon_map_comp_frac V i v hv, fun b hb ↦ ?_⟩
  have huniq := Dilatation.propdil_existsUnique V.toOpCenter i v.op hv
  have hb' : b.unop ≫ (Dilatation.theta V.toOpCenter).map (V.toOpCenter.denom i) =
      (Dilatation.theta V.toOpCenter).map v.op := congrArg Quiver.Hom.unop hb
  have hfrac' : Dilatation.frac V.toOpCenter i v.op hv ≫
      (Dilatation.theta V.toOpCenter).map (V.toOpCenter.denom i) =
      (Dilatation.theta V.toOpCenter).map v.op :=
    Dilatation.frac_comp_ofHom V.toOpCenter i v.op hv
  exact Quiver.Hom.unop_inj (huniq.unique hb' hfrac')

/-- The canonical functor `Codilatation.upsilon V` is `V.denoms`-regular. -/
theorem isRegOver_upsilon (V : Cocenter.{w, v, u} C) :
    IsRegOver V.denoms (Codilatation.upsilon V) :=
  (isRegOver_iff V.denoms _).mpr <| Functor.Faithful.of_comp_eq <|
    Localization.Construction.fac (Codilatation.toLocalization V) <| by
      rw [MorphismProperty.IsInvertedBy.map_iff, Codilatation.upsilon_comp_toLocalization V]
      exact V.denoms.Q_inverts

/-- Every codilatation `Codilatation V` with `Codilatation.upsilon V` belongs to
`CatOverReg.{max u v, u, v, u} C V.denoms`. -/
@[expose] noncomputable def codilatationCatOverReg (V : Cocenter.{w, v, u} C) :
    CatOverReg.{max u v, u, v, u} C V.denoms where
  obj := Codilatation V; functor := Codilatation.upsilon V; reg := isRegOver_upsilon V

@[simp] theorem codilatationCatOverReg_obj (V : Cocenter.{w, v, u} C) :
    (codilatationCatOverReg V).obj = Codilatation V := rfl

@[simp] theorem codilatationCatOverReg_functor (V : Cocenter.{w, v, u} C) :
    (codilatationCatOverReg V).functor = Codilatation.upsilon V := rfl

/-- Cosieve excitation condition for `F : C ⥤ D'` with respect to a cocenter `V`:
`CoS^{D'}_{F(V_i)} ≤ CoS^{D'}_{F(d_i)}` for all `i : V.index`. -/
def CodilatationExcProp (V : Cocenter.{w, v, u} C) {D' : Type u'} [Category.{v'} D']
    (F : C ⥤ D') : Prop :=
  ∀ i : V.index, (V.cosieve i).functorPushforward F ≤ generatedCosieveFrom (F.map (V.denom i))

/-- Opposite duality identifies `CodilatationExcProp V F` with
`DilatationExcProp V.toOpCenter F.op`. -/
theorem codilatationExcProp_iff_op (V : Cocenter.{w, v, u} C) {D' : Type u'} [Category.{v'} D']
    (F : C ⥤ D') : CodilatationExcProp V F ↔ DilatationExcProp V.toOpCenter F.op := by
  rw [dilatationExcProp_iff_exists_lift]
  have hdual : CodilatationExcProp V F ↔
      ∀ i : V.index, (V.toOpCenter.sieve i).functorPushforward F.op ≤
        generatedSieveOver (F.op.map (V.toOpCenter.denom i)) := by
    refine forall_congr' fun i ↦ ?_
    rw [← (Cosieve.equivSieveOp (F.obj (V.dom i))).le_iff_le]
    simp only [Cosieve.equivSieveOp_apply, cosieve_functorPushforward_toSieveOp,
      generatedCosieveFrom_toSieveOp]
    rfl
  rw [hdual]
  refine ⟨fun h i X n hn ↦ ?_, fun h i A f ⟨X, n, s, hn, hf⟩ ↦ ?_⟩
  · have hm : (V.toOpCenter.sieve i).functorPushforward F.op (F.op.map n) :=
      ⟨X, n, 𝟙 _, hn, (Category.id_comp _).symm⟩
    obtain ⟨t, ht⟩ :=
      (generatedSieveOver_apply (F.op.map (V.toOpCenter.denom i)) (F.op.map n)).mp (h i _ hm)
    exact ⟨t, ht.symm⟩
  · obtain ⟨t, ht⟩ := h i n hn
    rw [hf, generatedSieveOver_apply]
    exact ⟨s ≫ t, by rw [← ht, Category.assoc]⟩

private theorem codilatationExcProp_comp {V : Cocenter.{w, v, u} C}
    {D' : Type u'} [Category.{v'} D'] {F : C ⥤ D'} (hF : CodilatationExcProp V F)
    {E' : Type u''} [Category.{v''} E'] (G : D' ⥤ E') : CodilatationExcProp V (F ⋙ G) := by
  rw [codilatationExcProp_iff_op] at hF ⊢
  exact dilatationExcProp_comp hF G.op

private theorem codilatationExcProp_upsilon (V : Cocenter.{w, v, u} C) :
    CodilatationExcProp V (Codilatation.upsilon V) := by
  rw [codilatationExcProp_iff_op]
  have hθ : (Codilatation.upsilon V).op =
      Dilatation.theta V.toOpCenter ⋙ (opOpEquivalence (Dilatation V.toOpCenter)).inverse := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
    change (Dilatation.ofHom V.toOpCenter f).op.op =
      eqToHom rfl ≫ (Dilatation.ofHom V.toOpCenter f).op.op ≫ eqToHom rfl
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [hθ]
  exact dilatationExcProp_comp (dilatationExcProp_theta V.toOpCenter) _

private theorem isRegOver_of_eq {A : Type u} [Category.{v} A] {W₁ W₂ : MorphismProperty A}
    (h : W₁ = W₂) {D : Type u'} [Category.{v'} D] {F : A ⥤ D} (hF : IsRegOver W₁ F) :
    IsRegOver W₂ F := by
  subst h; exact hF

/-- Universal property of codilatations: every `V.denoms`-regular functor `D` satisfying
`CodilatationExcProp V D.functor` factors uniquely through `Codilatation.upsilon V`. -/
theorem codilatation_uni_existsUnique (V : Cocenter.{w, v, u} C)
    (D : CatOverReg.{v', u', v, u} C V.denoms) (hExc : CodilatationExcProp V D.functor) :
    ∃! F' : Codilatation V ⥤ D.obj, Codilatation.upsilon V ⋙ F' = D.functor := by
  let Dop : CatOverReg.{v', u', v, u} Cᵒᵖ V.toOpCenter.denoms :=
    { obj := D.objᵒᵖ, functor := D.functor.op
      reg := isRegOver_of_eq V.toOpCenter_denoms.symm ((isRegOver_op_iff D.functor).mpr D.reg) }
  obtain ⟨G, hG, hGuniq⟩ :=
    prop_uni_existsUnique V.toOpCenter Dop ((codilatationExcProp_iff_op V D.functor).mp hExc)
  refine ⟨G.leftOp, ?_, fun F' hF' ↦ ?_⟩
  · change (Dilatation.theta V.toOpCenter).rightOp ⋙ G.leftOp = D.functor
    rw [rightOp_comp_leftOp_eq_unop, hG]; rfl
  · have hF'op : Dilatation.theta V.toOpCenter ⋙ F'.rightOp = Dop.functor :=
      congrArg Functor.op hF'
    exact congrArg Functor.leftOp (hGuniq F'.rightOp hF'op)

private theorem codilatation_uni_hom_existsUnique (V : Cocenter.{w, v, u} C)
    (D : CatOverReg.{max u v, u, v, u} C V.denoms) (hExc : CodilatationExcProp V D.functor) :
    ∃! _ : codilatationCatOverReg V ⟶ D, True :=
  have h := codilatation_uni_existsUnique V D hExc
  ⟨⟨h.choose, h.choose_spec.1⟩, trivial,
    fun φ _ ↦ CatOverReg.hom_ext (h.unique φ.w h.choose_spec.1)⟩

private theorem codilatationExcProp_of_hom (V : Cocenter.{w, v, u} C)
    {D : CatOverReg.{max u v, u, v, u} C V.denoms} (φ : codilatationCatOverReg V ⟶ D) :
    CodilatationExcProp V D.functor := by
  rw [← φ.w]; exact codilatationExcProp_comp (codilatationExcProp_upsilon V) φ.toFunctor

/-- The representable functor `CatOverReg.{max u v, u, v, u} C V.denoms ⥤ Type (max u v)` sending
`D` to `{*}` if `CodilatationExcProp V D.functor` holds and `∅` otherwise. -/
@[expose] def codilatationReprFunctor (V : Cocenter.{w, v, u} C) :
    CatOverReg.{max u v, u, v, u} C V.denoms ⥤ Type (max u v) where
  obj D := ULift.{max u v} (PLift (CodilatationExcProp V D.functor))
  map φ := TypeCat.ofHom fun x ↦
    ⟨⟨by rw [← φ.w]; exact codilatationExcProp_comp x.down.down φ.toFunctor⟩⟩
  map_id _ := by ext x; exact Subsingleton.elim _ _
  map_comp _ _ := by ext x; exact Subsingleton.elim _ _

@[simp] theorem codilatationReprFunctor_obj (V : Cocenter.{w, v, u} C)
    (D : CatOverReg.{max u v, u, v, u} C V.denoms) :
    (codilatationReprFunctor V).obj D =
      ULift.{max u v} (PLift (CodilatationExcProp V D.functor)) := rfl

instance instSubsingletonCodilatationReprFunctorObj (V : Cocenter.{w, v, u} C)
    (D : CatOverReg.{max u v, u, v, u} C V.denoms) :
    Subsingleton ((codilatationReprFunctor V).obj D) := by
  rw [codilatationReprFunctor_obj]; infer_instance

/-- `codilatationReprFunctor V` is corepresented by `codilatationCatOverReg V`. -/
noncomputable def codilatationReprFunctor_corepresentableBy (V : Cocenter.{w, v, u} C) :
    (codilatationReprFunctor V).CorepresentableBy (codilatationCatOverReg V) where
  homEquiv {D} :=
    { toFun := fun φ ↦ ⟨⟨codilatationExcProp_of_hom V φ⟩⟩
      invFun := fun x ↦ (codilatation_uni_hom_existsUnique V D x.down.down).choose
      left_inv := fun φ ↦
        ((codilatation_uni_hom_existsUnique V D (codilatationExcProp_of_hom V φ)).unique trivial
          (codilatation_uni_hom_existsUnique V D
            (codilatationExcProp_of_hom V φ)).choose_spec.1).symm
      right_inv := fun x ↦ Subsingleton.elim _ x }
  homEquiv_comp _ _ := Subsingleton.elim _ _

/-- Natural isomorphism
`coyoneda.obj (Opposite.op (codilatationCatOverReg V)) ≅ codilatationReprFunctor V`. -/
noncomputable def codilatationReprFunctor_coyonedaIso (V : Cocenter.{w, v, u} C) :
    coyoneda.obj (Opposite.op (codilatationCatOverReg V)) ≅ codilatationReprFunctor V :=
  (codilatationReprFunctor_corepresentableBy V).toIso

/-- The functor `codilatationReprFunctor V` is corepresentable. -/
theorem isCorepresentable_codilatationReprFunctor (V : Cocenter.{w, v, u} C) :
    (codilatationReprFunctor V).IsCorepresentable :=
  (codilatationReprFunctor_corepresentableBy V).isCorepresentable

end CodilatationProperties

end Papers.arxiv_2305_11303
