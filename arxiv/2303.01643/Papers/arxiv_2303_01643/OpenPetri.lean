module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Merlin Bumpus, Sophie Libkind,
   Jordy Lopez Garcia, Layla Sorkatti, Samuel Tenka, "Additive Invariants of Open Petri Nets",
   arXiv:2303.01643, https://arxiv.org/abs/2303.01643, DOI:
   https://doi.org/10.46298/compositionality-7-4. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.CategoryTheory.Monoidal.DecoratedCospan.SingleObj
public import PaperLib.CategoryTheory.Monoidal.CartesianLens.Lawful
public import Papers.arxiv_2303_01643.OpenPetriRep

/-!
# The Categories `OPetri` and `MOPetri`, and Transition Counters

This module builds the symmetric monoidal categories `OPetri` and `MOPetri` from isomorphism
classes of `OpenPetriRep`, introduces the delooping additive target `BN`
(`SingleObj (Multiplicative ℕ)`) and additive-invariant predicates, and defines the
isomorphism-invariant transition counters `countArcs` and `countBodyType`.

## Main declarations

* `Papers.arxiv_2303_01643.OPetri`, `OPetri.toCospan`, `OPetri.ofCospan`, `OPetri.isoOfEquiv`,
  `OPetri.isIso_mk_iff`: symmetric monoidal category of isomorphism classes of open Petri nets,
  cospan forgetful and transitionless embedding functors, and isomorphism characterization.
* `isMonicOpenPetri`, `MOPetri`, `MOPetri.inclusion`, `MOPetri.toCospan`, `MOPetri.ofMonicCospan`:
  wide symmetric monoidal subcategory of monically open Petri nets.
* `BN`, `IsAdditiveInvariant`, `mopeIsAdditiveInvariant`, `OPetri.countArcs`,
  `OPetri.countBodyType`, `MOPetri.countBodyType`: additive-invariant target category,
  strong-monoidal invariant predicate, arc-pair counters on `OPetri`, and body-type counters on
  `OPetri` and `MOPetri` (with composition additivity for monic composites).

## Source correspondence

* `arXiv:2303.01643` (`02-opetri.tex` §2.1 and
  `04-invariants.tex` Definition 4.1, version compiled February 9,
  2024):
  - `02-opetri.tex`: `OPetri`, `MOPetri`, `OPetri.ofCospan`.
  - `04-invariants.tex`: `BN`, `IsAdditiveInvariant`,
    `mopeIsAdditiveInvariant`, `OPetri.countArcs`, `OPetri.countBodyType`,
    `MOPetri.countBodyType`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01643

open CategoryTheory Category Limits MonoidalCategory FintypeCat PaperLib PaperLib.FintypeCat
  PaperLib.CategoryTheory
open scoped PaperLib.CategoryTheory.SingleObjMonoidal

attribute [local simp, local grind =] OpenPetriIso.src_comm OpenPetriIso.tgt_comm
attribute [local simp, local grind =]
  PetriNet.FixedSpeciesIso.src_comm PetriNet.FixedSpeciesIso.tgt_comm
attribute [local simp, local grind =] PetriNet.Iso.src_comm PetriNet.Iso.tgt_comm
private lemma mapDomain_comp_comm {α β γ δ : Type*} (v : α →₀ ℕ) (f₁ : α → β) (g₁ : β → δ)
    (f₂ : α → γ) (g₂ : γ → δ) (heq : ∀ x, g₁ (f₁ x) = g₂ (f₂ x)) :
    (v.mapDomain f₁).mapDomain g₁ = (v.mapDomain f₂).mapDomain g₂ := by
  rw [← Finsupp.mapDomain_fun_comp, ← Finsupp.mapDomain_fun_comp]
  exact congrArg v.mapDomain (funext heq)

private lemma mapDomain_two_eq_three {α β₁ β₂ γ δ : Type*} (v : α →₀ ℕ) (f₁ : α → β₁)
    (f₂ : β₁ → δ) (g₁ : α → β₂) (g₂ : β₂ → γ) (g₃ : γ → δ)
    (heq : ∀ x, g₃ (g₂ (g₁ x)) = f₂ (f₁ x)) :
    (v.mapDomain f₁).mapDomain f₂ = ((v.mapDomain g₁).mapDomain g₂).mapDomain g₃ := by
  rw [← Finsupp.mapDomain_fun_comp, ← Finsupp.mapDomain_fun_comp, ← Finsupp.mapDomain_fun_comp]
  exact congrArg v.mapDomain (funext fun x ↦ (heq x).symm)

private lemma mapDomain_comp_two {α β γ δ : Type*} (v : α →₀ ℕ) (f₁ : α → β) (f₂ : β → γ)
    (f₃ : γ → δ) {g : α → δ} (heq : ∀ x, f₃ (f₂ (f₁ x)) = g x) :
    ((v.mapDomain f₁).mapDomain f₂).mapDomain f₃ = v.mapDomain g := by
  rw [← Finsupp.mapDomain_fun_comp, ← Finsupp.mapDomain_fun_comp]
  exact congrArg v.mapDomain (funext heq)

private lemma mapDomain_comp_id {α β : Type*} (v : α →₀ ℕ) (f : α → β) (g : β → α)
    (heq : ∀ x, g (f x) = x) : (v.mapDomain f).mapDomain g = v := by
  rw [← Finsupp.mapDomain_fun_comp]
  exact (congrArg v.mapDomain (funext heq)).trans Finsupp.mapDomain_id

private def emptyOpenPetriIso {X Y : FintypeCat.{0}} {P Q : OpenPetriRep X Y}
    (hc : CospanIso P.cospan Q.cospan)
    (hP : IsEmpty P.net.transitions) (hQ : IsEmpty Q.net.transitions) :
    OpenPetriIso P Q where
  cospanIso := hc
  transEquiv := @Equiv.equivOfIsEmpty P.net.transitions Q.net.transitions hP hQ
  src_comm τ := hP.elim τ
  tgt_comm τ := hP.elim τ

private lemma isEmpty_ofCospan_sum {X₁ Y₁ X₂ Y₂ : FintypeCat.{0}} (c : CospanRep X₁ Y₁)
    (d : CospanRep X₂ Y₂) :
    IsEmpty ((OpenPetriRep.ofCospan c).sum (OpenPetriRep.ofCospan d)).net.transitions := by
  rw [OpenPetriRep.sum_net, PetriNet.sum_transitions, OpenPetriRep.ofCospan_net,
    OpenPetriRep.ofCospan_net, PetriNet.empty_transitions]
  exact instIsEmptySum

private lemma isEmpty_comp_ofCospan {X Y Z : FintypeCat.{0}} (c₁ : CospanRep X Y)
    (c₂ : CospanRep Y Z) :
    IsEmpty ((OpenPetriRep.ofCospan c₁).comp (OpenPetriRep.ofCospan c₂)).net.transitions := by
  rw [OpenPetriRep.comp_net_transitions, OpenPetriRep.ofCospan_net, OpenPetriRep.ofCospan_net,
    PetriNet.empty_transitions]
  exact instIsEmptySum


section CategoryOPetri

/-! ### Part 2: The Symmetric Monoidal Category `OPetri` -/

/-- The category of finite sets and isomorphism classes of open Petri nets. -/
@[expose] def OPetri : Type 1 := FintypeCat.{0}
/-- View an object of `FintypeCat.{0}` as an object of `OPetri`. -/
abbrev OPetri.of (X : FintypeCat.{0}) : OPetri := X
/-- Underlying `FintypeCat.{0}` object of `X : OPetri`. -/
abbrev OPetri.asFintype (X : OPetri) : FintypeCat.{0} := X
/-- Coercion of an object of `OPetri` to its underlying finite type. -/
instance OPetri.instCoeSort : CoeSort OPetri Type := ⟨fun X ↦ X.asFintype.obj⟩
/-- Finiteness of the underlying carrier type of `X : OPetri`. -/
instance OPetri.instFinite (X : OPetri) : Finite X := X.asFintype.property

/-- Category structure on `OPetri` with isomorphism classes of open Petri nets as morphisms. -/
@[instance_reducible]
noncomputable instance instCategoryOPetri : Category.{1} OPetri where
  Hom X Y := _root_.Quotient (OpenPetriRep.setoid X.asFintype Y.asFintype)
  id X :=
    _root_.Quotient.mk (OpenPetriRep.setoid X.asFintype X.asFintype) (OpenPetriRep.id X.asFintype)
  comp {X Y Z} f g :=
    _root_.Quotient.lift₂ (s₁ := OpenPetriRep.setoid X.asFintype Y.asFintype)
      (s₂ := OpenPetriRep.setoid Y.asFintype Z.asFintype)
      (fun P Q ↦ _root_.Quotient.mk (OpenPetriRep.setoid X.asFintype Z.asFintype) (P.comp Q))
      (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ _root_.Quotient.sound ⟨OpenPetriIso.comp e₁ e₂⟩) f g
  id_comp {X Y} := _root_.Quotient.ind (s := OpenPetriRep.setoid X.asFintype Y.asFintype)
    fun P ↦ _root_.Quotient.sound ⟨OpenPetriIso.idComp P⟩
  comp_id {X Y} := _root_.Quotient.ind (s := OpenPetriRep.setoid X.asFintype Y.asFintype)
    fun P ↦ _root_.Quotient.sound ⟨OpenPetriIso.compId P⟩
  assoc {W X Y Z} f g h :=
    _root_.Quotient.inductionOn₃ (s₁ := OpenPetriRep.setoid W.asFintype X.asFintype)
      (s₂ := OpenPetriRep.setoid X.asFintype Y.asFintype)
      (s₃ := OpenPetriRep.setoid Y.asFintype Z.asFintype) f g h fun P Q R ↦
      _root_.Quotient.sound ⟨OpenPetriIso.assoc P Q R⟩

namespace OPetri

/-- Quotient constructor sending an open Petri net representative `P` to a morphism in `OPetri`.
-/
@[expose] def mk {X Y : OPetri} (P : OpenPetriRep X.asFintype Y.asFintype) : X ⟶ Y :=
  _root_.Quotient.mk (OpenPetriRep.setoid X.asFintype Y.asFintype) P

/-- Every morphism in `OPetri` is represented by some `P : OpenPetriRep X.asFintype Y.asFintype`.
-/
theorem exists_mk {X Y : OPetri} (f : X ⟶ Y) :
    ∃ P : OpenPetriRep X.asFintype Y.asFintype, f = mk P :=
  _root_.Quotient.inductionOn (s := OpenPetriRep.setoid X.asFintype Y.asFintype) f
    fun P ↦ ⟨P, rfl⟩

/-- Lift an isomorphism-invariant function on `OpenPetriRep` to morphisms in `OPetri`. -/
@[expose] def lift {X Y : OPetri} {α : Sort*} (F : OpenPetriRep X.asFintype Y.asFintype → α)
    (hF : ∀ P Q, Nonempty (OpenPetriIso P Q) → F P = F Q) (f : X ⟶ Y) : α :=
  _root_.Quotient.lift (s := OpenPetriRep.setoid X.asFintype Y.asFintype) F hF f

@[simp, grind =] theorem lift_mk {X Y : OPetri} {α : Sort*}
    (F : OpenPetriRep X.asFintype Y.asFintype → α)
    (hF : ∀ P Q, Nonempty (OpenPetriIso P Q) → F P = F Q)
    (P : OpenPetriRep X.asFintype Y.asFintype) : lift F hF (mk P) = F P := rfl

theorem id_eq_mk (X : OPetri) : (𝟙 X : X ⟶ X) = mk (OpenPetriRep.id X.asFintype) := (rfl)

@[simp, grind =] theorem mk_comp_mk {X Y Z : OPetri}
    (P : OpenPetriRep X.asFintype Y.asFintype) (Q : OpenPetriRep Y.asFintype Z.asFintype) :
    mk P ≫ mk Q = mk (P.comp Q) := (rfl)

theorem mk_eq_mk_iff {X Y : OPetri} (P Q : OpenPetriRep X.asFintype Y.asFintype) :
    mk P = mk Q ↔ Nonempty (OpenPetriIso P Q) :=
  _root_.Quotient.eq (r := OpenPetriRep.setoid X.asFintype Y.asFintype)

private theorem mk_eq_mk_of_empty {X Y : OPetri} {P Q : OpenPetriRep X.asFintype Y.asFintype}
    (hc : CospanIso P.cospan Q.cospan)
    (hP : IsEmpty P.net.transitions) (hQ : IsEmpty Q.net.transitions) : mk P = mk Q :=
  (mk_eq_mk_iff P Q).mpr ⟨emptyOpenPetriIso hc hP hQ⟩

/-- Forgetful functor `OPetri ⥤ Cospan.{0}` discarding the decorating Petri net. -/
@[expose] noncomputable def toCospan : OPetri ⥤ Cospan.{0} where
  obj X := Cospan.of X.asFintype
  map {X Y} f := lift (fun P ↦ Cospan.mk (X := Cospan.of X.asFintype)
      (Y := Cospan.of Y.asFintype) P.cospan)
    (fun _ _ ⟨e⟩ ↦ (Cospan.mk_eq_mk_iff _ _).mpr ⟨e.cospanIso⟩) f
  map_id _ := rfl
  map_comp f g := by obtain ⟨P, rfl⟩ := exists_mk f; obtain ⟨Q, rfl⟩ := exists_mk g; rfl

@[simp, grind =] theorem toCospan_obj (X : OPetri) :
    toCospan.obj X = Cospan.of X.asFintype := rfl
@[simp, grind =] theorem toCospan_mk {X Y : OPetri} (P : OpenPetriRep X.asFintype Y.asFintype) :
    toCospan.map (mk P) =
      Cospan.mk (X := Cospan.of X.asFintype) (Y := Cospan.of Y.asFintype) P.cospan := rfl

/-- Transitionless embedding functor `Cospan.{0} ⥤ OPetri` decorating each cospan with the
empty Petri net. -/
@[expose] noncomputable def ofCospan : Cospan.{0} ⥤ OPetri where
  obj X := OPetri.of X.asFintype
  map {X Y} c := Cospan.lift (fun r ↦ mk (X := OPetri.of X.asFintype)
      (Y := OPetri.of Y.asFintype) (OpenPetriRep.ofCospan r))
    (fun _ _ ⟨e⟩ ↦ (mk_eq_mk_iff _ _).mpr ⟨OpenPetriIso.ofCospanIso e⟩) c
  map_id _ := rfl
  map_comp f g := by
    obtain ⟨c₁, rfl⟩ := Cospan.exists_mk f; obtain ⟨c₂, rfl⟩ := Cospan.exists_mk g
    exact mk_eq_mk_of_empty (CospanIso.refl _) instIsEmptyFinObjZero (isEmpty_comp_ofCospan c₁ c₂)

@[simp, grind =] theorem ofCospan_obj (X : Cospan.{0}) :
    ofCospan.obj X = OPetri.of X.asFintype := rfl
@[simp, grind =] theorem ofCospan_mk {X Y : Cospan.{0}}
    (c : CospanRep X.asFintype Y.asFintype) :
    ofCospan.map (Cospan.mk c) =
      mk (X := OPetri.of X.asFintype) (Y := OPetri.of Y.asFintype)
        (OpenPetriRep.ofCospan c) := rfl

@[simp] theorem ofCospan_comp_toCospan : ofCospan ⋙ toCospan = 𝟭 Cospan.{0} :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
    obtain ⟨c, rfl⟩ := Cospan.exists_mk f
    change Cospan.mk c = eqToHom rfl ≫ Cospan.mk c ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- `OPetri.ofCospan` is faithful. -/
instance instFaithfulOfCospan : ofCospan.Faithful where
  map_injective {X Y a₁ a₂} h := by
    obtain ⟨c₁, rfl⟩ := Cospan.exists_mk a₁; obtain ⟨c₂, rfl⟩ := Cospan.exists_mk a₂
    simpa using congrArg toCospan.map h

private lemma leftId_pushout_inr {X Y : OPetri} (P : OpenPetriRep X.asFintype Y.asFintype)
    (σ : P.cospan.apex) :
    pushoutLeftIdEquiv P.cospan.inl (pushoutInr (𝟙 X.asFintype) P.cospan.inl σ) = σ := by
  rw [pushoutInr_apply]; exact pushoutLeftIdEquiv_mk_inr _ _

private lemma rightId_pushout_inl {X Y : OPetri} (P : OpenPetriRep X.asFintype Y.asFintype)
    (σ : P.cospan.apex) :
    pushoutRightIdEquiv P.cospan.inr (pushoutInl P.cospan.inr (𝟙 Y.asFintype) σ) = σ := by
  rw [pushoutInl_apply]; exact pushoutRightIdEquiv_mk_inl _ _

/-- Precomposing `mk P` with `mk (ofCospan ⟨X, f, 𝟙 X⟩)` precomposes the left leg with `f`. -/
theorem mk_inl_id_comp_mk {X' X Y : OPetri} (f : X'.asFintype ⟶ X.asFintype)
    (P : OpenPetriRep X.asFintype Y.asFintype) :
    mk (X := X') (Y := X) (OpenPetriRep.ofCospan ⟨X.asFintype, f, 𝟙 X.asFintype⟩) ≫ mk P =
      mk ⟨⟨P.cospan.apex, f ≫ P.cospan.inl, P.cospan.inr⟩, P.net⟩ := by
  rw [mk_comp_mk]
  refine (mk_eq_mk_iff _ _).mpr ⟨⟨⟨pushoutLeftIdEquiv P.cospan.inl, fun x ↦ ?_, fun y ↦ ?_⟩,
    Equiv.emptySum (finObj.{0} 0) P.net.transitions, fun τ ↦ ?_, fun τ ↦ ?_⟩⟩
  · change pushoutLeftIdEquiv P.cospan.inl (pushoutInl (𝟙 X.asFintype) P.cospan.inl (f x)) = _
    rw [pushoutInl_apply]; exact pushoutLeftIdEquiv_mk_inl P.cospan.inl (f x)
  · exact leftId_pushout_inr P (P.cospan.inr y)
  · rcases τ with τ₀ | τ
    exacts [Fin.elim0 τ₀.down, (mapDomain_comp_id _ _ _ (leftId_pushout_inr P)).symm]
  · rcases τ with τ₀ | τ
    exacts [Fin.elim0 τ₀.down, (mapDomain_comp_id _ _ _ (leftId_pushout_inr P)).symm]

/-- Postcomposing `mk P` with `mk (ofCospan ⟨Y, 𝟙 Y, g⟩)` precomposes the right leg with `g`. -/
theorem mk_comp_mk_id_inr {X Y Y' : OPetri} (P : OpenPetriRep X.asFintype Y.asFintype)
    (g : Y'.asFintype ⟶ Y.asFintype) :
    mk P ≫ mk (X := Y) (Y := Y') (OpenPetriRep.ofCospan ⟨Y.asFintype, 𝟙 Y.asFintype, g⟩) =
      mk ⟨⟨P.cospan.apex, P.cospan.inl, g ≫ P.cospan.inr⟩, P.net⟩ := by
  rw [mk_comp_mk]
  refine (mk_eq_mk_iff _ _).mpr ⟨⟨⟨pushoutRightIdEquiv P.cospan.inr, fun x ↦ ?_, fun y ↦ ?_⟩,
    Equiv.sumEmpty P.net.transitions (finObj.{0} 0), fun τ ↦ ?_, fun τ ↦ ?_⟩⟩
  · exact rightId_pushout_inl P (P.cospan.inl x)
  · change pushoutRightIdEquiv P.cospan.inr (pushoutInr P.cospan.inr (𝟙 Y.asFintype) (g y)) = _
    rw [pushoutInr_apply]; exact pushoutRightIdEquiv_mk_inr P.cospan.inr (g y)
  · rcases τ with τ | τ₀
    exacts [(mapDomain_comp_id _ _ _ (rightId_pushout_inl P)).symm, Fin.elim0 τ₀.down]
  · rcases τ with τ | τ₀
    exacts [(mapDomain_comp_id _ _ _ (rightId_pushout_inl P)).symm, Fin.elim0 τ₀.down]

/-- Lift a bijection `e : X ≃ Y` to a transitionless isomorphism `X ≅ Y` in `OPetri`. -/
noncomputable def isoOfEquiv {X Y : OPetri} (e : X ≃ Y) : X ≅ Y :=
  ofCospan.mapIso (Cospan.isoOfEquiv (X := Cospan.of X.asFintype) (Y := Cospan.of Y.asFintype) e)

theorem isoOfEquiv_def {X Y : OPetri} (e : X ≃ Y) :
    isoOfEquiv e = ofCospan.mapIso
      (Cospan.isoOfEquiv (X := Cospan.of X.asFintype) (Y := Cospan.of Y.asFintype) e) := (rfl)

@[simp, grind =] theorem isoOfEquiv_hom {X Y : OPetri} (e : X ≃ Y) :
    (isoOfEquiv e).hom =
      mk (OpenPetriRep.ofCospan ⟨Y.asFintype, homMk e, 𝟙 Y.asFintype⟩) := by
  rw [isoOfEquiv_def, Functor.mapIso_hom, Cospan.isoOfEquiv_hom, ofCospan_mk]

@[simp, grind =] theorem isoOfEquiv_inv {X Y : OPetri} (e : X ≃ Y) :
    (isoOfEquiv e).inv =
      mk (OpenPetriRep.ofCospan ⟨X.asFintype, homMk e.symm, 𝟙 X.asFintype⟩) := by
  rw [isoOfEquiv_def, Functor.mapIso_inv, Cospan.isoOfEquiv_inv, ofCospan_mk]

theorem toCospan_map_isoOfEquiv_hom {X Y : OPetri} (e : X ≃ Y) :
    toCospan.map (isoOfEquiv e).hom =
      Cospan.mk (X := Cospan.of X.asFintype) (Y := Cospan.of Y.asFintype)
        ⟨Y.asFintype, homMk e, 𝟙 Y.asFintype⟩ := by
  rw [isoOfEquiv_hom, toCospan_mk, OpenPetriRep.ofCospan_cospan]

theorem mk_comp_isoOfEquiv_hom {X Y Y' : OPetri}
    (P : OpenPetriRep X.asFintype Y.asFintype) (e : Y ≃ Y') :
    mk P ≫ (isoOfEquiv e).hom =
      mk ⟨⟨P.cospan.apex, P.cospan.inl, homMk e.symm ≫ P.cospan.inr⟩, P.net⟩ := by
  have hEq : (isoOfEquiv e).hom = mk (X := Y) (Y := Y')
      (OpenPetriRep.ofCospan ⟨Y.asFintype, 𝟙 Y.asFintype, homMk e.symm⟩) := by
    rw [isoOfEquiv_hom]
    exact mk_eq_mk_of_empty ⟨e.symm, fun y ↦ e.symm_apply_apply y, fun _ ↦ rfl⟩
      instIsEmptyFinObjZero instIsEmptyFinObjZero
  rw [hEq, mk_comp_mk_id_inr]

theorem isoOfEquiv_hom_comp_mk {X' X Y : OPetri} (e : X' ≃ X)
    (P : OpenPetriRep X.asFintype Y.asFintype) :
    (isoOfEquiv e).hom ≫ mk P =
      mk ⟨⟨P.cospan.apex, homMk e ≫ P.cospan.inl, P.cospan.inr⟩, P.net⟩ := by
  rw [isoOfEquiv_hom]; exact mk_inl_id_comp_mk (homMk e) P

theorem isoOfEquiv_hom_comp {X Y Z : OPetri} (e₁ : X ≃ Y) (e₂ : Y ≃ Z) :
    (isoOfEquiv e₁).hom ≫ (isoOfEquiv e₂).hom = (isoOfEquiv (e₁.trans e₂)).hom := by
  rw [isoOfEquiv_hom, isoOfEquiv_hom, isoOfEquiv_hom, mk_inl_id_comp_mk]; rfl

/-- Characterization of isomorphisms in `OPetri`: `OPetri.mk P` is an isomorphism if and only
if both cospan legs are bijective and `P.net` has no transitions. -/
theorem isIso_mk_iff {X Y : OPetri} (P : OpenPetriRep X.asFintype Y.asFintype) :
    IsIso (mk P) ↔
      Function.Bijective P.cospan.inl ∧ Function.Bijective P.cospan.inr ∧
        IsEmpty P.net.transitions := by
  constructor
  · intro _
    have hCospan : IsIso (Cospan.mk (X := toCospan.obj X) (Y := toCospan.obj Y) P.cospan) :=
      toCospan.map_isIso (mk P)
    obtain ⟨hl, hr⟩ := (isIso_cospan_mk_iff P.cospan).mp hCospan
    have hComp : mk P ≫ inv (mk P) = 𝟙 X := IsIso.hom_inv_id (mk P)
    obtain ⟨Q, hQ⟩ := exists_mk (inv (mk P))
    rw [hQ, mk_comp_mk, id_eq_mk] at hComp
    obtain ⟨e⟩ := (mk_eq_mk_iff _ _).mp hComp
    have hEmpty : IsEmpty (P.net.transitions ⊕ Q.net.transitions) :=
      @Equiv.isEmpty _ _ e.transEquiv instIsEmptyFinObjZero
    exact ⟨hl, hr, ⟨fun τ ↦ hEmpty.false (Sum.inl τ)⟩⟩
  · rintro ⟨hl, hr, hEmpty⟩
    let el : X ≃ P.cospan.apex := Equiv.ofBijective P.cospan.inl hl
    let er : Y ≃ P.cospan.apex := Equiv.ofBijective P.cospan.inr hr
    have hEq : mk P = (isoOfEquiv (el.trans er.symm)).hom := by
      rw [isoOfEquiv_hom]
      exact mk_eq_mk_of_empty ⟨er.symm, fun _ ↦ rfl, fun y ↦ er.symm_apply_apply y⟩
        hEmpty instIsEmptyFinObjZero
    rw [hEq]; infer_instance

/-- Predicate on morphisms `f` in `OPetri` asserting that any representative has no transitions.
-/
def isTransitionless {X Y : OPetri} (f : X ⟶ Y) : Prop :=
  lift OpenPetriRep.IsTransitionless (fun _ _ ⟨e⟩ ↦ propext e.isTransitionless_iff) f

@[simp, grind =] theorem isTransitionless_mk {X Y : OPetri}
    (P : OpenPetriRep X.asFintype Y.asFintype) :
    isTransitionless (mk P) ↔ IsEmpty P.net.transitions := OpenPetriRep.isTransitionless_iff P

/-- A morphism in `OPetri` is transitionless iff it lies in the image of `OPetri.ofCospan`. -/
theorem isTransitionless_iff_exists_ofCospan {X Y : OPetri} (f : X ⟶ Y) :
    isTransitionless f ↔ ∃ c : toCospan.obj X ⟶ toCospan.obj Y, f = ofCospan.map c := by
  obtain ⟨P, rfl⟩ := exists_mk f
  constructor
  · intro hEmpty
    exact ⟨Cospan.mk (X := Cospan.of X.asFintype) (Y := Cospan.of Y.asFintype) P.cospan,
      mk_eq_mk_of_empty (CospanIso.refl _)
        ((isTransitionless_mk P).mp hEmpty) instIsEmptyFinObjZero⟩
  · rintro ⟨c, hc⟩
    obtain ⟨r, rfl⟩ := Cospan.exists_mk c
    change mk P = mk (OpenPetriRep.ofCospan r) at hc
    rw [hc]; exact (isTransitionless_mk _).mpr instIsEmptyFinObjZero

/-- Every isomorphism in `OPetri` is transitionless. -/
theorem isTransitionless_of_isIso {X Y : OPetri} (f : X ⟶ Y) [IsIso f] : isTransitionless f := by
  obtain ⟨P, rfl⟩ := exists_mk f
  exact (isTransitionless_mk P).mpr ((isIso_mk_iff P).mp inferInstance).2.2

/-- Disjoint union tensor product on morphisms in `OPetri`. -/
noncomputable def tensorHom {X₁ Y₁ X₂ Y₂ : OPetri} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    OPetri.of (FintypeCat.of (X₁ ⊕ X₂)) ⟶ OPetri.of (FintypeCat.of (Y₁ ⊕ Y₂)) :=
  _root_.Quotient.lift₂ (s₁ := OpenPetriRep.setoid X₁.asFintype Y₁.asFintype)
    (s₂ := OpenPetriRep.setoid X₂.asFintype Y₂.asFintype) (fun P Q ↦ mk (P.sum Q))
    (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ (mk_eq_mk_iff _ _).mpr ⟨OpenPetriIso.sum e₁ e₂⟩) f g

/-- `OPetri.of (finObj.{0} 0)` (the monoidal unit of `OPetri`) is empty. -/
instance instIsEmptyOfFinObjZero : IsEmpty (OPetri.of (finObj.{0} 0)) := instIsEmptyFinObjZero

end OPetri

/-- Monoidal structure data on `OPetri` with unit `finObj.{0} 0` and disjoint-union tensor. -/
@[instance_reducible]
noncomputable instance instMonoidalCategoryStructOPetri : MonoidalCategoryStruct OPetri where
  tensorObj X Y := OPetri.of (FintypeCat.of (X ⊕ Y))
  whiskerLeft X {_ _} f := OPetri.tensorHom (𝟙 X) f
  whiskerRight f Y := OPetri.tensorHom f (𝟙 Y)
  tensorHom f g := OPetri.tensorHom f g
  tensorUnit := OPetri.of (finObj.{0} 0)
  associator X Y Z := OPetri.isoOfEquiv (Equiv.sumAssoc X Y Z)
  leftUnitor X := OPetri.isoOfEquiv (Equiv.emptySum (OPetri.of (finObj.{0} 0)) X)
  rightUnitor X := OPetri.isoOfEquiv (Equiv.sumEmpty X (OPetri.of (finObj.{0} 0)))

namespace OPetri

@[simp, grind =] theorem tensorObj_def (X Y : OPetri) :
    X ⊗ Y = OPetri.of (FintypeCat.of (X ⊕ Y)) := rfl
@[simp, grind =] theorem tensorUnit_def : (𝟙_ OPetri) = OPetri.of (finObj.{0} 0) := rfl
@[grind =] theorem tensorHom_eq {X₁ Y₁ X₂ Y₂ : OPetri} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = tensorHom f g := rfl
@[simp, grind =] theorem whiskerLeft_eq (X : OPetri) {Y₁ Y₂ : OPetri} (f : Y₁ ⟶ Y₂) :
    X ◁ f = 𝟙 X ⊗ₘ f := rfl
@[simp, grind =] theorem whiskerRight_eq {X₁ X₂ : OPetri} (f : X₁ ⟶ X₂) (Y : OPetri) :
    f ▷ Y = f ⊗ₘ 𝟙 Y := rfl
theorem associator_hom_eq (X Y Z : OPetri) : (α_ X Y Z).hom =
    (isoOfEquiv (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ (Y ⊗ Z)) (Equiv.sumAssoc X Y Z)).hom := (rfl)
theorem associator_inv_eq (X Y Z : OPetri) : (α_ X Y Z).inv =
    (isoOfEquiv (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ (Y ⊗ Z)) (Equiv.sumAssoc X Y Z)).inv := (rfl)
theorem leftUnitor_hom_eq (X : OPetri) : (λ_ X).hom =
    (isoOfEquiv (X := 𝟙_ OPetri ⊗ X) (Y := X)
      (Equiv.emptySum (OPetri.of (finObj.{0} 0)) X)).hom := (rfl)
theorem rightUnitor_hom_eq (X : OPetri) : (ρ_ X).hom =
    (isoOfEquiv (X := X ⊗ 𝟙_ OPetri) (Y := X)
      (Equiv.sumEmpty X (OPetri.of (finObj.{0} 0)))).hom := (rfl)

@[simp, grind =] theorem mk_tensorHom_mk {X₁ Y₁ X₂ Y₂ : OPetri}
    (P : OpenPetriRep X₁.asFintype Y₁.asFintype) (Q : OpenPetriRep X₂.asFintype Y₂.asFintype) :
    mk P ⊗ₘ mk Q = mk (X := X₁ ⊗ X₂) (Y := Y₁ ⊗ Y₂) (P.sum Q) := (rfl)

private def sumCongrTensorEquiv {X₁ Y₁ X₂ Y₂ : OPetri} (e₁ : X₁ ≃ Y₁) (e₂ : X₂ ≃ Y₂) :
    (X₁ ⊗ X₂ : OPetri) ≃ (Y₁ ⊗ Y₂ : OPetri) := Equiv.sumCongr e₁ e₂

private theorem isoOfEquiv_hom_tensor {X₁ Y₁ X₂ Y₂ : OPetri} (e₁ : X₁ ≃ Y₁) (e₂ : X₂ ≃ Y₂) :
    (isoOfEquiv e₁).hom ⊗ₘ (isoOfEquiv e₂).hom =
      (isoOfEquiv (sumCongrTensorEquiv e₁ e₂)).hom := by
  rw [isoOfEquiv_hom, isoOfEquiv_hom, isoOfEquiv_hom, mk_tensorHom_mk]
  exact mk_eq_mk_of_empty ⟨Equiv.refl _, fun _ ↦ rfl, fun y ↦ by rcases y with _ | _ <;> rfl⟩
    (isEmpty_ofCospan_sum _ _) instIsEmptyFinObjZero

private theorem id_eq_isoOfEquiv_refl (X : OPetri) :
    (𝟙 X : X ⟶ X) = (isoOfEquiv (Equiv.refl X)).hom := by
  rw [id_eq_mk, isoOfEquiv_hom]
  exact mk_eq_mk_of_empty ⟨Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩
    instIsEmptyFinObjZero instIsEmptyFinObjZero

private theorem associator_inv_eq_symm (X Y Z : OPetri) : (α_ X Y Z).inv =
    (isoOfEquiv (X := X ⊗ (Y ⊗ Z)) (Y := (X ⊗ Y) ⊗ Z) (Equiv.sumAssoc X Y Z).symm).hom := by
  rw [associator_inv_eq, isoOfEquiv_inv, isoOfEquiv_hom]

private theorem mk_isoOfEquiv_comm {X₁ Y₁ X₂ Y₂ : OPetri}
    (P : OpenPetriRep X₁.asFintype Y₁.asFintype) (Q : OpenPetriRep X₂.asFintype Y₂.asFintype)
    (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂) (eA : P.cospan.apex ≃ Q.cospan.apex)
    (hl : ∀ x, eA (P.cospan.inl x) = Q.cospan.inl (eX x))
    (hr : ∀ y, eA (P.cospan.inr y) = Q.cospan.inr (eY y))
    (eT : P.net.transitions ≃ Q.net.transitions)
    (hs : ∀ τ, Q.net.src (eT τ) = (P.net.src τ).mapDomain eA)
    (ht : ∀ τ, Q.net.tgt (eT τ) = (P.net.tgt τ).mapDomain eA) :
    mk P ≫ (isoOfEquiv eY).hom = (isoOfEquiv eX).hom ≫ mk Q := by
  rw [mk_comp_isoOfEquiv_hom, isoOfEquiv_hom_comp_mk]
  exact (mk_eq_mk_iff _ _).mpr ⟨⟨⟨eA, hl, fun y ↦ by simpa using hr (eY.symm y)⟩, eT, hs, ht⟩⟩

end OPetri

private lemma assoc_tensor_src {X₁ Y₁ X₂ Y₂ X₃ Y₃ : FintypeCat.{0}}
    (P₁ : OpenPetriRep X₁ Y₁) (P₂ : OpenPetriRep X₂ Y₂) (P₃ : OpenPetriRep X₃ Y₃)
    (τ : ((P₁.sum P₂).sum P₃).net.transitions) :
    (P₁.sum (P₂.sum P₃)).net.src
        (Equiv.sumAssoc P₁.net.transitions P₂.net.transitions P₃.net.transitions τ) =
      (((P₁.sum P₂).sum P₃).net.src τ).mapDomain
        (Equiv.sumAssoc P₁.cospan.apex P₂.cospan.apex P₃.cospan.apex) := by
  rcases τ with (τ₁ | τ₂) | τ₃
  · change (P₁.net.src τ₁).mapDomain Sum.inl =
      (((P₁.net.src τ₁).mapDomain Sum.inl).mapDomain Sum.inl).mapDomain
        (Equiv.sumAssoc P₁.cospan.apex P₂.cospan.apex P₃.cospan.apex)
    exact (mapDomain_comp_two _ _ _ _ (g := Sum.inl) fun _ ↦ rfl).symm
  · change ((P₂.net.src τ₂).mapDomain Sum.inl).mapDomain Sum.inr =
      (((P₂.net.src τ₂).mapDomain Sum.inr).mapDomain Sum.inl).mapDomain
        (Equiv.sumAssoc P₁.cospan.apex P₂.cospan.apex P₃.cospan.apex)
    exact mapDomain_two_eq_three _ _ _ _ _ _ fun _ ↦ rfl
  · change ((P₃.net.src τ₃).mapDomain Sum.inr).mapDomain Sum.inr =
      ((P₃.net.src τ₃).mapDomain Sum.inr).mapDomain
        (Equiv.sumAssoc P₁.cospan.apex P₂.cospan.apex P₃.cospan.apex)
    exact mapDomain_comp_comm _ _ _ _ _ fun _ ↦ rfl

private lemma assoc_tensor_tgt {X₁ Y₁ X₂ Y₂ X₃ Y₃ : FintypeCat.{0}}
    (P₁ : OpenPetriRep X₁ Y₁) (P₂ : OpenPetriRep X₂ Y₂) (P₃ : OpenPetriRep X₃ Y₃)
    (τ : ((P₁.sum P₂).sum P₃).net.transitions) :
    (P₁.sum (P₂.sum P₃)).net.tgt
        (Equiv.sumAssoc P₁.net.transitions P₂.net.transitions P₃.net.transitions τ) =
      (((P₁.sum P₂).sum P₃).net.tgt τ).mapDomain
        (Equiv.sumAssoc P₁.cospan.apex P₂.cospan.apex P₃.cospan.apex) := by
  rcases τ with (τ₁ | τ₂) | τ₃
  · change (P₁.net.tgt τ₁).mapDomain Sum.inl =
      (((P₁.net.tgt τ₁).mapDomain Sum.inl).mapDomain Sum.inl).mapDomain
        (Equiv.sumAssoc P₁.cospan.apex P₂.cospan.apex P₃.cospan.apex)
    exact (mapDomain_comp_two _ _ _ _ (g := Sum.inl) fun _ ↦ rfl).symm
  · change ((P₂.net.tgt τ₂).mapDomain Sum.inl).mapDomain Sum.inr =
      (((P₂.net.tgt τ₂).mapDomain Sum.inr).mapDomain Sum.inl).mapDomain
        (Equiv.sumAssoc P₁.cospan.apex P₂.cospan.apex P₃.cospan.apex)
    exact mapDomain_two_eq_three _ _ _ _ _ _ fun _ ↦ rfl
  · change ((P₃.net.tgt τ₃).mapDomain Sum.inr).mapDomain Sum.inr =
      ((P₃.net.tgt τ₃).mapDomain Sum.inr).mapDomain
        (Equiv.sumAssoc P₁.cospan.apex P₂.cospan.apex P₃.cospan.apex)
    exact mapDomain_comp_comm _ _ _ _ _ fun _ ↦ rfl

/-- Monoidal category structure on `OPetri` under disjoint union. -/
noncomputable instance instMonoidalCategoryOPetri : MonoidalCategory OPetri :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X₁ X₂ ↦ by
      rw [OPetri.id_eq_mk, OPetri.id_eq_mk, OPetri.id_eq_mk, OPetri.mk_tensorHom_mk]
      exact OPetri.mk_eq_mk_of_empty ⟨Equiv.refl _, fun x ↦ by rcases x with _ | _ <;> rfl,
        fun y ↦ by rcases y with _ | _ <;> rfl⟩
        (isEmpty_ofCospan_sum _ _) instIsEmptyFinObjZero)
    (id_tensorHom := fun _ {_ _} _ ↦ rfl)
    (tensorHom_id := fun {_ _} _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ by
      obtain ⟨P₁, rfl⟩ := OPetri.exists_mk f₁; obtain ⟨P₂, rfl⟩ := OPetri.exists_mk f₂
      obtain ⟨Q₁, rfl⟩ := OPetri.exists_mk g₁; obtain ⟨Q₂, rfl⟩ := OPetri.exists_mk g₂
      exact (OPetri.mk_eq_mk_iff _ _).mpr ⟨OpenPetriIso.sumComp P₁ P₂ Q₁ Q₂⟩)
    (associator_naturality := fun f₁ f₂ f₃ ↦ by
      obtain ⟨P₁, rfl⟩ := OPetri.exists_mk f₁; obtain ⟨P₂, rfl⟩ := OPetri.exists_mk f₂
      obtain ⟨P₃, rfl⟩ := OPetri.exists_mk f₃
      rw [OPetri.associator_hom_eq, OPetri.associator_hom_eq, OPetri.mk_tensorHom_mk,
        OPetri.mk_tensorHom_mk, OPetri.mk_tensorHom_mk, OPetri.mk_tensorHom_mk]
      exact OPetri.mk_isoOfEquiv_comm ((P₁.sum P₂).sum P₃) (P₁.sum (P₂.sum P₃)) _ _
        (Equiv.sumAssoc P₁.cospan.apex P₂.cospan.apex P₃.cospan.apex)
        (fun x ↦ by dsimp at x; rcases x with (_ | _) | _ <;> rfl)
        (fun y ↦ by dsimp at y; rcases y with (_ | _) | _ <;> rfl)
        (Equiv.sumAssoc P₁.net.transitions P₂.net.transitions P₃.net.transitions)
        (assoc_tensor_src P₁ P₂ P₃) (assoc_tensor_tgt P₁ P₂ P₃))
    (leftUnitor_naturality := fun {X Y} f ↦ by
      obtain ⟨P, rfl⟩ := OPetri.exists_mk f
      rw [OPetri.leftUnitor_hom_eq, OPetri.leftUnitor_hom_eq, OPetri.id_eq_mk,
        OPetri.mk_tensorHom_mk]
      refine OPetri.mk_isoOfEquiv_comm ((OpenPetriRep.id _).sum P) P _ _
        (Equiv.emptySum (finObj.{0} 0) P.cospan.apex)
        (fun x ↦ by dsimp at x; rcases x with i | _; exacts [Fin.elim0 i.down, rfl])
        (fun y ↦ by dsimp at y; rcases y with i | _; exacts [Fin.elim0 i.down, rfl])
        (Equiv.emptySum (finObj.{0} 0) P.net.transitions)
        (fun τ ↦ by
          dsimp at τ; rcases τ with i | _
          exacts [Fin.elim0 i.down, (mapDomain_comp_id _ _ _ fun _ ↦ rfl).symm])
        (fun τ ↦ by
          dsimp at τ; rcases τ with i | _
          exacts [Fin.elim0 i.down, (mapDomain_comp_id _ _ _ fun _ ↦ rfl).symm]))
    (rightUnitor_naturality := fun {X Y} f ↦ by
      obtain ⟨P, rfl⟩ := OPetri.exists_mk f
      rw [OPetri.rightUnitor_hom_eq, OPetri.rightUnitor_hom_eq, OPetri.id_eq_mk,
        OPetri.mk_tensorHom_mk]
      refine OPetri.mk_isoOfEquiv_comm (P.sum (OpenPetriRep.id _)) P _ _
        (Equiv.sumEmpty P.cospan.apex (finObj.{0} 0))
        (fun x ↦ by dsimp at x; rcases x with _ | i; exacts [rfl, Fin.elim0 i.down])
        (fun y ↦ by dsimp at y; rcases y with _ | i; exacts [rfl, Fin.elim0 i.down])
        (Equiv.sumEmpty P.net.transitions (finObj.{0} 0))
        (fun τ ↦ by
          dsimp at τ; rcases τ with _ | i
          exacts [(mapDomain_comp_id _ _ _ fun _ ↦ rfl).symm, Fin.elim0 i.down])
        (fun τ ↦ by
          dsimp at τ; rcases τ with _ | i
          exacts [(mapDomain_comp_id _ _ _ fun _ ↦ rfl).symm, Fin.elim0 i.down]))
    (pentagon := fun W X Y Z ↦ by
      rw [OPetri.associator_hom_eq, OPetri.associator_hom_eq, OPetri.associator_hom_eq,
        OPetri.associator_hom_eq, OPetri.associator_hom_eq, OPetri.id_eq_isoOfEquiv_refl Z,
        OPetri.id_eq_isoOfEquiv_refl W, OPetri.isoOfEquiv_hom_tensor,
        OPetri.isoOfEquiv_hom_tensor, OPetri.isoOfEquiv_hom_comp, OPetri.isoOfEquiv_hom_comp,
        OPetri.isoOfEquiv_hom_comp]
      exact congrArg (fun e ↦ (OPetri.isoOfEquiv e).hom)
        (Equiv.ext fun s ↦ by rcases s with ((_ | _) | _) | _ <;> rfl))
    (triangle := fun X Y ↦ by
      rw [OPetri.associator_hom_eq, OPetri.leftUnitor_hom_eq, OPetri.rightUnitor_hom_eq,
        OPetri.id_eq_isoOfEquiv_refl X, OPetri.id_eq_isoOfEquiv_refl Y,
        OPetri.isoOfEquiv_hom_tensor, OPetri.isoOfEquiv_hom_tensor, OPetri.isoOfEquiv_hom_comp]
      exact congrArg (fun e ↦ (OPetri.isoOfEquiv e).hom)
        (Equiv.ext fun s ↦ by rcases s with (_ | i) | _; exacts [rfl, Fin.elim0 i.down, rfl]))

/-- Braided monoidal structure on `OPetri` given by `Equiv.sumComm`. -/
@[instance_reducible]
noncomputable instance instBraidedCategoryOPetri : BraidedCategory OPetri where
  braiding X Y := OPetri.isoOfEquiv (X := X ⊗ Y) (Y := Y ⊗ X) (Equiv.sumComm X Y)
  braiding_naturality_right X {_ _} f := by
    obtain ⟨P, rfl⟩ := OPetri.exists_mk f
    rw [OPetri.whiskerLeft_eq, OPetri.whiskerRight_eq, OPetri.id_eq_mk, OPetri.mk_tensorHom_mk,
      OPetri.mk_tensorHom_mk]
    refine OPetri.mk_isoOfEquiv_comm ((OpenPetriRep.id X.asFintype).sum P)
      (P.sum (OpenPetriRep.id X.asFintype)) _ _ (Equiv.sumComm X P.cospan.apex)
      (fun s ↦ by dsimp at s; rcases s with _ | _ <;> rfl)
      (fun s ↦ by dsimp at s; rcases s with _ | _ <;> rfl)
      (Equiv.sumComm (finObj.{0} 0) P.net.transitions)
      (fun τ ↦ by
        rcases τ with i | τ; · exact Fin.elim0 i.down
        · change (P.net.src τ).mapDomain Sum.inl =
            ((P.net.src τ).mapDomain Sum.inr).mapDomain (Equiv.sumComm X.asFintype P.cospan.apex)
          rw [← Finsupp.mapDomain_fun_comp]; rfl)
      (fun τ ↦ by
        rcases τ with i | τ; · exact Fin.elim0 i.down
        · change (P.net.tgt τ).mapDomain Sum.inl =
            ((P.net.tgt τ).mapDomain Sum.inr).mapDomain (Equiv.sumComm X.asFintype P.cospan.apex)
          rw [← Finsupp.mapDomain_fun_comp]; rfl)
  braiding_naturality_left {_ _} f Z := by
    obtain ⟨P, rfl⟩ := OPetri.exists_mk f
    rw [OPetri.whiskerLeft_eq, OPetri.whiskerRight_eq, OPetri.id_eq_mk, OPetri.mk_tensorHom_mk,
      OPetri.mk_tensorHom_mk]
    refine OPetri.mk_isoOfEquiv_comm (P.sum (OpenPetriRep.id Z.asFintype))
      ((OpenPetriRep.id Z.asFintype).sum P) _ _ (Equiv.sumComm P.cospan.apex Z)
      (fun s ↦ by dsimp at s; rcases s with _ | _ <;> rfl)
      (fun s ↦ by dsimp at s; rcases s with _ | _ <;> rfl)
      (Equiv.sumComm P.net.transitions (finObj.{0} 0))
      (fun τ ↦ by
        rcases τ with τ | i
        · change (P.net.src τ).mapDomain Sum.inr =
            ((P.net.src τ).mapDomain Sum.inl).mapDomain (Equiv.sumComm P.cospan.apex Z.asFintype)
          rw [← Finsupp.mapDomain_fun_comp]; rfl
        · exact Fin.elim0 i.down)
      (fun τ ↦ by
        rcases τ with τ | i
        · change (P.net.tgt τ).mapDomain Sum.inr =
            ((P.net.tgt τ).mapDomain Sum.inl).mapDomain (Equiv.sumComm P.cospan.apex Z.asFintype)
          rw [← Finsupp.mapDomain_fun_comp]; rfl
        · exact Fin.elim0 i.down)
  hexagon_forward X Y Z := by
    rw [OPetri.whiskerRight_eq, OPetri.whiskerLeft_eq, OPetri.associator_hom_eq,
      OPetri.associator_hom_eq, OPetri.associator_hom_eq, OPetri.id_eq_isoOfEquiv_refl Z,
      OPetri.id_eq_isoOfEquiv_refl Y, OPetri.isoOfEquiv_hom_tensor, OPetri.isoOfEquiv_hom_tensor,
      OPetri.isoOfEquiv_hom_comp, OPetri.isoOfEquiv_hom_comp, OPetri.isoOfEquiv_hom_comp,
      OPetri.isoOfEquiv_hom_comp]
    exact congrArg (fun e ↦ (OPetri.isoOfEquiv e).hom)
      (Equiv.ext fun s ↦ by rcases s with (_ | _) | _ <;> rfl)
  hexagon_reverse X Y Z := by
    rw [OPetri.whiskerRight_eq, OPetri.whiskerLeft_eq, OPetri.associator_inv_eq_symm,
      OPetri.associator_inv_eq_symm, OPetri.associator_inv_eq_symm,
      OPetri.id_eq_isoOfEquiv_refl X, OPetri.id_eq_isoOfEquiv_refl Y,
      OPetri.isoOfEquiv_hom_tensor, OPetri.isoOfEquiv_hom_tensor, OPetri.isoOfEquiv_hom_comp,
      OPetri.isoOfEquiv_hom_comp, OPetri.isoOfEquiv_hom_comp, OPetri.isoOfEquiv_hom_comp]
    exact congrArg (fun e ↦ (OPetri.isoOfEquiv e).hom)
      (Equiv.ext fun s ↦ by rcases s with _ | (_ | _) <;> rfl)

namespace OPetri

theorem braiding_hom_eq (X Y : OPetri) :
    (β_ X Y).hom = (isoOfEquiv (X := X ⊗ Y) (Y := Y ⊗ X) (Equiv.sumComm X Y)).hom := (rfl)

theorem toCospan_map_tensor {X₁ Y₁ X₂ Y₂ : OPetri} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    toCospan.map (f ⊗ₘ g) = toCospan.map f ⊗ₘ toCospan.map g := by
  obtain ⟨P, rfl⟩ := exists_mk f; obtain ⟨Q, rfl⟩ := exists_mk g
  rw [mk_tensorHom_mk, toCospan_mk, toCospan_mk, toCospan_mk]
  exact (Cospan.mk_tensorHom_mk (X₁ := Cospan.of X₁.asFintype) (Y₁ := Cospan.of Y₁.asFintype)
    (X₂ := Cospan.of X₂.asFintype) (Y₂ := Cospan.of Y₂.asFintype) P.cospan Q.cospan).symm

theorem ofCospan_map_tensor {X₁ Y₁ X₂ Y₂ : Cospan.{0}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    ofCospan.map (f ⊗ₘ g) = ofCospan.map f ⊗ₘ ofCospan.map g := by
  obtain ⟨c, rfl⟩ := Cospan.exists_mk f; obtain ⟨d, rfl⟩ := Cospan.exists_mk g
  rw [Cospan.mk_tensorHom_mk, ofCospan_mk, ofCospan_mk, ofCospan_mk]
  dsimp only [ofCospan]
  rw [mk_tensorHom_mk]
  exact mk_eq_mk_of_empty (CospanIso.refl _) instIsEmptyFinObjZero (isEmpty_ofCospan_sum c d)

end OPetri

/-- Symmetric monoidal structure on `OPetri`. -/
noncomputable instance instSymmetricCategoryOPetri : SymmetricCategory OPetri where
  symmetry X Y := by
    rw [OPetri.braiding_hom_eq, OPetri.braiding_hom_eq, OPetri.isoOfEquiv_hom_comp,
      OPetri.id_eq_isoOfEquiv_refl]
    exact congrArg (fun e ↦ (OPetri.isoOfEquiv e).hom)
      (Equiv.ext fun s ↦ by rcases s with _ | _ <;> rfl)

/-- `OPetri.toCospan` is strict monoidal. -/
noncomputable instance instMonoidalOPetriToCospan : OPetri.toCospan.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun {X Y} f Z ↦ by
        obtain ⟨P, rfl⟩ := OPetri.exists_mk f
        rw [OPetri.whiskerRight_eq, OPetri.id_eq_mk, OPetri.mk_tensorHom_mk, OPetri.toCospan_mk,
          OPetri.toCospan_mk]
        dsimp only [OPetri.toCospan, Iso.refl_hom]
        rw [Category.comp_id, Category.id_comp, Cospan.whiskerRight_eq, Cospan.id_eq_mk,
          Cospan.mk_tensorHom_mk]; rfl
      μIso_hom_natural_right := fun X {Y Z} f ↦ by
        obtain ⟨P, rfl⟩ := OPetri.exists_mk f
        rw [OPetri.whiskerLeft_eq, OPetri.id_eq_mk, OPetri.mk_tensorHom_mk, OPetri.toCospan_mk,
          OPetri.toCospan_mk]
        dsimp only [OPetri.toCospan, Iso.refl_hom]
        rw [Category.comp_id, Category.id_comp, Cospan.whiskerLeft_eq, Cospan.id_eq_mk,
          Cospan.mk_tensorHom_mk]; rfl
      associativity := fun X Y Z ↦ by
        rw [OPetri.associator_hom_eq, OPetri.isoOfEquiv_hom, OPetri.toCospan_mk]
        dsimp only [OPetri.toCospan, Iso.refl_hom]
        rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id,
          Cospan.associator_hom_eq, Cospan.isoOfEquiv_hom, Category.comp_id]; rfl
      left_unitality := fun X ↦ by
        rw [OPetri.leftUnitor_hom_eq, OPetri.isoOfEquiv_hom, OPetri.toCospan_mk]
        dsimp only [OPetri.toCospan, Iso.refl_hom]
        rw [id_whiskerRight, Category.id_comp, Category.id_comp, Cospan.leftUnitor_hom_eq,
          Cospan.isoOfEquiv_hom]; rfl
      right_unitality := fun X ↦ by
        rw [OPetri.rightUnitor_hom_eq, OPetri.isoOfEquiv_hom, OPetri.toCospan_mk]
        dsimp only [OPetri.toCospan, Iso.refl_hom]
        rw [whiskerLeft_id, Category.id_comp, Category.id_comp, Cospan.rightUnitor_hom_eq,
          Cospan.isoOfEquiv_hom]; rfl }

@[simp] theorem toCospan_ε : Functor.LaxMonoidal.ε OPetri.toCospan = 𝟙 _ := (rfl)
@[simp] theorem toCospan_η : Functor.OplaxMonoidal.η OPetri.toCospan = 𝟙 _ := (rfl)
@[simp] theorem toCospan_μ (X Y : OPetri) :
    Functor.LaxMonoidal.μ OPetri.toCospan X Y = 𝟙 _ := (rfl)
@[simp] theorem toCospan_δ (X Y : OPetri) :
    Functor.OplaxMonoidal.δ OPetri.toCospan X Y = 𝟙 _ := (rfl)

/-- `OPetri.toCospan` is braided monoidal. -/
noncomputable instance instBraidedOPetriToCospan : OPetri.toCospan.Braided where
  braided X Y := by
    rw [toCospan_μ, toCospan_μ, OPetri.braiding_hom_eq, OPetri.isoOfEquiv_hom, OPetri.toCospan_mk]
    dsimp only [OPetri.toCospan]
    rw [Category.id_comp, Category.comp_id, Cospan.braiding_hom_eq, Cospan.isoOfEquiv_hom]; rfl

/-- `OPetri.ofCospan` is strict monoidal. -/
noncomputable instance instMonoidalOPetriOfCospan : OPetri.ofCospan.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun {X Y} f Z ↦ by
        obtain ⟨c, rfl⟩ := Cospan.exists_mk f
        rw [Cospan.whiskerRight_eq, Cospan.id_eq_mk, Cospan.mk_tensorHom_mk, OPetri.ofCospan_mk,
          OPetri.ofCospan_mk]
        dsimp only [OPetri.ofCospan, Iso.refl_hom]
        rw [Category.comp_id, Category.id_comp, OPetri.whiskerRight_eq, OPetri.id_eq_mk,
          OPetri.mk_tensorHom_mk]
        exact OPetri.mk_eq_mk_of_empty (CospanIso.refl _)
          (isEmpty_ofCospan_sum _ _) instIsEmptyFinObjZero
      μIso_hom_natural_right := fun X {Y Z} f ↦ by
        obtain ⟨c, rfl⟩ := Cospan.exists_mk f
        rw [Cospan.whiskerLeft_eq, Cospan.id_eq_mk, Cospan.mk_tensorHom_mk, OPetri.ofCospan_mk,
          OPetri.ofCospan_mk]
        dsimp only [OPetri.ofCospan, Iso.refl_hom]
        rw [Category.comp_id, Category.id_comp, OPetri.whiskerLeft_eq, OPetri.id_eq_mk,
          OPetri.mk_tensorHom_mk]
        exact OPetri.mk_eq_mk_of_empty (CospanIso.refl _)
          (isEmpty_ofCospan_sum _ _) instIsEmptyFinObjZero
      associativity := fun X Y Z ↦ by
        rw [Cospan.associator_hom_eq, Cospan.isoOfEquiv_hom, OPetri.ofCospan_mk]
        dsimp only [OPetri.ofCospan, Iso.refl_hom]
        rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id,
          OPetri.associator_hom_eq, OPetri.isoOfEquiv_hom, Category.comp_id]; rfl
      left_unitality := fun X ↦ by
        rw [Cospan.leftUnitor_hom_eq, Cospan.isoOfEquiv_hom, OPetri.ofCospan_mk]
        dsimp only [OPetri.ofCospan, Iso.refl_hom]
        rw [id_whiskerRight, Category.id_comp, Category.id_comp, OPetri.leftUnitor_hom_eq,
          OPetri.isoOfEquiv_hom]
      right_unitality := fun X ↦ by
        rw [Cospan.rightUnitor_hom_eq, Cospan.isoOfEquiv_hom, OPetri.ofCospan_mk]
        dsimp only [OPetri.ofCospan, Iso.refl_hom]
        rw [whiskerLeft_id, Category.id_comp, Category.id_comp, OPetri.rightUnitor_hom_eq,
          OPetri.isoOfEquiv_hom] }

@[simp] theorem ofCospan_ε : Functor.LaxMonoidal.ε OPetri.ofCospan = 𝟙 _ := (rfl)
@[simp] theorem ofCospan_η : Functor.OplaxMonoidal.η OPetri.ofCospan = 𝟙 _ := (rfl)
@[simp] theorem ofCospan_μ (X Y : Cospan.{0}) :
    Functor.LaxMonoidal.μ OPetri.ofCospan X Y = 𝟙 _ := (rfl)
@[simp] theorem ofCospan_δ (X Y : Cospan.{0}) :
    Functor.OplaxMonoidal.δ OPetri.ofCospan X Y = 𝟙 _ := (rfl)

/-- `OPetri.ofCospan` is braided monoidal. -/
noncomputable instance instBraidedOPetriOfCospan : OPetri.ofCospan.Braided where
  braided X Y := by
    rw [ofCospan_μ, ofCospan_μ, Cospan.braiding_hom_eq, Cospan.isoOfEquiv_hom, OPetri.ofCospan_mk]
    dsimp only [OPetri.ofCospan]
    rw [Category.id_comp, Category.comp_id, OPetri.braiding_hom_eq, OPetri.isoOfEquiv_hom]; rfl

end CategoryOPetri

section CategoryMOPetri

/-! ### Part 3: Wide Symmetric Monoidal Subcategory `MOPetri` -/

/-- Morphism property on `OPetri` selecting open Petri nets with injective cospan legs. -/
def isMonicOpenPetri : MorphismProperty OPetri :=
  fun _ _ f ↦ isMonicCospan (OPetri.toCospan.map f)

theorem isMonicOpenPetri_def {X Y : OPetri} (f : X ⟶ Y) :
    isMonicOpenPetri f ↔ isMonicCospan (OPetri.toCospan.map f) := Iff.rfl

@[simp, grind =] theorem isMonicOpenPetri_mk {X Y : OPetri}
    (P : OpenPetriRep X.asFintype Y.asFintype) :
    isMonicOpenPetri (OPetri.mk P) ↔ P.IsMonic :=
  (isMonicCospan_mk P.cospan).trans (OpenPetriRep.isMonic_iff P).symm

/-- Every isomorphism in `OPetri` is monic. -/
theorem isMonicOpenPetri_of_isIso {X Y : OPetri} (f : X ⟶ Y) [IsIso f] : isMonicOpenPetri f :=
  isMonicCospan_of_isIso (OPetri.toCospan.map f)

instance instIsMultiplicativeIsMonicOpenPetri : isMonicOpenPetri.IsMultiplicative where
  id_mem X := by rw [isMonicOpenPetri_def, OPetri.toCospan.map_id]; exact isMonicCospan.id_mem _
  comp_mem f g hf hg := by
    rw [isMonicOpenPetri_def, OPetri.toCospan.map_comp]; exact isMonicCospan.comp_mem _ _ hf hg

instance instIsMonoidalIsMonicOpenPetri : isMonicOpenPetri.IsMonoidal :=
  MorphismProperty.IsMonoidal.mk' isMonicOpenPetri fun f g hf hg ↦ by
    obtain ⟨P, rfl⟩ := OPetri.exists_mk f; obtain ⟨Q, rfl⟩ := OPetri.exists_mk g
    rw [OPetri.mk_tensorHom_mk, isMonicOpenPetri_mk, OpenPetriRep.isMonic_iff]
    rw [isMonicOpenPetri_mk, OpenPetriRep.isMonic_iff] at hf hg
    exact ⟨Sum.map_injective.mpr ⟨hf.1, hg.1⟩, Sum.map_injective.mpr ⟨hf.2, hg.2⟩⟩

instance instIsStableUnderAssociatorIsMonicOpenPetri :
    isMonicOpenPetri.IsStableUnderAssociator where
  associator_hom_mem _ _ _ := isMonicOpenPetri_of_isIso _
  associator_inv_mem _ _ _ := isMonicOpenPetri_of_isIso _

instance instIsStableUnderUnitorIsMonicOpenPetri : isMonicOpenPetri.IsStableUnderUnitor where
  leftUnitor_hom_mem _ := isMonicOpenPetri_of_isIso _
  leftUnitor_inv_mem _ := isMonicOpenPetri_of_isIso _
  rightUnitor_hom_mem _ := isMonicOpenPetri_of_isIso _
  rightUnitor_inv_mem _ := isMonicOpenPetri_of_isIso _

instance instIsMonoidalStableIsMonicOpenPetri : isMonicOpenPetri.IsMonoidalStable where

instance instIsStableUnderBraidingIsMonicOpenPetri : isMonicOpenPetri.IsStableUnderBraiding where
  braiding_hom_mem _ _ := isMonicOpenPetri_of_isIso _
  braiding_inv_mem _ _ := isMonicOpenPetri_of_isIso _

/-- The wide symmetric monoidal subcategory `MOPetri` of monically open Petri nets. -/
abbrev MOPetri : Type 1 := WideSubcategory isMonicOpenPetri

namespace MOPetri

/-- View `X : FintypeCat.{0}` as an object of `MOPetri`. -/
abbrev of (X : FintypeCat.{0}) : MOPetri := ⟨OPetri.of X⟩
/-- Underlying `FintypeCat.{0}` object of `X : MOPetri`. -/
abbrev asFintype (X : MOPetri) : FintypeCat.{0} := X.obj.asFintype
/-- Faithful symmetric monoidal inclusion functor `MOPetri ⥤ OPetri`. -/
noncomputable abbrev inclusion : MOPetri ⥤ OPetri := wideSubcategoryInclusion isMonicOpenPetri

/-- Construct a morphism in `MOPetri` from a monic `OpenPetriRep`. -/
noncomputable def mk {X Y : MOPetri} (P : OpenPetriRep X.obj.asFintype Y.obj.asFintype)
    (hP : P.IsMonic) : X ⟶ Y :=
  ⟨OPetri.mk P, (isMonicOpenPetri_mk P).mpr hP⟩

theorem mk_def {X Y : MOPetri} (P : OpenPetriRep X.obj.asFintype Y.obj.asFintype)
    (hP : P.IsMonic) : mk P hP = ⟨OPetri.mk P, (isMonicOpenPetri_mk P).mpr hP⟩ := (rfl)
@[grind =] theorem inclusion_mk {X Y : MOPetri}
    (P : OpenPetriRep X.obj.asFintype Y.obj.asFintype) (hP : P.IsMonic) :
    inclusion.map (mk P hP) = OPetri.mk P := (rfl)

/-- Every morphism in `MOPetri` is represented by a monic `OpenPetriRep`. -/
theorem exists_mk {X Y : MOPetri} (f : X ⟶ Y) :
    ∃ (P : OpenPetriRep X.obj.asFintype Y.obj.asFintype) (hP : P.IsMonic), f = mk P hP := by
  obtain ⟨P, hP_eq⟩ := OPetri.exists_mk f.hom
  exact ⟨P, (isMonicOpenPetri_mk P).mp (hP_eq ▸ f.property), InducedWideCategory.Hom.ext hP_eq⟩

theorem mk_eq_mk_iff {X Y : MOPetri} {P Q : OpenPetriRep X.obj.asFintype Y.obj.asFintype}
    (hP : P.IsMonic) (hQ : Q.IsMonic) : mk P hP = mk Q hQ ↔ Nonempty (OpenPetriIso P Q) :=
  InducedWideCategory.Hom.ext_iff.trans (OPetri.mk_eq_mk_iff P Q)

theorem id_eq_mk (X : MOPetri) :
    (𝟙 X : X ⟶ X) = mk (OpenPetriRep.id X.obj.asFintype)
      ((OpenPetriRep.isMonic_iff _).mpr ⟨Function.injective_id, Function.injective_id⟩) := (rfl)

@[simp, grind =] theorem mk_comp_mk {X Y Z : MOPetri}
    (P : OpenPetriRep X.obj.asFintype Y.obj.asFintype) (hP : P.IsMonic)
    (Q : OpenPetriRep Y.obj.asFintype Z.obj.asFintype) (hQ : Q.IsMonic) :
    mk P hP ≫ mk Q hQ = mk (P.comp Q) ((isMonicOpenPetri_mk (P.comp Q)).mp
      (isMonicOpenPetri.comp_mem (OPetri.mk P) (OPetri.mk Q)
        ((isMonicOpenPetri_mk P).mpr hP) ((isMonicOpenPetri_mk Q).mpr hQ))) := (rfl)

@[simp, grind =] theorem mk_tensorHom_mk {X₁ Y₁ X₂ Y₂ : MOPetri}
    (P : OpenPetriRep X₁.obj.asFintype Y₁.obj.asFintype) (hP : P.IsMonic)
    (Q : OpenPetriRep X₂.obj.asFintype Y₂.obj.asFintype) (hQ : Q.IsMonic) :
    mk P hP ⊗ₘ mk Q hQ = mk (X := X₁ ⊗ X₂) (Y := Y₁ ⊗ Y₂) (P.sum Q)
      ((OpenPetriRep.isMonic_iff _).mpr
        ⟨Sum.map_injective.mpr ⟨((OpenPetriRep.isMonic_iff _).mp hP).1,
          ((OpenPetriRep.isMonic_iff _).mp hQ).1⟩,
         Sum.map_injective.mpr ⟨((OpenPetriRep.isMonic_iff _).mp hP).2,
          ((OpenPetriRep.isMonic_iff _).mp hQ).2⟩⟩) := (rfl)

/-- Lift a bijection `e : X.obj ≃ Y.obj` to a transitionless isomorphism in `MOPetri`. -/
noncomputable def isoOfEquiv {X Y : MOPetri} (e : X.obj ≃ Y.obj) : X ≅ Y :=
  WideSubcategory.isoMk (OPetri.isoOfEquiv e)
    (isMonicOpenPetri_of_isIso _) (isMonicOpenPetri_of_isIso _)

/-- Forgetful functor `MOPetri ⥤ MonicCospan.{0}` discarding decorating Petri nets. -/
@[expose] noncomputable def toCospan : MOPetri ⥤ MonicCospan.{0} :=
  WideSubcategory.lift isMonicCospan (inclusion ⋙ OPetri.toCospan) fun _ _ f ↦
    (isMonicOpenPetri_def f.hom).mp f.property

@[simp, grind =] theorem toCospan_obj (X : MOPetri) :
    toCospan.obj X = ⟨Cospan.of X.obj.asFintype⟩ := rfl
@[simp, grind =] theorem toCospan_map_hom {X Y : MOPetri} (f : X ⟶ Y) :
    (toCospan.map f).hom = OPetri.toCospan.map f.hom := rfl

noncomputable instance instMonoidalMOPetriToCospan : toCospan.Monoidal :=
  WideSubcategory.monoidalLift isMonicCospan (inclusion ⋙ OPetri.toCospan) _
    (isMonicCospan_of_isIso _) (isMonicCospan_of_isIso _)
    (fun _ _ ↦ isMonicCospan_of_isIso _) (fun _ _ ↦ isMonicCospan_of_isIso _)

noncomputable instance instBraidedMOPetriToCospan : toCospan.Braided where
  braided X Y := InducedWideCategory.Hom.ext (by
    dsimp only [toCospan]
    exact Functor.LaxBraided.braided (F := inclusion ⋙ OPetri.toCospan) X Y)

/-- Transitionless embedding functor `MonicCospan.{0} ⥤ MOPetri`. -/
@[expose] noncomputable def ofMonicCospan : MonicCospan.{0} ⥤ MOPetri :=
  WideSubcategory.lift isMonicOpenPetri
    (wideSubcategoryInclusion isMonicCospan ⋙ OPetri.ofCospan)
    fun _ _ c ↦ by
      obtain ⟨r, hr⟩ := Cospan.exists_mk c.hom
      change isMonicOpenPetri (OPetri.ofCospan.map c.hom)
      have hc : isMonicCospan (Cospan.mk r) := hr ▸ c.property
      rw [hr, OPetri.ofCospan_mk]
      exact (isMonicOpenPetri_mk _).mpr ((OpenPetriRep.isMonic_iff _).mpr
        ((isMonicCospan_mk r).mp hc))

@[simp, grind =] theorem ofMonicCospan_obj (X : MonicCospan.{0}) :
    ofMonicCospan.obj X = ⟨OPetri.of X.obj.asFintype⟩ := rfl
@[simp, grind =] theorem ofMonicCospan_map_hom {X Y : MonicCospan.{0}} (c : X ⟶ Y) :
    (ofMonicCospan.map c).hom = OPetri.ofCospan.map c.hom := rfl

noncomputable instance instMonoidalOfMonicCospan : ofMonicCospan.Monoidal :=
  WideSubcategory.monoidalLift isMonicOpenPetri
    (wideSubcategoryInclusion isMonicCospan ⋙ OPetri.ofCospan) _
    (isMonicOpenPetri_of_isIso _) (isMonicOpenPetri_of_isIso _)
    (fun _ _ ↦ isMonicOpenPetri_of_isIso _) (fun _ _ ↦ isMonicOpenPetri_of_isIso _)

noncomputable instance instBraidedOfMonicCospan : ofMonicCospan.Braided where
  braided X Y := InducedWideCategory.Hom.ext (by
    dsimp only [ofMonicCospan]
    exact Functor.LaxBraided.braided
      (F := wideSubcategoryInclusion isMonicCospan ⋙ OPetri.ofCospan) X Y)

/-- Predicate asserting that a morphism in `MOPetri` is transitionless. -/
def isTransitionless {X Y : MOPetri} (f : X ⟶ Y) : Prop := OPetri.isTransitionless f.hom
theorem isTransitionless_iff {X Y : MOPetri} (f : X ⟶ Y) :
    isTransitionless f ↔ OPetri.isTransitionless f.hom := Iff.rfl
@[simp, grind =] theorem isTransitionless_mk {X Y : MOPetri}
    (P : OpenPetriRep X.obj.asFintype Y.obj.asFintype) (hP : P.IsMonic) :
    isTransitionless (mk P hP) ↔ IsEmpty P.net.transitions := OPetri.isTransitionless_mk P

/-- Every transitionless mope net factors through `MOPetri.ofMonicCospan`. -/
theorem isTransitionless_iff_exists_ofMonicCospan {X Y : MOPetri} (f : X ⟶ Y) :
    isTransitionless f ↔
      ∃ c : (⟨Cospan.of X.obj.asFintype⟩ : MonicCospan.{0}) ⟶ ⟨Cospan.of Y.obj.asFintype⟩,
        f = ofMonicCospan.map c := by
  constructor
  · intro hf
    obtain ⟨c₀, hc₀⟩ := (OPetri.isTransitionless_iff_exists_ofCospan f.hom).mp hf
    have hmc : isMonicCospan c₀ := by
      have h : isMonicOpenPetri (OPetri.ofCospan.map c₀) := hc₀ ▸ f.property
      obtain ⟨r, rfl⟩ := Cospan.exists_mk c₀
      rw [OPetri.ofCospan_mk] at h
      exact (isMonicCospan_mk r).mpr ((OpenPetriRep.isMonic_iff _).mp
        ((isMonicOpenPetri_mk _).mp h))
    exact ⟨⟨c₀, hmc⟩, InducedWideCategory.Hom.ext hc₀⟩
  · rintro ⟨c, rfl⟩; exact (OPetri.isTransitionless_iff_exists_ofCospan _).mpr ⟨c.hom, rfl⟩

/-- Every isomorphism in `MOPetri` is transitionless. -/
theorem isTransitionless_of_isIso {X Y : MOPetri} (f : X ⟶ Y) [IsIso f] : isTransitionless f :=
  have : IsIso f.hom := inclusion.map_isIso f
  OPetri.isTransitionless_of_isIso f.hom

end MOPetri

end CategoryMOPetri

section AdditiveInvariantsAndCounters

/-! ### Part 4: Additive Invariants (`BN`) and Transition Counters -/

/-- The single-object symmetric monoidal category `Bℕ` induced by `(ℕ, +, 0)`. -/
abbrev BN : Type := SingleObj (Multiplicative ℕ)

/-- A functor `F : OPetri ⥤ BN` is an additive invariant when it admits a strong monoidal
structure. -/
def IsAdditiveInvariant (F : OPetri ⥤ BN) : Prop := Nonempty F.Monoidal
theorem isAdditiveInvariant_def (F : OPetri ⥤ BN) :
    IsAdditiveInvariant F ↔ Nonempty F.Monoidal := (Iff.rfl)

/-- A functor `F : OPetri ⥤ BN` is an additive invariant iff its additive valuation satisfies
`F.valAdd (f ⊗ₘ g) = F.valAdd f + F.valAdd g`. -/
theorem isAdditiveInvariant_iff (F : OPetri ⥤ BN) : IsAdditiveInvariant F ↔
    ∀ {W X Y Z : OPetri} (f : W ⟶ X) (g : Y ⟶ Z),
      F.valAdd (f ⊗ₘ g) = F.valAdd f + F.valAdd g := by
  rw [isAdditiveInvariant_def]; exact F.nonempty_monoidal_multiplicative_iff

/-- A functor `F : MOPetri ⥤ BN` is an additive invariant when it admits a strong monoidal
structure. -/
def mopeIsAdditiveInvariant (F : MOPetri ⥤ BN) : Prop := Nonempty F.Monoidal
theorem mopeIsAdditiveInvariant_def (F : MOPetri ⥤ BN) :
    mopeIsAdditiveInvariant F ↔ Nonempty F.Monoidal := (Iff.rfl)

/-- A functor `F : MOPetri ⥤ BN` is an additive invariant iff its additive valuation satisfies
`F.valAdd (f ⊗ₘ g) = F.valAdd f + F.valAdd g`. -/
theorem mopeIsAdditiveInvariant_iff (F : MOPetri ⥤ BN) : mopeIsAdditiveInvariant F ↔
    ∀ {W X Y Z : MOPetri} (f : W ⟶ X) (g : Y ⟶ Z),
      F.valAdd (f ⊗ₘ g) = F.valAdd f + F.valAdd g := by
  rw [mopeIsAdditiveInvariant_def]; exact F.nonempty_monoidal_multiplicative_iff

namespace OPetri

/-- Number of transitions in an open Petri net having `m` input arcs and `n` output arcs. -/
noncomputable def countArcs (m n : ℕ) {X Y : OPetri} (f : X ⟶ Y) : ℕ :=
  lift (fun P ↦ PetriNet.countArcs m n P.net) (fun _ _ ⟨e⟩ ↦ OpenPetriIso.countArcs_eq m n e) f

@[simp, grind =] theorem countArcs_mk (m n : ℕ) {X Y : OPetri}
    (P : OpenPetriRep X.asFintype Y.asFintype) :
    countArcs m n (mk P) = PetriNet.countArcs m n P.net := (rfl)
@[simp, grind =] theorem countArcs_id (m n : ℕ) (X : OPetri) : countArcs m n (𝟙 X) = 0 := by
  rw [id_eq_mk, countArcs_mk]; exact PetriNet.countArcs_empty m n
@[simp, grind =] theorem countArcs_comp (m n : ℕ) {X Y Z : OPetri} (f : X ⟶ Y) (g : Y ⟶ Z) :
    countArcs m n (f ≫ g) = countArcs m n f + countArcs m n g := by
  obtain ⟨P, rfl⟩ := exists_mk f; obtain ⟨Q, rfl⟩ := exists_mk g
  exact OpenPetriIso.countArcs_comp m n P Q
@[simp, grind =] theorem countArcs_tensorHom (m n : ℕ) {X₁ Y₁ X₂ Y₂ : OPetri}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    countArcs m n (f ⊗ₘ g) = countArcs m n f + countArcs m n g := by
  obtain ⟨P, rfl⟩ := exists_mk f; obtain ⟨Q, rfl⟩ := exists_mk g
  rw [mk_tensorHom_mk, countArcs_mk, countArcs_mk, countArcs_mk, OpenPetriRep.sum_net]
  exact PetriNet.countArcs_sum m n P.net Q.net
@[simp, grind =] theorem countArcs_ofCospan (m n : ℕ) {X Y : Cospan.{0}} (c : X ⟶ Y) :
    countArcs m n (ofCospan.map c) = 0 := by
  obtain ⟨r, rfl⟩ := Cospan.exists_mk c; exact PetriNet.countArcs_empty m n

/-- Transitionless morphisms in `OPetri` have `0` transitions of every `(m, n)` arc signature. -/
theorem countArcs_of_isTransitionless (m n : ℕ) {X Y : OPetri} {f : X ⟶ Y}
    (hf : isTransitionless f) : countArcs m n f = 0 := by
  obtain ⟨c, rfl⟩ := (isTransitionless_iff_exists_ofCospan f).mp hf
  exact countArcs_ofCospan m n c

/-- Isomorphisms in `OPetri` have `0` transitions of every `(m, n)` arc signature. -/
theorem countArcs_eq_zero_of_isIso (m n : ℕ) {X Y : OPetri} (f : X ⟶ Y) [IsIso f] :
    countArcs m n f = 0 := countArcs_of_isTransitionless m n (isTransitionless_of_isIso f)

/-- For any morphism `f` in `OPetri`, only finitely many `(m, n)` satisfy `countArcs m n f ≠ 0`.
-/
theorem finite_support_countArcs {X Y : OPetri} (f : X ⟶ Y) :
    (Function.support fun p : ℕ × ℕ ↦ countArcs p.1 p.2 f).Finite := by
  obtain ⟨P, rfl⟩ := exists_mk f; exact PetriNet.finite_support_countArcs P.net

/-- Number of transitions in an open Petri net having body type `β`. -/
noncomputable def countBodyType (β : PetriNet.BodyType) {X Y : OPetri} (f : X ⟶ Y) : ℕ :=
  lift (fun P ↦ PetriNet.countBodyType β P.net)
    (fun _ _ ⟨e⟩ ↦ OpenPetriIso.countBodyType_eq β e) f

@[simp, grind =] theorem countBodyType_mk (β : PetriNet.BodyType) {X Y : OPetri}
    (P : OpenPetriRep X.asFintype Y.asFintype) :
    countBodyType β (mk P) = PetriNet.countBodyType β P.net := (rfl)
@[simp, grind =] theorem countBodyType_id (β : PetriNet.BodyType) (X : OPetri) :
    countBodyType β (𝟙 X) = 0 := by
  rw [id_eq_mk, countBodyType_mk]; exact PetriNet.countBodyType_empty β
@[simp, grind =] theorem countBodyType_tensorHom (β : PetriNet.BodyType)
    {X₁ Y₁ X₂ Y₂ : OPetri} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    countBodyType β (f ⊗ₘ g) = countBodyType β f + countBodyType β g := by
  obtain ⟨P, rfl⟩ := exists_mk f; obtain ⟨Q, rfl⟩ := exists_mk g
  rw [mk_tensorHom_mk, countBodyType_mk, countBodyType_mk, countBodyType_mk, OpenPetriRep.sum_net]
  exact PetriNet.countBodyType_sum β P.net Q.net
@[simp, grind =] theorem countBodyType_ofCospan (β : PetriNet.BodyType)
    {X Y : Cospan.{0}} (c : X ⟶ Y) : countBodyType β (ofCospan.map c) = 0 := by
  obtain ⟨r, rfl⟩ := Cospan.exists_mk c; exact PetriNet.countBodyType_empty β

/-- Transitionless morphisms in `OPetri` have `0` transitions of every body type `β`. -/
theorem countBodyType_of_isTransitionless (β : PetriNet.BodyType) {X Y : OPetri} {f : X ⟶ Y}
    (hf : isTransitionless f) : countBodyType β f = 0 := by
  obtain ⟨c, rfl⟩ := (isTransitionless_iff_exists_ofCospan f).mp hf
  exact countBodyType_ofCospan β c

/-- Isomorphisms in `OPetri` have `0` transitions of every body type `β`. -/
theorem countBodyType_eq_zero_of_isIso (β : PetriNet.BodyType) {X Y : OPetri}
    (f : X ⟶ Y) [IsIso f] : countBodyType β f = 0 :=
  countBodyType_of_isTransitionless β (isTransitionless_of_isIso f)

/-- For any morphism `f` in `OPetri`, only finitely many `β` satisfy `countBodyType β f ≠ 0`. -/
theorem finite_support_countBodyType {X Y : OPetri} (f : X ⟶ Y) :
    (Function.support fun β : PetriNet.BodyType ↦ countBodyType β f).Finite := by
  obtain ⟨P, rfl⟩ := exists_mk f; exact PetriNet.finite_support_countBodyType P.net

/-- Body-type count is additive under composition of monic morphisms in `OPetri`. -/
theorem countBodyType_comp_of_isMonic (β : PetriNet.BodyType) {X Y Z : OPetri}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : isMonicOpenPetri f) (hg : isMonicOpenPetri g) :
    countBodyType β (f ≫ g) = countBodyType β f + countBodyType β g := by
  obtain ⟨P, rfl⟩ := exists_mk f; obtain ⟨Q, rfl⟩ := exists_mk g
  rw [isMonicOpenPetri_mk] at hf hg; exact OpenPetriIso.countBodyType_comp_of_isMonic β hf hg

end OPetri

namespace MOPetri

/-- Number of transitions in a mope net having body type `β`. -/
noncomputable def countBodyType (β : PetriNet.BodyType) {X Y : MOPetri} (f : X ⟶ Y) : ℕ :=
  OPetri.countBodyType β f.hom

theorem countBodyType_def (β : PetriNet.BodyType) {X Y : MOPetri} (f : X ⟶ Y) :
    countBodyType β f = OPetri.countBodyType β f.hom := (rfl)
@[simp, grind =] theorem countBodyType_mk (β : PetriNet.BodyType) {X Y : MOPetri}
    (P : OpenPetriRep X.obj.asFintype Y.obj.asFintype) (hP : P.IsMonic) :
    countBodyType β (mk P hP) = PetriNet.countBodyType β P.net := (rfl)
@[simp, grind =] theorem countBodyType_id (β : PetriNet.BodyType) (X : MOPetri) :
    countBodyType β (𝟙 X) = 0 := by rw [countBodyType_def]; exact OPetri.countBodyType_id β X.obj
@[simp, grind =] theorem countBodyType_comp (β : PetriNet.BodyType) {X Y Z : MOPetri}
    (f : X ⟶ Y) (g : Y ⟶ Z) : countBodyType β (f ≫ g) = countBodyType β f + countBodyType β g :=
  OPetri.countBodyType_comp_of_isMonic β f.property g.property
@[simp, grind =] theorem countBodyType_tensorHom (β : PetriNet.BodyType)
    {X₁ Y₁ X₂ Y₂ : MOPetri} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    countBodyType β (f ⊗ₘ g) = countBodyType β f + countBodyType β g := by
  rw [countBodyType_def]; exact OPetri.countBodyType_tensorHom β f.hom g.hom
@[simp, grind =] theorem countBodyType_ofMonicCospan (β : PetriNet.BodyType)
    {X Y : MonicCospan.{0}} (c : X ⟶ Y) : countBodyType β (ofMonicCospan.map c) = 0 := by
  rw [countBodyType_def, ofMonicCospan_map_hom]; exact OPetri.countBodyType_ofCospan β c.hom

/-- Transitionless morphisms in `MOPetri` have `0` transitions of every body type `β`. -/
theorem countBodyType_of_isTransitionless (β : PetriNet.BodyType) {X Y : MOPetri} {f : X ⟶ Y}
    (hf : isTransitionless f) : countBodyType β f = 0 :=
  OPetri.countBodyType_of_isTransitionless β hf

/-- Isomorphisms in `MOPetri` have `0` transitions of every body type `β`. -/
theorem countBodyType_eq_zero_of_isIso (β : PetriNet.BodyType) {X Y : MOPetri}
    (f : X ⟶ Y) [IsIso f] : countBodyType β f = 0 :=
  have : IsIso f.hom := inclusion.map_isIso f
  OPetri.countBodyType_eq_zero_of_isIso β f.hom

/-- For any morphism `f` in `MOPetri`, only finitely many `β` satisfy `countBodyType β f ≠ 0`. -/
theorem finite_support_countBodyType {X Y : MOPetri} (f : X ⟶ Y) :
    (Function.support fun β : PetriNet.BodyType ↦ countBodyType β f).Finite :=
  OPetri.finite_support_countBodyType f.hom

end MOPetri

end AdditiveInvariantsAndCounters

end Papers.arxiv_2303_01643
