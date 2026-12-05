module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, "Domain Theory in Constructive
   and Predicative Univalent Foundations", arXiv:2301.12405 (v1),
   https://arxiv.org/abs/2301.12405v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.TypeTheory.SimpleType
public import PaperLib.Logic.Constructive.SetoidWType.DependentWType
public import Mathlib.Data.W.Basic
public import Papers.arxiv_2301_12405.LogicAndResizing

/-!
# Set Quotients, Replacement, Indexed W-Types, and Decidable Equality

Chapter 2, Sections 2.10–2.11 (`univalent-foundations.tex`, lines 2062–3240) of Tom de Jong,
*Domain Theory in Constructive and Predicative Univalent Foundations* (`arXiv:2301.12405v1`),
formalized under standard Lean axioms.

## Source correspondence ( → Lean)

- §2.10.1 (`Voevodsky-prop-trunc-func`, `prop-trunc-implies-resizing-of-VV-trunc`):
  `VoevodskyTrunc`, `voevodskyTruncMk`, `voevodskyTruncMap`, `truncEquivVoevodskyTrunc`,
  `smallTypeData_voevodskyTrunc`, `voevodskyTruncElimAnyUniv`.
- §2.10.2 (`set-quotient-induction`, `eta-respects-and-effective`,
  `set-quotient-universal-property`, `quotient-resizing-1`, `quotient-resizing-2`):
  `OmegaEquivRel`, `SetQuot`, `isHSet_setQuot`, `setQuotEta`, `setQuot_induction`,
  `RespectsEquivRel`, `setQuotEta_eq_iff`, `setQuotDesc`, `setQuotMapEquiv`,
  `setQuotEquivQuotient`, `small_setQuot_of_omegaResizing`,
  `propositionalResizing_of_small_setQuot_two`.
- §2.10.3–2.10.4 (`existence-of-set-quotients`, `set-quotients-give-propositional-truncations`,
  `existence-of-small-set-quotients`): `AbstractSetQuotient`, `AbstractSetQuotient.equiv`,
  `AbstractSetQuotient.induction`, `setQuotients_give_propositionalTruncations`,
  `AbstractSetQuotient.effective`, `SetReplacementPrinciple`, `HasSmallSetQuotients`,
  `setReplacement_iff_hasSmallSetQuotients`.
- §2.11 (`W-PCF-types`, `def:indexed-W-type`, `nonindexed-as-indexed-over-One`, `W-PCF-terms`,
  `picompact`, `emptyunitpicompact`, `coproductpicompact`, `indexedWtypedeceq'`, `Wtypedeceq`,
  `PCF-terms-have-decidable-equality`, `rightpairinj`, `eqtosubtreeeq`, `tofib`,
  `tofibtransport`, `indexedWtypedeceqtransport`): `natEquivWType`, `simpleTypeEquivWType`,
  `IndexedWType`, `indexedWTypeEquivDWType`, `dwTypeEquivIndexedWType`, `BasicPCFTerm`,
  `basicPCFTermEquivWType`, `IsPiCompact`, `isPiCompact_sum`, `IndexedWType.hasDecidableEqType`,
  `hasDecidableEqType_dwType`, `hasDecidableEqType_wType`, `hasDecidableEqType_basicPCFTerm`.

## Formalization Notes: None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12405

open PaperLib (DWType)

/-! ## Voevodsky propositional truncation and resizing -/
section VoevodskyTruncSec
universe u w
variable {X Y Z P : Type u} {Q : Type w}
/-- Voevodsky's impredicative propositional truncation of `X : Type u`. -/
def VoevodskyTrunc (X : Type u) : Type (u + 1) := ∀ (P : Type u) [Subsingleton P], (X → P) → P
/-- For every `X : Type u`, `VoevodskyTrunc X` is a subsingleton. -/
instance instSubsingletonVoevodskyTrunc (X : Type u) : Subsingleton (VoevodskyTrunc X) :=
  ⟨fun Φ Ψ ↦ funext fun P ↦ funext fun hP ↦ funext fun f ↦ @Subsingleton.elim P hP (Φ P f) (Ψ P f)⟩
/-- Unit map sending `x : X` to evaluation at `x` in `VoevodskyTrunc X`. -/
def voevodskyTruncMk (x : X) : VoevodskyTrunc X := fun _ _ f ↦ f x
@[simp] theorem voevodskyTruncMk_apply [Subsingleton P] (x : X) (f : X → P) :
    voevodskyTruncMk x P f = f x := rfl
/-- Same-universe functoriality of `VoevodskyTrunc` by precomposition. -/
def voevodskyTruncMap (f : X → Y) (Φ : VoevodskyTrunc X) : VoevodskyTrunc Y :=
  fun P _ g ↦ Φ P (g ∘ f)
@[simp] theorem voevodskyTruncMap_mk (f : X → Y) (x : X) :
    voevodskyTruncMap f (voevodskyTruncMk x) = voevodskyTruncMk (f x) := rfl
@[simp] theorem voevodskyTruncMap_id (Φ : VoevodskyTrunc X) :
    voevodskyTruncMap (id : X → X) Φ = Φ := rfl
/-- Functoriality of `voevodskyTruncMap` under composition of maps in `Type u`. -/
theorem voevodskyTruncMap_comp (g : Y → Z) (f : X → Y) (Φ : VoevodskyTrunc X) :
    voevodskyTruncMap (g ∘ f) Φ = voevodskyTruncMap g (voevodskyTruncMap f Φ) := rfl
/-- Equivalence between `Trunc X` (in `Type u`) and `VoevodskyTrunc X` (in `Type (u + 1)`). -/
def truncEquivVoevodskyTrunc (X : Type u) : Trunc X ≃ VoevodskyTrunc X :=
  ⟨truncRecSubsingleton voevodskyTruncMk, fun Φ ↦ Φ (Trunc X) Trunc.mk,
   fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
/-- Constructive `u`-smallness witness for `VoevodskyTrunc X` obtained from `Trunc X : Type u`. -/
def smallTypeData_voevodskyTrunc (X : Type u) : SmallTypeData.{u, u + 1} (VoevodskyTrunc X) :=
  ⟨Trunc X, truncEquivVoevodskyTrunc X⟩
/-- Propositional `u`-smallness of `VoevodskyTrunc X` whenever `Trunc X : Type u`. -/
theorem small_voevodskyTrunc (X : Type u) : Small.{u} (VoevodskyTrunc X) :=
  nonempty_smallTypeData_iff_small.mp ⟨smallTypeData_voevodskyTrunc X⟩
/-- Lift `PropositionalResizingData.{w, 0}` into `PropositionalResizingData.{w, u}` via `ULift`. -/
def propositionalResizingData_of_to_zero (r : PropositionalResizingData.{w, 0}) :
    PropositionalResizingData.{w, u} := ⟨fun P _ ↦ ⟨ULift.{u, 0} (r P).1, .trans .ulift (r P).2⟩⟩
/-- Eliminate `VoevodskyTrunc X` into `Q : Type w` using `PropositionalResizingData.{w, u}`. -/
def voevodskyTruncElimOfResizing [Subsingleton Q] (r : PropositionalResizingData.{w, u})
    (f : X → Q) (Φ : VoevodskyTrunc X) : Q :=
  let sQ := r Q; let _ : Subsingleton sQ.1 := sQ.2.injective.subsingleton
  sQ.2 (Φ sQ.1 fun x ↦ sQ.2.symm (f x))
@[simp] theorem voevodskyTruncElimOfResizing_mk [Subsingleton Q]
    (r : PropositionalResizingData.{w, u}) (f : X → Q) (x : X) :
    voevodskyTruncElimOfResizing r f (voevodskyTruncMk x) = f x := (r Q).2.apply_symm_apply (f x)
/-- Eliminate `VoevodskyTrunc X` into any subsingleton `Q : Type w` via resizing to `Type 0`. -/
def voevodskyTruncElimAnyUniv [Subsingleton Q] (r : PropositionalResizingData.{w, 0}) (f : X → Q)
    (Φ : VoevodskyTrunc X) : Q :=
  voevodskyTruncElimOfResizing (propositionalResizingData_of_to_zero.{u, w} r) f Φ
@[simp] theorem voevodskyTruncElimAnyUniv_mk [Subsingleton Q] (r : PropositionalResizingData.{w, 0})
    (f : X → Q) (x : X) : voevodskyTruncElimAnyUniv r f (voevodskyTruncMk x) = f x :=
  voevodskyTruncElimOfResizing_mk _ f x
/-- Under `PropositionalResizing.{w, 0}`, `VoevodskyTrunc X` eliminates uniquely into `Q`. -/
theorem voevodskyTrunc_universal_of_propositionalResizing [Subsingleton Q]
    (hRes : PropositionalResizing.{w, 0}) (f : X → Q) :
    ∃! g : VoevodskyTrunc X → Q, ∀ x : X, g (voevodskyTruncMk x) = f x :=
  let r : PropositionalResizingData.{w, 0} :=
    ⟨fun R hR ↦ Classical.choice (nonempty_smallTypeData_iff_small.mpr (hRes R hR))⟩
  ⟨voevodskyTruncElimAnyUniv r f, voevodskyTruncElimAnyUniv_mk r f,
   fun g _ ↦ subsingleton_pi.elim g _⟩
end VoevodskyTruncSec

/-! ## Set quotients -/
/-- A `v`-valued equivalence relation on `X : Type u`, valued in `Omega.{v}`. -/
structure OmegaEquivRel.{v, u} (X : Type u) : Type (max u (v + 1)) where
  /-- Underlying `Omega.{v}`-valued binary relation on `X`. -/
  rel : X → X → Omega.{v}
  /-- Reflexivity of `rel`. -/
  refl : ∀ x : X, (rel x x).Hold
  /-- Symmetry of `rel`. -/
  symm : ∀ {x y : X}, (rel x y).Hold → (rel y x).Hold
  /-- Transitivity of `rel`. -/
  trans : ∀ {x y z : X}, (rel x y).Hold → (rel y z).Hold → (rel x z).Hold
section SetQuotSec
universe v u w
variable {X : Type u} {A : Type w}
/-- Convert an `OmegaEquivRel.{v, u} X` into Mathlib's `Setoid X`. -/
def OmegaEquivRel.toSetoid (R : OmegaEquivRel.{v, u} X) : Setoid X :=
  ⟨fun x y ↦ (R.rel x y).Hold, ⟨R.refl, R.symm, R.trans⟩⟩
@[simp] theorem OmegaEquivRel.toSetoid_rel (R : OmegaEquivRel.{v, u} X) (x y : X) :
    R.toSetoid.r x y ↔ (R.rel x y).Hold := Iff.rfl
/-- Lift a `Setoid X` to an `Omega.{v}`-valued equivalence relation `OmegaEquivRel.{v, u} X`. -/
def OmegaEquivRel.ofSetoid (s : Setoid X) : OmegaEquivRel.{v, u} X :=
  ⟨fun x y ↦ Omega.mkProp.{v} (s.r x y), s.iseqv.refl, s.iseqv.symm, s.iseqv.trans⟩
@[simp] theorem OmegaEquivRel.hold_ofSetoid (s : Setoid X) (x y : X) :
    ((OmegaEquivRel.ofSetoid.{v, u} s).rel x y).Hold ↔ s.r x y := Iff.rfl
/-- Voevodsky's set quotient `X / R`, defined as `MapImage R.rel` inside `X → Omega.{v}`. -/
def SetQuot (R : OmegaEquivRel.{v, u} X) : Type (max u (v + 1)) := MapImage R.rel
/-- Every set quotient `SetQuot R` is a set (`IsHSet`), as a subtype of `Powerset.{v, u} X`. -/
theorem isHSet_setQuot (R : OmegaEquivRel.{v, u} X) : IsHSet (SetQuot R) :=
  isHSet_of_isLeftCancellable
    (isEmbeddingMap_iff_injective.mp (isEmbeddingMap_mapImage_fst R.rel)) isHSet_powerset
/-- Universal quotient map `η : X → SetQuot R`, defined as the corestriction of `R.rel`. -/
def setQuotEta (R : OmegaEquivRel.{v, u} X) : X → SetQuot R := corestriction R.rel
/-- The universal map `setQuotEta R` is a surjection. -/
theorem isSurjection_setQuotEta (R : OmegaEquivRel.{v, u} X) : IsSurjection (setQuotEta R) :=
  isSurjection_corestriction R.rel
/-- Computable set quotient induction into a subsingleton family `P : SetQuot R → Type w`. -/
def setQuot_induction (R : OmegaEquivRel.{v, u} X) {P : SetQuot R → Type w}
    [∀ q, Subsingleton (P q)] (hP : ∀ x : X, P (setQuotEta R x)) (q : SetQuot R) : P q :=
  truncRecSubsingleton (fun ⟨x, hx⟩ ↦ transport P (sigma_eq_iff_fst_eq.mpr hx) (hP x)) q.2
@[simp] theorem setQuot_induction_eta (R : OmegaEquivRel.{v, u} X) {P : SetQuot R → Type w}
    [∀ q, Subsingleton (P q)] (hP : ∀ x : X, P (setQuotEta R x)) (x : X) :
    setQuot_induction R hP (setQuotEta R x) = hP x := Subsingleton.elim _ _
/-- Predicate asserting that `f : X → A` respects the equivalence relation `R`. -/
def RespectsEquivRel (R : OmegaEquivRel.{v, u} X) (f : X → A) : Prop :=
  ∀ ⦃x y : X⦄, (R.rel x y).Hold → f x = f y
/-- Data-level witness that `f : X → A` respects `R`, subsingleton when `A` is a set. -/
def RespectsEquivRelType (R : OmegaEquivRel.{v, u} X) (f : X → A) : Type (max u v) :=
  ∀ x y : X, (R.rel x y).El → PLift (f x = f y)
/-- Respecting an equivalence relation is a property whenever the codomain `A` is a set. -/
theorem subsingleton_respectsEquivRelType (R : OmegaEquivRel.{v, u} X) (f : X → A) (hA : IsHSet A) :
    Subsingleton (RespectsEquivRelType R f) :=
  @subsingleton_pi X _ fun x ↦ @subsingleton_pi X _ fun y ↦
    @subsingleton_pi (R.rel x y).El _ fun _ ↦ hA (f x) (f y)
/-- The universal map `setQuotEta R` respects `R`. -/
theorem setQuotEta_respects (R : OmegaEquivRel.{v, u} X) : RespectsEquivRel R (setQuotEta R) :=
  fun _ _ hxy ↦ sigma_eq_iff_fst_eq.mpr (Powerset.ext fun _ ↦ ⟨R.trans (R.symm hxy), R.trans hxy⟩)
@[simp] theorem setQuotEta_eq_iff (R : OmegaEquivRel.{v, u} X) {x y : X} :
    setQuotEta R x = setQuotEta R y ↔ (R.rel x y).Hold :=
  ⟨fun h ↦ (congrFun (sigma_eq_iff_fst_eq.mp h) y : R.rel x y = R.rel y y) ▸ R.refl y,
   fun h ↦ setQuotEta_respects R h⟩
/-- Auxiliary functional-graph family over `SetQuot R` used in constructing `setQuotDesc`. -/
def SetQuotGraph (R : OmegaEquivRel.{v, u} X) (f : X → A) (q : SetQuot R) : Type (max w u) :=
  Σ a : A, Trunc { x : X // setQuotEta R x = q ∧ f x = a }
/-- When `A` is a set and `f` respects `R`, `SetQuotGraph R f q` is a subsingleton. -/
theorem subsingleton_setQuotGraph (R : OmegaEquivRel.{v, u} X) (hA : IsHSet A) (f : X → A)
    (hf : RespectsEquivRel R f) (q : SetQuot R) : Subsingleton (SetQuotGraph R f q) :=
  (setQuot_induction R (P := fun q' ↦ PLift (Subsingleton (SetQuotGraph R f q')))
    (fun _ ↦ ⟨⟨fun ⟨a, pa⟩ ⟨b, pb⟩ ↦ sigma_eq_iff_fst_eq.mpr
      (@truncRecSubsingleton _ (PLift (a = b)) (hA a b)
        (fun ⟨_, hx₁, hfx₁⟩ ↦ @truncRecSubsingleton _ (PLift (a = b)) (hA a b)
          (fun ⟨_, hx₂, hfx₂⟩ ↦
            have h₁ := hf ((setQuotEta_eq_iff R).mp hx₁)
            have h₂ := hf ((setQuotEta_eq_iff R).mp hx₂)
            ⟨hfx₁.symm.trans (h₁.trans (h₂.symm.trans hfx₂))⟩) pb) pa).down⟩⟩) q).down
/-- Computable universal descent of `f : X → A` respecting `R` to `SetQuot R → A` for a set `A`. -/
def setQuotDesc (R : OmegaEquivRel.{v, u} X) (hA : IsHSet A) (f : X → A) (hf : RespectsEquivRel R f)
    (q : SetQuot R) : A :=
  let _ : ∀ q', Subsingleton (SetQuotGraph R f q') := subsingleton_setQuotGraph R hA f hf
  (setQuot_induction R (P := SetQuotGraph R f) (fun x ↦ ⟨f x, Trunc.mk ⟨x, rfl, rfl⟩⟩) q).1
@[simp] theorem setQuotDesc_eta (R : OmegaEquivRel.{v, u} X) (hA : IsHSet A) (f : X → A)
    (hf : RespectsEquivRel R f) (x : X) : setQuotDesc R hA f hf (setQuotEta R x) = f x := by
  let _ : ∀ q', Subsingleton (SetQuotGraph R f q') := subsingleton_setQuotGraph R hA f hf
  exact congrArg Sigma.fst (setQuot_induction_eta R (P := SetQuotGraph R f)
    (fun x' ↦ ⟨f x', Trunc.mk ⟨x', rfl, rfl⟩⟩) x)
/-- Uniqueness of maps `SetQuot R → A` into a set `A` factoring `f` through `setQuotEta R`. -/
theorem setQuotDesc_unique (R : OmegaEquivRel.{v, u} X) (hA : IsHSet A) (f : X → A)
    (hf : RespectsEquivRel R f) (g : SetQuot R → A) (hg : ∀ x : X, g (setQuotEta R x) = f x) :
    g = setQuotDesc R hA f hf := funext fun q ↦
  let _ : ∀ q', Subsingleton (PLift (g q' = setQuotDesc R hA f hf q')) :=
    fun q' ↦ hA (g q') (setQuotDesc R hA f hf q')
  (setQuot_induction R (P := fun q' ↦ PLift (g q' = setQuotDesc R hA f hf q'))
    (fun x ↦ ⟨(hg x).trans (setQuotDesc_eta R hA f hf x).symm⟩) q).down
/-- Universal property of `SetQuot R` into any set `A : Type w` in an arbitrary universe `w`. -/
theorem setQuot_universal_property (R : OmegaEquivRel.{v, u} X) (hA : IsHSet A) (f : X → A)
    (hf : RespectsEquivRel R f) : ∃! fBar : SetQuot R → A, fBar ∘ setQuotEta R = f :=
  ⟨setQuotDesc R hA f hf, funext (setQuotDesc_eta R hA f hf),
   fun g hg ↦ setQuotDesc_unique R hA f hf g (congrFun hg)⟩
/-- Univalent-foundations singleton formulation of unique factorization through `setQuotEta R`. -/
theorem isSingleton_setQuot_factor (R : OmegaEquivRel.{v, u} X) (hA : IsHSet A) (f : X → A)
    (hf : RespectsEquivRel R f) : IsSingleton { fBar : SetQuot R → A // fBar ∘ setQuotEta R = f } :=
  ⟨fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ Subtype.ext ((setQuotDesc_unique R hA f hf g₁ (congrFun hg₁)).trans
    (setQuotDesc_unique R hA f hf g₂ (congrFun hg₂)).symm),
   ⟨⟨setQuotDesc R hA f hf, funext (setQuotDesc_eta R hA f hf)⟩⟩⟩
/-- Equivalence `{ f : X → A // RespectsEquivRel R f } ≃ (SetQuot R → A)` for a set `A`. -/
def setQuotMapEquiv (R : OmegaEquivRel.{v, u} X) (hA : IsHSet A) :
    { f : X → A // RespectsEquivRel R f } ≃ (SetQuot R → A) :=
  ⟨fun wf ↦ setQuotDesc R hA wf.1 wf.2,
   fun g ↦ ⟨g ∘ setQuotEta R, fun _ _ h ↦ congrArg g (setQuotEta_respects R h)⟩,
   fun wf ↦ Subtype.ext (funext (setQuotDesc_eta R hA wf.1 wf.2)),
   fun g ↦ (setQuotDesc_unique R hA (g ∘ setQuotEta R)
     (fun _ _ h ↦ congrArg g (setQuotEta_respects R h)) g fun _ ↦ rfl).symm⟩
/-- Canonical equivalence between Voevodsky's `SetQuot R` and Lean's `Quotient R.toSetoid`. -/
def setQuotEquivQuotient (R : OmegaEquivRel.{v, u} X) : SetQuot R ≃ Quotient R.toSetoid :=
  let hQ : IsHSet (Quotient R.toSetoid) := fun _ _ ↦ ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
  let toQ := setQuotDesc R hQ (Quotient.mk R.toSetoid) fun _ _ h ↦ Quotient.sound h
  let ofQ := Quotient.lift (s := R.toSetoid) (setQuotEta R) fun _ _ h ↦ setQuotEta_respects R h
  ⟨toQ, ofQ, fun q ↦
     let _ : ∀ q', Subsingleton (PLift (ofQ (toQ q') = q')) := fun q' ↦ isHSet_setQuot R _ q'
     (setQuot_induction R (P := fun q' ↦ PLift (ofQ (toQ q') = q'))
       (fun x ↦ ⟨congrArg ofQ (setQuotDesc_eta R hQ (Quotient.mk R.toSetoid)
         (fun _ _ h ↦ Quotient.sound h) x)⟩) q).down,
   Quotient.ind fun x ↦
     setQuotDesc_eta R hQ (Quotient.mk R.toSetoid) (fun _ _ h ↦ Quotient.sound h) x⟩
@[simp] theorem setQuotEquivQuotient_eta (R : OmegaEquivRel.{v, u} X) (x : X) :
    setQuotEquivQuotient R (setQuotEta R x) = Quotient.mk R.toSetoid x :=
  setQuotDesc_eta R (fun _ _ ↦ ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩) (Quotient.mk R.toSetoid)
    (fun _ _ h ↦ Quotient.sound h) x
/-- Constructive `u`-smallness of `SetQuot R` for `X : Type u` from `OmegaResizingData.{v, u}`. -/
def smallTypeData_setQuot_of_omegaResizingData (R : OmegaEquivRel.{v, u} X)
    (hΩ : OmegaResizingData.{v, u}) : SmallTypeData.{u, max u (v + 1)} (SetQuot R) :=
  let ev : (X → hΩ.smallData.1) ≃ Powerset.{v, u} X := .arrowCongr (.refl X) hΩ.smallData.2
  ⟨MapImage (fun x y ↦ hΩ.smallData.2.symm (R.rel x y)),
   ⟨fun ⟨ψ, t⟩ ↦ ⟨ev ψ, truncRecSubsingleton (fun ⟨x, hx⟩ ↦ Trunc.mk
      ⟨x, funext fun y ↦ (hΩ.smallData.2.apply_symm_apply (R.rel x y)).symm.trans
        (congrArg hΩ.smallData.2 (congrFun hx y))⟩) t⟩,
    fun ⟨φ, t⟩ ↦ ⟨ev.symm φ, truncRecSubsingleton (fun ⟨x, hx⟩ ↦ Trunc.mk
      ⟨x, funext fun y ↦ congrArg hΩ.smallData.2.symm (congrFun hx y)⟩) t⟩,
    fun ⟨_, _⟩ ↦ sigma_eq_iff_fst_eq.mpr (ev.symm_apply_apply _),
    fun ⟨_, _⟩ ↦ sigma_eq_iff_fst_eq.mpr (ev.apply_symm_apply _)⟩⟩
/-- Under `OmegaResizing.{v, u}`, `SetQuot R` is `u`-small for `X : Type u` and `v`-valued `R`. -/
theorem small_setQuot_of_omegaResizing (R : OmegaEquivRel.{v, u} X) (hΩ : OmegaResizing.{v, u}) :
    Small.{u} (SetQuot R) := let ⟨s⟩ := nonempty_smallTypeData_iff_small.mpr hΩ
  nonempty_smallTypeData_iff_small.mp ⟨smallTypeData_setQuot_of_omegaResizingData R ⟨s⟩⟩
end SetQuotSec

/-- Equivalence relation `x ≈_P y := (x = y) ∨ P` on `TwoType.{0}` associated to `P : Type v`. -/
def twoOrPropEquivRel.{v} (P : Type v) : OmegaEquivRel.{v, 0} TwoType.{0} where
  rel x y := Omega.ofSubsingleton (TruncOr (ULift.{v, 0} (PLift (x = y))) P)
  refl _ := ⟨Trunc.mk (Sum.inl (ULift.up ⟨rfl⟩))⟩
  symm h := by
    rcases nonempty_truncOr_iff.mp ((Omega.hold_ofSubsingleton _).mp h) with ⟨⟨⟨⟨rfl⟩⟩⟩⟩ | ⟨⟨p⟩⟩
    exacts [⟨Trunc.mk (Sum.inl (ULift.up ⟨rfl⟩))⟩, ⟨Trunc.mk (Sum.inr p)⟩]
  trans h₁ h₂ := by
    rcases nonempty_truncOr_iff.mp ((Omega.hold_ofSubsingleton _).mp h₁) with ⟨⟨⟨⟨rfl⟩⟩⟩⟩ | ⟨⟨p⟩⟩
    exacts [h₂, ⟨Trunc.mk (Sum.inr p)⟩]
theorem isSubsingleton_setQuot_twoOrPropEquivRel_iff.{v} (P : Type v) :
    IsSubsingleton (SetQuot (twoOrPropEquivRel P)) ↔ Nonempty P := by
  refine ⟨fun hsub ↦ ?_, fun ⟨p⟩ q₁ q₂ ↦ ?_⟩
  · have he := (setQuotEta_eq_iff (twoOrPropEquivRel P)).mp
      (hsub (setQuotEta (twoOrPropEquivRel P) twoZero) (setQuotEta (twoOrPropEquivRel P) twoOne))
    rcases nonempty_truncOr_iff.mp ((Omega.hold_ofSubsingleton _).mp he) with ⟨⟨⟨⟨e⟩⟩⟩⟩ | hp
    exacts [False.elim (twoZero_ne_twoOne e), hp]
  · let R := twoOrPropEquivRel P
    let _ : ∀ a, Subsingleton (PLift (a = q₂)) := fun a ↦ isHSet_setQuot R a q₂
    refine (setQuot_induction R (P := fun a ↦ PLift (a = q₂)) (fun x ↦ ?_) q₁).down
    let _ : ∀ b, Subsingleton (PLift (setQuotEta R x = b)) := fun b ↦ isHSet_setQuot R _ b
    exact setQuot_induction R (P := fun b ↦ PLift (setQuotEta R x = b))
      (fun _ ↦ ⟨setQuotEta_respects R ⟨Trunc.mk (Sum.inr p)⟩⟩) q₂
/-- Smallness of `SetQuot R` on `TwoType.{0}` implies `PropositionalResizing.{v, u}`. -/
theorem propositionalResizing_of_small_setQuot_two.{v, u}
    (hSmall : ∀ R : OmegaEquivRel.{v, 0} TwoType.{0}, Small.{u} (SetQuot R)) :
    PropositionalResizing.{v, u} := fun P hP ↦ by
  obtain ⟨Q', e⟩ := nonempty_smallTypeData_iff_small.mpr (hSmall (twoOrPropEquivRel P))
  refine nonempty_smallTypeData_iff_small.mp ⟨⟨IsSubsingletonData Q', ?_⟩⟩
  have hiff : Nonempty (IsSubsingletonData Q') ↔ Nonempty P :=
    ⟨fun ⟨d⟩ ↦ (isSubsingleton_setQuot_twoOrPropEquivRel_iff P).mp
      (isSubsingleton_of_invertibleData (InvertibleData.ofEquiv e.symm) fun a b ↦ (d a b).down),
     fun hp ↦ ⟨fun a b ↦ ⟨e.injective
      ((isSubsingleton_setQuot_twoOrPropEquivRel_iff P).mpr hp (e a) (e b))⟩⟩⟩
  by_cases hp : Nonempty P
  · let p₀ : P := Classical.choice hp
    exact ⟨fun _ ↦ p₀, fun _ ↦ Classical.choice (hiff.mpr ⟨p₀⟩),
      fun _ ↦ Subsingleton.elim _ _, fun _ ↦ hP.elim _ _⟩
  · exact ⟨fun d ↦ False.elim (hp (hiff.mp ⟨d⟩)), fun p ↦ False.elim (hp ⟨p⟩),
      fun d ↦ False.elim (hp (hiff.mp ⟨d⟩)), fun p ↦ False.elim (hp ⟨p⟩)⟩

/-! ## Abstract set quotients, truncations, and set replacement -/

/-- Abstract set quotient of `X` by `R` with carrier in `Type q` and descent into `Type w`. -/
structure AbstractSetQuotient.{v, u, q, w} {X : Type u} (R : OmegaEquivRel.{v, u} X) :
    Type (max u (v + 1) (q + 1) (w + 1)) where
  /-- Carrier type of the set quotient. -/
  carrier : Type q
  /-- Proof that `carrier` is a set (`IsHSet`). -/
  isHSet_carrier : IsHSet carrier
  /-- Universal quotient map `X → carrier`. -/
  eta : X → carrier
  /-- Proof that `eta` respects `R`. -/
  respects : RespectsEquivRel R eta
  /-- Universal descent into any set `A : Type w`. -/
  desc : ∀ {A : Type w}, IsHSet A → ∀ (f : X → A), RespectsEquivRel R f → carrier → A
  /-- Computation rule `desc hA f hf (eta x) = f x`. -/
  desc_eta : ∀ {A : Type w} (hA : IsHSet A) (f : X → A) (hf : RespectsEquivRel R f) (x : X),
    desc hA f hf (eta x) = f x
  /-- Uniqueness of maps `carrier → A` factoring `f` through `eta`. -/
  desc_unique : ∀ {A : Type w} (hA : IsHSet A) (f : X → A) (hf : RespectsEquivRel R f)
    (g : carrier → A), (∀ x : X, g (eta x) = f x) → g = desc hA f hf
/-- Left-unit universe lift equivalence `A ≃ (PUnit.{q + 1} × A)` into `Type (max q z)`. -/
def punitLeftEquiv.{q, z} (A : Type z) : A ≃ (PUnit.{q + 1} × A) :=
  ⟨fun a ↦ (PUnit.unit, a), Prod.snd, fun _ ↦ rfl, fun (PUnit.unit, _) ↦ rfl⟩
section AbstractQuotSec
universe v u q q' q₁ q₂ w z
variable {X : Type u} {R : OmegaEquivRel.{v, u} X}
/-- Concrete instantiation of `AbstractSetQuotient` by `SetQuot R` for every target universe `w`. -/
def setQuotToAbstractSetQuotient (R : OmegaEquivRel.{v, u} X) :
    AbstractSetQuotient.{v, u, max u (v + 1), w} R :=
  ⟨SetQuot R, isHSet_setQuot R, setQuotEta R, setQuotEta_respects R,
   fun hA f hf ↦ setQuotDesc R hA f hf, fun hA f hf ↦ setQuotDesc_eta R hA f hf,
   fun hA f hf ↦ setQuotDesc_unique R hA f hf⟩
/-- Transport an `AbstractSetQuotient` along an equivalence `Y ≃ sq.carrier`. -/
def AbstractSetQuotient.ofEquiv (sq : AbstractSetQuotient.{v, u, q, w} R) {Y : Type q'}
    (e : Y ≃ sq.carrier) : AbstractSetQuotient.{v, u, q', w} R :=
  ⟨Y, isHSet_of_invertibleData (InvertibleData.ofEquiv e) sq.isHSet_carrier,
   fun x ↦ e.symm (sq.eta x), fun _ _ h ↦ congrArg e.symm (sq.respects h),
   fun hA f hf y ↦ sq.desc hA f hf (e y),
   fun hA f hf x ↦ by simp only [Equiv.apply_symm_apply, sq.desc_eta], fun hA f hf g hg ↦
     funext fun y ↦ by
       simpa only [Equiv.symm_apply_apply] using
         congrFun (sq.desc_unique hA f hf (fun q₀ ↦ g (e.symm q₀)) hg) (e y)⟩
/-- Descent from `sq : AbstractSetQuotient.{v, u, q, max q z} R` into any set `A : Type z`. -/
def AbstractSetQuotient.descRight (sq : AbstractSetQuotient.{v, u, q, max q z} R) {A : Type z}
    (hA : IsHSet A) (f : X → A) (hf : RespectsEquivRel R f) (q₀ : sq.carrier) : A :=
  let eA := punitLeftEquiv.{q, z} A
  eA.symm (sq.desc (isHSet_of_invertibleData (InvertibleData.ofEquiv eA.symm) hA)
    (fun x ↦ eA (f x)) (fun _ _ h ↦ congrArg eA (hf h)) q₀)
@[simp] theorem AbstractSetQuotient.descRight_eta (sq : AbstractSetQuotient.{v, u, q, max q z} R)
    {A : Type z} (hA : IsHSet A) (f : X → A) (hf : RespectsEquivRel R f) (x : X) :
    sq.descRight hA f hf (sq.eta x) = f x :=
  congrArg (punitLeftEquiv.{q, z} A).symm (sq.desc_eta _ _ _ x)
/-- Uniqueness of maps `sq.carrier → A` factoring `f` through `sq.eta` for `A : Type z`. -/
theorem AbstractSetQuotient.descRight_unique (sq : AbstractSetQuotient.{v, u, q, max q z} R)
    {A : Type z} (hA : IsHSet A) (f : X → A) (hf : RespectsEquivRel R f) (g : sq.carrier → A)
    (hg : ∀ x : X, g (sq.eta x) = f x) : g = sq.descRight hA f hf := by
  let eA := punitLeftEquiv.{q, z} A
  have hge := sq.desc_unique (isHSet_of_invertibleData (InvertibleData.ofEquiv eA.symm) hA)
    (fun x ↦ eA (f x)) (fun _ _ h ↦ congrArg eA (hf h)) (fun q₀ ↦ eA (g q₀))
    (fun x ↦ congrArg eA (hg x))
  exact funext fun q₀ ↦ congrArg eA.symm (congrFun hge q₀)
/-- Uniqueness of endomaps `g : sq.carrier → sq.carrier` satisfying `g ∘ sq.eta = sq.eta`. -/
theorem AbstractSetQuotient.end_eq_id (sq : AbstractSetQuotient.{v, u, q, max q z} R)
    (g : sq.carrier → sq.carrier) (hg : ∀ x : X, g (sq.eta x) = sq.eta x) : g = id := by
  let eQ := univLiftEquiv.{q, z} sq.carrier
  have hQ' := isHSet_of_invertibleData (InvertibleData.ofEquiv eQ.symm) sq.isHSet_carrier
  have hf' : RespectsEquivRel R (fun x ↦ eQ (sq.eta x)) := fun _ _ h ↦ congrArg eQ (sq.respects h)
  have h1 := sq.desc_unique hQ' _ hf' (fun q₀ ↦ eQ (g q₀)) (fun x ↦ congrArg eQ (hg x))
  have h2 := sq.desc_unique hQ' _ hf' eQ (fun _ ↦ rfl)
  exact funext fun q₀ ↦ eQ.injective (congrFun (h1.trans h2.symm) q₀)
/-- Any two abstract set quotients of `X` by `R` are canonically equivalent under `eta`. -/
def AbstractSetQuotient.equiv (sq₁ : AbstractSetQuotient.{v, u, q₁, max q₁ q₂} R)
    (sq₂ : AbstractSetQuotient.{v, u, q₂, max q₂ q₁} R) : sq₁.carrier ≃ sq₂.carrier :=
  let f₁₂ := sq₁.descRight sq₂.isHSet_carrier sq₂.eta sq₂.respects
  let f₂₁ := sq₂.descRight sq₁.isHSet_carrier sq₁.eta sq₁.respects
  ⟨f₁₂, f₂₁, fun a ↦ congrFun (sq₁.end_eq_id (fun y ↦ f₂₁ (f₁₂ y)) fun x ↦ by simp [f₁₂, f₂₁]) a,
   fun b ↦ congrFun (sq₂.end_eq_id (fun y ↦ f₁₂ (f₂₁ y)) fun x ↦ by simp [f₁₂, f₂₁]) b⟩
/-- Set quotient induction on `AbstractSetQuotient`, proved without `Trunc` via `Sigma.fst`. -/
def AbstractSetQuotient.induction (sq : AbstractSetQuotient.{v, u, q, max q w} R)
    {P : sq.carrier → Type w} [∀ q₀, Subsingleton (P q₀)] (ρ : ∀ x : X, P (sq.eta x))
    (q₀ : sq.carrier) : P q₀ :=
  have hS : IsHSet (Σ y : sq.carrier, P y) := isHSet_sigma sq.isHSet_carrier
    fun _ ↦ isHSet_of_isSubsingleton (isSubsingleton_iff.mpr inferInstance)
  let f : X → Σ y : sq.carrier, P y := fun x ↦ ⟨sq.eta x, ρ x⟩
  have hf : RespectsEquivRel R f := fun _ _ h ↦ sigma_eq_iff_fst_eq.mpr (sq.respects h)
  let fBar := sq.desc hS f hf
  have hsec := sq.end_eq_id (fun y ↦ (fBar y).1) fun x ↦ congrArg Sigma.fst (sq.desc_eta hS f hf x)
  transport P (congrFun hsec q₀) (fBar q₀).2
/-- Every abstract set quotient is effective (`sq.eta x = sq.eta y ↔ (R.rel x y).Hold`). -/
theorem AbstractSetQuotient.effective (sq : AbstractSetQuotient.{v, u, q, max q (max u (v + 1))} R)
    {x y : X} : sq.eta x = sq.eta y ↔ (R.rel x y).Hold := by
  refine ⟨fun h ↦ (setQuotEta_eq_iff R).mp ?_, fun h ↦ sq.respects h⟩
  let φ := sq.descRight (isHSet_setQuot R) (setQuotEta R) (setQuotEta_respects R)
  exact (sq.descRight_eta (isHSet_setQuot R) (setQuotEta R) (setQuotEta_respects R) x).symm.trans
    ((congrArg φ h).trans
      (sq.descRight_eta (isHSet_setQuot R) (setQuotEta R) (setQuotEta_respects R) y))
end AbstractQuotSec

/-- The all-true `Omega.{0}`-valued equivalence relation identifying all elements of `X`. -/
def allTrueEquivRel.{u} (X : Type u) : OmegaEquivRel.{0, u} X :=
  ⟨fun _ _ ↦ ⊤, fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
/-- The set quotient of `X` by `allTrueEquivRel X` is a subsingleton. -/
theorem subsingleton_of_abstractSetQuotient_allTrue.{u, q, w} {X : Type u}
    (sq : AbstractSetQuotient.{0, u, q, max q w} (allTrueEquivRel X)) : Subsingleton sq.carrier :=
  ⟨fun q₁ q₂ ↦ by
    let _ : ∀ a : sq.carrier, Subsingleton (ULift.{max q w, 0} (PLift (a = q₂))) := fun a ↦
      have := sq.isHSet_carrier a q₂; inferInstance
    refine (sq.induction (P := fun a ↦ ULift.{max q w, 0} (PLift (a = q₂)))
      (fun x ↦ ?_) q₁).down.down
    let _ : ∀ b : sq.carrier, Subsingleton (ULift.{max q w, 0} (PLift (sq.eta x = b))) := fun b ↦
      have := sq.isHSet_carrier (sq.eta x) b; inferInstance
    exact sq.induction (P := fun b ↦ ULift.{max q w, 0} (PLift (sq.eta x = b)))
      (fun _ ↦ ⟨⟨sq.respects trivial⟩⟩) q₂⟩
/-- Quotienting `X` by `allTrueEquivRel X` yields a propositional truncation into all `Type w`. -/
theorem setQuotients_give_propositionalTruncations.{u, q, w} {X : Type u}
    (sq : AbstractSetQuotient.{0, u, q, max q w} (allTrueEquivRel X)) :
    IsSubsingleton sq.carrier ∧ ∀ (P : Type w) [Subsingleton P] (f : X → P),
      ∃! fBar : sq.carrier → P, fBar ∘ sq.eta = f :=
  ⟨isSubsingleton_iff.mpr (subsingleton_of_abstractSetQuotient_allTrue sq), fun P hP f ↦
    let hPset : IsHSet P := isHSet_of_isSubsingleton (isSubsingleton_iff.mpr hP)
    let hf : RespectsEquivRel (allTrueEquivRel X) f := fun _ _ _ ↦ hP.elim _ _
    ⟨sq.descRight hPset f hf, funext (sq.descRight_eta hPset f hf),
      fun g hg ↦ sq.descRight_unique hPset f hf g (congrFun hg)⟩⟩
/-- Constructive local `(max u v)`-smallness of `Powerset.{v, u} X`. -/
def locallySmallData_powerset.{v, u} (X : Type u) :
    LocallySmallData.{max u v, max u (v + 1)} (Powerset.{v, u} X) :=
  fun φ ψ ↦ ⟨∀ x : X, (φ x).El ≃ (ψ x).El,
    ((Equiv.piCongrRight fun x ↦ (omegaEqEquivElEquiv (φ x) (ψ x)).symm).trans
      (funEqEquivHomotopy φ ψ).symm).trans Equiv.plift.symm⟩
/-- `Powerset.{v, u} X` is locally `(max u v)`-small (`IsLocallySmallEq`). -/
instance instIsLocallySmallEqPowerset.{v, u} (X : Type u) :
    IsLocallySmallEq.{max u v, max u (v + 1)} (Powerset.{v, u} X) :=
  nonempty_locallySmallData_iff.mp ⟨locallySmallData_powerset X⟩
/-- Set replacement principle for maps from `u`-small types into locally `v`-small sets. -/
def SetReplacementPrinciple.{u, v, x, y} : Prop :=
  ∀ (X : Type x) (Y : Type y), IsHSet Y → [IsLocallySmallEq.{v, y} Y] →
    ∀ (f : X → Y), Small.{u} X → Small.{max u v} (MapImage f)
/-- Existence of small set quotients in `Type (max u v)` for `X : Type u` and `v`-valued `R`. -/
def HasSmallSetQuotients.{v, u, w} : Prop :=
  ∀ (X : Type u) (R : OmegaEquivRel.{v, u} X), Nonempty (AbstractSetQuotient.{v, u, max u v, w} R)
/-- Set replacement implies the existence of small set quotients. -/
theorem hasSmallSetQuotients_of_setReplacement.{v, u, w}
    (hsr : SetReplacementPrinciple.{u, max u v, u, max u (v + 1)}) :
    HasSmallSetQuotients.{v, u, w} := fun X R ↦ by
  obtain ⟨⟨_, eQ⟩⟩ := nonempty_smallTypeData_iff_small.mpr
    (hsr X (Powerset.{v, u} X) isHSet_powerset R.rel
      (nonempty_smallTypeData_iff_small.mp ⟨⟨X, Equiv.refl X⟩⟩))
  exact ⟨(setQuotToAbstractSetQuotient.{v, u, w} R).ofEquiv eQ⟩
/-- Kernel equivalence relation on `sX.1 : Type u` induced by `f : X → Y` and `lsY`. -/
def kernelEquivRelOfLocallySmall.{u, v, x, y} {X : Type x} {Y : Type y}
    (lsY : LocallySmallData.{v, y} Y) (f : X → Y) (sX : SmallTypeData.{u, x} X) :
    OmegaEquivRel.{v, u} sX.1 :=
  ⟨fun x₁ x₂ ↦ Omega.ofSubsingleton (lsY (f (sX.2 x₁)) (f (sX.2 x₂))).1,
   fun _ ↦ ⟨(lsY _ _).2.symm ⟨rfl⟩⟩, fun h ↦ let ⟨u₀⟩ := (Omega.hold_ofSubsingleton _).mp h
     ⟨(lsY _ _).2.symm ⟨((lsY _ _).2 u₀).down.symm⟩⟩,
   fun h₁ h₂ ↦ let ⟨u₁⟩ := (Omega.hold_ofSubsingleton _).mp h₁
     let ⟨u₂⟩ := (Omega.hold_ofSubsingleton _).mp h₂
     ⟨(lsY _ _).2.symm ⟨((lsY _ _).2 u₁).down.trans ((lsY _ _).2 u₂).down⟩⟩⟩
/-- Constructive equivalence `MapImage f ≃ sq.carrier` built via `factorThroughTrunc`. -/
def mapImageEquivOfAbstractSetQuotient.{u, v, x, y} {X : Type x} {Y : Type y} (hY : IsHSet Y)
    (lsY : LocallySmallData.{v, y} Y) (f : X → Y) (sX : SmallTypeData.{u, x} X)
    (sq : AbstractSetQuotient.{v, u, max u v, max (max u v) (max x y)}
      (kernelEquivRelOfLocallySmall lsY f sX)) : MapImage f ≃ sq.carrier := by
  have hImg : IsHSet (MapImage f) := isHSet_of_isLeftCancellable
    (isEmbeddingMap_iff_injective.mp (isEmbeddingMap_mapImage_fst f)) hY
  let g : sX.1 → MapImage f := fun x' ↦ corestriction f (sX.2 x')
  have hg : RespectsEquivRel (kernelEquivRelOfLocallySmall lsY f sX) g := fun _ _ h ↦
    let ⟨u₀⟩ := (Omega.hold_ofSubsingleton _).mp h; sigma_eq_iff_fst_eq.mpr (((lsY _ _).2 u₀).down)
  let φ := sq.descRight hImg g hg; let ψ : MapImage f → sq.carrier := fun ⟨y, t⟩ ↦
    factorThroughTrunc (fun w : Fiber f y ↦ sq.eta (sX.2.symm w.1))
      (fun ⟨_, hx₁⟩ ⟨_, hx₂⟩ ↦ sq.respects ⟨(lsY _ _).2.symm
        ⟨by rw [sX.2.apply_symm_apply, sX.2.apply_symm_apply, hx₁, hx₂]⟩⟩) t
  refine ⟨ψ, φ, fun ⟨y, t⟩ ↦ ?_, fun q ↦ ?_⟩
  · let _ : Subsingleton (PLift (φ (ψ ⟨y, t⟩) = ⟨y, t⟩)) := hImg _ _
    exact (truncRecSubsingleton (Q := PLift (φ (ψ ⟨y, t⟩) = ⟨y, t⟩)) (fun ⟨x₀, hx₀⟩ ↦ ⟨by
      cases Subsingleton.elim t (Trunc.mk ⟨x₀, hx₀⟩)
      have hψ : ψ ⟨y, Trunc.mk ⟨x₀, hx₀⟩⟩ = sq.eta (sX.2.symm x₀) := rfl
      exact (congrArg φ hψ).trans ((sq.descRight_eta hImg g hg (sX.2.symm x₀)).trans
        (sigma_eq_iff_fst_eq.mpr ((congrArg f (sX.2.apply_symm_apply x₀)).trans hx₀)))⟩) t).down
  · let _ : ∀ q', Subsingleton (ULift.{max x y, 0} (PLift (ψ (φ q') = q'))) :=
      fun _ ↦ ⟨fun ⟨p₁⟩ ⟨p₂⟩ ↦ congrArg ULift.up ((sq.isHSet_carrier _ _).elim p₁ p₂)⟩
    exact (sq.induction (P := fun q' ↦ ULift.{max x y, 0} (PLift (ψ (φ q') = q')))
      (fun x' ↦ ULift.up ⟨(congrArg ψ (sq.descRight_eta hImg g hg x')).trans
        (congrArg sq.eta (sX.2.symm_apply_apply x'))⟩) q).down.down
/-- Existence of small set quotients implies the set replacement principle. -/
theorem setReplacement_of_hasSmallSetQuotients.{u, v, x, y}
    (hsq : HasSmallSetQuotients.{v, u, max (max u v) (max x y)}) :
    SetReplacementPrinciple.{u, v, x, y} := fun X Y hY _ f hX ↦ by
  obtain ⟨sX⟩ := nonempty_smallTypeData_iff_small.mpr hX
  obtain ⟨lsY⟩ := nonempty_locallySmallData_iff.mpr (inferInstance : IsLocallySmallEq.{v, y} Y)
  obtain ⟨sq⟩ := hsq sX.1 (kernelEquivRelOfLocallySmall lsY f sX)
  exact nonempty_smallTypeData_iff_small.mp
    ⟨⟨sq.carrier, (mapImageEquivOfAbstractSetQuotient hY lsY f sX sq).symm⟩⟩
/-- Logical equivalence between set replacement and small set quotients across universes `u, v`. -/
theorem setReplacement_iff_hasSmallSetQuotients.{u, v} :
    SetReplacementPrinciple.{u, max u v, u, max u (max u v + 1)} ↔
      HasSmallSetQuotients.{max u v, u, max u (max u v + 1)} :=
  ⟨hasSmallSetQuotients_of_setReplacement.{max u v, u, max u (max u v + 1)},
   setReplacement_of_hasSmallSetQuotients.{u, max u v, u, max u (max u v + 1)}⟩
/-- Unconditional proof of `SetReplacementPrinciple` in Lean 4 via `Quotient`. -/
theorem setReplacementPrinciple_holds.{u, v, x, y} : SetReplacementPrinciple.{u, v, x, y} :=
  setReplacement_of_hasSmallSetQuotients fun _ R ↦
    ⟨(setQuotToAbstractSetQuotient R).ofEquiv (Equiv.ulift.trans (setQuotEquivQuotient R).symm)⟩

/-! ## `W`-types, indexed `W`-types, `DWType` bridges, and `Π`-compactness -/

/-- Branching arity family `TwoType.{u} → Type u` for encoding `ℕ` as a `W`-type. -/
def natWArity.{u} : TwoType.{u} → Type u | .inl _ => PEmpty.{u + 1} | .inr _ => PUnit.{u + 1}
/-- Forward encoding `ℕ → WType natWArity.{u}`. -/
def natToWType.{u} : ℕ → WType natWArity.{u}
  | 0 => WType.mk twoZero PEmpty.elim | n + 1 => WType.mk twoOne fun _ ↦ natToWType n
/-- Inverse decoding `WType natWArity.{u} → ℕ`. -/
def wTypeToNat.{u} : WType natWArity.{u} → ℕ
  | .mk (.inl _) _ => 0 | .mk (.inr _) f => wTypeToNat (f PUnit.unit) + 1
/-- Equivalence between `ℕ` and its `W`-type encoding `WType natWArity.{u}`. -/
def natEquivWType.{u} : ℕ ≃ WType natWArity.{u} := ⟨natToWType, wTypeToNat,
  fun n ↦ by induction n with | zero => rfl | succ _ ih => exact congrArg _ ih, fun w ↦ by
    induction w with | mk a _ ih =>
      rcases a with ⟨⟩ | ⟨⟩
      exacts [congrArg (WType.mk twoZero) (funext fun x ↦ PEmpty.elim x),
        congrArg (WType.mk twoOne) (funext fun ⟨⟩ ↦ ih PUnit.unit)]⟩
/-- Branching arity family `TwoType.{u} → Type u` for encoding PCF types (`SimpleType`). -/
def pcfTypeWArity.{u} : TwoType.{u} → Type u | .inl _ => PEmpty.{u + 1} | .inr _ => TwoType.{u}
/-- Forward encoding `SimpleType → WType pcfTypeWArity.{u}`. -/
def simpleTypeToWType.{u} : SimpleType → WType pcfTypeWArity.{u}
  | .base => WType.mk twoZero PEmpty.elim
  | .arrow σ τ => WType.mk twoOne fun
      | .inl _ => simpleTypeToWType σ | .inr _ => simpleTypeToWType τ
/-- Inverse decoding `WType pcfTypeWArity.{u} → SimpleType`. -/
def wTypeToSimpleType.{u} : WType pcfTypeWArity.{u} → SimpleType
  | .mk (.inl _) _ => .base
  | .mk (.inr _) f => .arrow (wTypeToSimpleType (f twoZero)) (wTypeToSimpleType (f twoOne))
/-- Equivalence between PCF types (`SimpleType`) and `WType pcfTypeWArity.{u}`. -/
def simpleTypeEquivWType.{u} : SimpleType ≃ WType pcfTypeWArity.{u} := ⟨simpleTypeToWType,
  wTypeToSimpleType,
  fun σ ↦ by induction σ with | base => rfl | arrow _ _ ihσ ihτ => exact congrArg₂ _ ihσ ihτ,
  fun w ↦ by
    induction w with | mk a _ ih =>
      rcases a with ⟨⟩ | ⟨⟩
      exacts [congrArg (WType.mk twoZero) (funext fun x ↦ PEmpty.elim x),
        congrArg (WType.mk twoOne) (funext fun | .inl ⟨⟩ => ih twoZero | .inr ⟨⟩ => ih twoOne)]⟩
/-- Indexed `W`-type `W_{s, t}` over `I : Type u` with source `s` and target `t`. -/
inductive IndexedWType.{u, v, w} {I : Type u} {A : Type v} {B : A → Type w}
    (s : (Σ a : A, B a) → I) (t : A → I) : I → Type (max u v w)
  /-- Indexed tree constructor `isup(a, f) : IndexedWType s t (t a)`. -/
  | isup (a : A) (f : ∀ b : B a, IndexedWType s t (s ⟨a, b⟩)) : IndexedWType s t (t a)
section IndexedW
universe u v w z
variable {I : Type u} {A : Type v} {B : A → Type w} {s : (Σ a : A, B a) → I} {t : A → I}
/-- Dependent eliminator for `IndexedWType s t`. -/
def IndexedWType.elim (Y : ∀ i : I, IndexedWType s t i → Type z)
    (step : ∀ (a : A) (f : ∀ b : B a, IndexedWType s t (s ⟨a, b⟩)),
      (∀ b : B a, Y (s ⟨a, b⟩) (f b)) → Y (t a) (IndexedWType.isup a f)) :
    ∀ {i : I} (w : IndexedWType s t i), Y i w
  | _, .isup a f => step a f fun b ↦ IndexedWType.elim Y step (f b)
@[simp] theorem IndexedWType.elim_isup (Y : ∀ i : I, IndexedWType s t i → Type z)
    (step : ∀ (a : A) (f : ∀ b : B a, IndexedWType s t (s ⟨a, b⟩)),
      (∀ b : B a, Y (s ⟨a, b⟩) (f b)) → Y (t a) (IndexedWType.isup a f))
    (a : A) (f : ∀ b : B a, IndexedWType s t (s ⟨a, b⟩)) :
    IndexedWType.elim Y step (IndexedWType.isup a f) =
      step a f (fun b ↦ IndexedWType.elim Y step (f b)) := rfl
/-- Forward conversion from `IndexedWType s t i` to `DWType` over `Fiber t`. -/
def indexedWTypeToDWType : ∀ {i : I}, IndexedWType s t i →
    DWType (Fiber t) (fun _ p ↦ B p.1) (fun _ p b ↦ s ⟨p.1, b⟩) i
  | _, .isup a f => DWType.mk (t a) ⟨a, rfl⟩ fun b ↦ indexedWTypeToDWType (f b)
/-- Backward conversion from `DWType` over `Fiber t` to `IndexedWType s t i`. -/
def dwTypeToIndexedWType :
    ∀ {i : I}, DWType (Fiber t) (fun _ p ↦ B p.1) (fun _ p b ↦ s ⟨p.1, b⟩) i → IndexedWType s t i
  | _, .mk _ ⟨a, ha⟩ f =>
    transport (IndexedWType s t) ha (IndexedWType.isup a fun b ↦ dwTypeToIndexedWType (f b))
/-- Canonical equivalence between `IndexedWType s t i` and `DWType` indexed by `Fiber t`. -/
def indexedWTypeEquivDWType (s : (Σ a : A, B a) → I) (t : A → I) (i : I) :
    IndexedWType s t i ≃ DWType (Fiber t) (fun _ p ↦ B p.1) (fun _ p b ↦ s ⟨p.1, b⟩) i :=
  ⟨indexedWTypeToDWType, dwTypeToIndexedWType,
   fun u ↦ by induction u with | isup a _ ih => exact congrArg (IndexedWType.isup a) (funext ih),
   fun v ↦ by
     induction v with | mk _ p _ ih =>
       obtain ⟨a, rfl⟩ := p
       exact congrArg (DWType.mk (d := fun j (q : Fiber t j) b ↦ s ⟨q.1, b⟩) (t a) ⟨a, rfl⟩)
         (funext ih)⟩
end IndexedW

/-- Canonical equivalence between Petersson–Synek `DWType A' B' d i` and `IndexedWType`. -/
def dwTypeEquivIndexedWType.{u, v, w} {I : Type u} (A' : I → Type v) (B' : ∀ i, A' i → Type w)
    (d : ∀ i a, B' i a → I) (i : I) : DWType A' B' d i ≃
      IndexedWType (B := fun w : Σ j, A' j ↦ B' w.1 w.2) (fun w ↦ d w.1.1 w.1.2 w.2) Sigma.fst i :=
  let F := IndexedWType (B := fun w : Σ j, A' j ↦ B' w.1 w.2) (fun w ↦ d w.1.1 w.1.2 w.2) Sigma.fst
  ⟨DWType.elim (fun j _ ↦ F j) fun j a _ ih ↦ IndexedWType.isup (t := Sigma.fst) ⟨j, a⟩ ih,
   IndexedWType.elim (fun j _ ↦ DWType A' B' d j) fun ⟨j, a⟩ _ ih ↦ DWType.mk j a ih,
   fun u ↦ by induction u with | mk j a _ ih => exact congrArg (DWType.mk j a) (funext ih),
   fun v ↦ by
     induction v with | isup w _ ih =>
       obtain ⟨j, a⟩ := w; exact congrArg (IndexedWType.isup (t := Sigma.fst) ⟨j, a⟩) (funext ih)⟩
/-- Forward conversion from `WType β` to an `IndexedWType` over `PUnit`. -/
def wTypeToIndexedPUnit.{u, v} {α : Type u} {β : α → Type v} :
    WType β → IndexedWType (I := PUnit.{1}) (A := α) (B := β)
      (fun _ ↦ PUnit.unit) (fun _ ↦ PUnit.unit) PUnit.unit
  | .mk a f => IndexedWType.isup a fun b ↦ wTypeToIndexedPUnit (f b)
/-- Every non-indexed `WType β` is equivalent to an `IndexedWType` over `PUnit`. -/
def wTypeEquivIndexedWTypePUnit.{u, v} {α : Type u} (β : α → Type v) :
    WType β ≃ IndexedWType (I := PUnit.{1}) (A := α) (B := β)
      (fun _ ↦ PUnit.unit) (fun _ ↦ PUnit.unit) PUnit.unit :=
  let F := IndexedWType (I := PUnit.{1}) (A := α) (B := β) (fun _ ↦ PUnit.unit) (fun _ ↦ PUnit.unit)
  ⟨wTypeToIndexedPUnit, IndexedWType.elim (fun _ _ ↦ WType β) (fun a _ ih ↦ WType.mk a ih),
   fun w ↦ by induction w with | mk a _ ih => exact congrArg (WType.mk a) (funext ih), fun w ↦ by
     have h : ∀ {u₀ : PUnit.{1}} (w' : F u₀),
         wTypeToIndexedPUnit (IndexedWType.elim (fun _ _ ↦ WType β) (fun a _ ih ↦ WType.mk a ih) w')
           = transport F (Subsingleton.elim u₀ PUnit.unit) w' := fun w' ↦ by
       induction w' with | isup a _ ih => exact congrArg (IndexedWType.isup a) (funext ih)
     exact h w⟩
/-- Equivalence between `WType β` and `Σ u₀, IndexedWType ... u₀` via `DWType.equivWType`. -/
def wTypeEquivSigmaIndexedWTypePUnit.{u} {α : Type u} (β : α → Type u) :
    WType β ≃ Σ u₀ : PUnit.{u + 1},
      IndexedWType (I := PUnit.{u + 1}) (A := Σ _ : PUnit.{u + 1}, α) (B := fun p ↦ β p.2)
        (fun _ ↦ PUnit.unit) Sigma.fst u₀ := (DWType.equivWType β).symm.trans
  ((dwTypeEquivIndexedWType (I := PUnit.{u + 1}) (fun _ ↦ α) (fun _ a ↦ β a)
    (fun _ _ _ ↦ PUnit.unit) PUnit.unit).trans
    ⟨fun w ↦ ⟨PUnit.unit, w⟩, fun ⟨PUnit.unit, w⟩ ↦ w, fun _ ↦ rfl, fun ⟨PUnit.unit, _⟩ ↦ rfl⟩)
/-- Minimal PCF term family `T : SimpleType → Type` with `zero`, `succ`, and typed application. -/
inductive BasicPCFTerm : SimpleType → Type
  /-- Ground zero constant of type `base`. -/
  | zero : BasicPCFTerm .base
  /-- Successor constant of type `arrow base base`. -/
  | succ : BasicPCFTerm (.arrow .base .base)
  /-- Typed function application. -/
  | app {σ τ : SimpleType} : BasicPCFTerm (.arrow σ τ) → BasicPCFTerm σ → BasicPCFTerm τ
/-- Constructor label type `TwoType.{0} ⊕ (SimpleType × SimpleType)` for `BasicPCFTerm`. -/
abbrev BasicPCFCtor : Type := TwoType.{0} ⊕ (SimpleType × SimpleType)
/-- Constructor arity family for `BasicPCFTerm` (`0` for constants, `TwoType.{0}` for `app`). -/
def basicPCFArity : BasicPCFCtor → Type | .inl _ => PEmpty.{1} | .inr _ => TwoType.{0}
/-- Target sort map `BasicPCFCtor → SimpleType` for `BasicPCFTerm`. -/
def basicPCFTarget : BasicPCFCtor → SimpleType
  | .inl (.inl _) => .base | .inl (.inr _) => .arrow .base .base | .inr (_, τ) => τ
/-- Source sort map `(Σ a : BasicPCFCtor, basicPCFArity a) → SimpleType` for `BasicPCFTerm`. -/
def basicPCFSource : (Σ a : BasicPCFCtor, basicPCFArity a) → SimpleType
  | ⟨.inl _, b⟩ => PEmpty.elim b
  | ⟨.inr (σ, τ), .inl _⟩ => .arrow σ τ | ⟨.inr (σ, _), .inr _⟩ => σ
/-- Indexed `W`-type encoding of `BasicPCFTerm` over `SimpleType`. -/
abbrev BasicPCFWType : SimpleType → Type := IndexedWType basicPCFSource basicPCFTarget
/-- Forward encoding `BasicPCFTerm σ → BasicPCFWType σ`. -/
def basicPCFTermToW : ∀ {σ : SimpleType}, BasicPCFTerm σ → BasicPCFWType σ
  | _, .zero => IndexedWType.isup (Sum.inl twoZero) fun b ↦ PEmpty.elim b
  | _, .succ => IndexedWType.isup (Sum.inl twoOne) fun b ↦ PEmpty.elim b
  | _, .app (σ := σ) (τ := τ) s t => IndexedWType.isup (Sum.inr (σ, τ)) fun
      | Sum.inl _ => basicPCFTermToW s | Sum.inr _ => basicPCFTermToW t
/-- Inverse decoding `BasicPCFWType σ → BasicPCFTerm σ`. -/
def basicPCFWToTerm : ∀ {σ : SimpleType}, BasicPCFWType σ → BasicPCFTerm σ
  | _, .isup (.inl (.inl _)) _ => .zero | _, .isup (.inl (.inr _)) _ => .succ
  | _, .isup (.inr (_, _)) f => .app (basicPCFWToTerm (f twoZero)) (basicPCFWToTerm (f twoOne))
/-- Equivalence `BasicPCFTerm σ ≃ BasicPCFWType σ` for every `σ : SimpleType`. -/
def basicPCFTermEquivWType (σ : SimpleType) : BasicPCFTerm σ ≃ BasicPCFWType σ :=
  ⟨basicPCFTermToW, basicPCFWToTerm, fun t ↦ by induction t with
    | zero => rfl | succ => rfl | app _ _ ih₁ ih₂ => exact congrArg₂ BasicPCFTerm.app ih₁ ih₂,
   fun w ↦ by
     have h : ∀ {τ} (w' : BasicPCFWType τ), basicPCFTermToW (basicPCFWToTerm w') = w' := fun w' ↦ by
       induction w' with | isup a _ ih =>
         rcases a with (⟨⟨⟩⟩ | ⟨⟨⟩⟩) | ⟨σ₁, τ₁⟩
         · exact congrArg (IndexedWType.isup (Sum.inl twoZero)) (funext fun x ↦ PEmpty.elim x)
         · exact congrArg (IndexedWType.isup (Sum.inl twoOne)) (funext fun x ↦ PEmpty.elim x)
         · exact congrArg (IndexedWType.isup (s := basicPCFSource) (t := basicPCFTarget)
             (Sum.inr (σ₁, τ₁))) (funext fun | Sum.inl ⟨⟩ => ih twoZero | Sum.inr ⟨⟩ => ih twoOne)
     exact h w⟩
/-- `Π`-compactness of `X : Type u` relative to families valued in `Type v`. -/
def IsPiCompact.{v, u} (X : Type u) : Type (max u (v + 1)) :=
  ∀ (Y : X → Type v), (∀ x : X, DecidableType (Y x)) → DecidableType (∀ x : X, Y x)
/-- Constructive `Decidable`-based `Π`-compactness for `Prop`-valued predicates on `X`. -/
def IsPiCompactDecidable.{u} (X : Type u) : Type u :=
  ∀ (P : X → Prop) [DecidablePred P], Decidable (∀ x : X, P x)
/-- Every `IsPiCompact.{0, u} X` type satisfies `IsPiCompactDecidable X`. -/
def isPiCompactDecidable_of_isPiCompact.{u} {X : Type u} (hX : IsPiCompact.{0, u} X) :
    IsPiCompactDecidable X := fun P hP ↦ match hX (fun x ↦ PLift (P x)) fun x ↦ match hP x with
      | isTrue hp => .inl ⟨hp⟩ | isFalse hnp => .inr fun ⟨hp⟩ ↦ False.elim (hnp hp) with
  | .inl f => isTrue fun x ↦ (f x).down | .inr nf => isFalse fun h ↦ PEmpty.elim (nf fun x ↦ ⟨h x⟩)
/-- Every `Fintype` satisfies `IsPiCompactDecidable`. -/
def isPiCompactDecidable_of_fintype.{u} (X : Type u) [Fintype X] : IsPiCompactDecidable X :=
  fun _ _ ↦ Fintype.decidableForallFintype
/-- The empty type `PEmpty` is vacuously `Π`-compact. -/
def isPiCompact_pempty.{v, u} : IsPiCompact.{v, u} PEmpty.{u + 1} :=
  fun _ _ ↦ .inl fun x ↦ PEmpty.elim x
/-- The unit type `PUnit` is `Π`-compact. -/
def isPiCompact_punit.{v, u} : IsPiCompact.{v, u} PUnit.{u + 1} := fun _ d ↦ match d PUnit.unit with
  | .inl y₀ => .inl fun _ ↦ y₀ | .inr ny₀ => .inr fun f ↦ ny₀ (f PUnit.unit)
/-- Binary products of decidable types are decidable. -/
def decidableType_prod.{u, v} {X : Type u} {Y : Type v} :
    DecidableType X → DecidableType Y → DecidableType (X × Y)
  | .inl x, .inl y => .inl (x, y) | .inr nx, _ => .inr fun p ↦ nx p.1
  | _, .inr ny => .inr fun p ↦ ny p.2
/-- Closure of `Π`-compact types under binary coproducts `X ⊕ Y`. -/
def isPiCompact_sum.{w, u, v} {X : Type u} {Y : Type v} (hX : IsPiCompact.{w, u} X)
    (hY : IsPiCompact.{w, v} Y) : IsPiCompact.{w, max u v} (X ⊕ Y) := fun F d ↦
  decidableType_of_maps
    (fun (p : (∀ x : X, F (.inl x)) × (∀ y : Y, F (.inr y))) ↦
      fun | .inl x => p.1 x | .inr y => p.2 y) (fun f ↦ (fun x ↦ f (.inl x), fun y ↦ f (.inr y)))
    (decidableType_prod (hX (fun x ↦ F (.inl x)) fun x ↦ d (.inl x))
      (hY (fun y ↦ F (.inr y)) fun y ↦ d (.inr y)))
/-- `TwoType.{u}` is `Π`-compact. -/
def isPiCompact_twoType.{v, u} : IsPiCompact.{v, u} TwoType.{u} :=
  isPiCompact_sum isPiCompact_punit isPiCompact_punit
/-- Every finite standard type `Fin n` is `Π`-compact. -/
def isPiCompact_fin.{v} : ∀ n : ℕ, IsPiCompact.{v, 0} (Fin n)
  | 0 => fun _ _ ↦ .inl fun i ↦ Fin.elim0 i
  | n + 1 => fun F d ↦ decidableType_of_maps
      (fun (p : F 0 × ∀ i : Fin n, F i.succ) ↦ Fin.cases p.1 p.2) (fun f ↦ (f 0, fun i ↦ f i.succ))
      (decidableType_prod (d 0) (isPiCompact_fin n (fun i ↦ F i.succ) fun i ↦ d i.succ))

/-! ## Hugunin's decidable equality theorem -/

/-- When `X` is a set (`IsHSet X`), `Sigma.mk x : Y x → Σ a : X, Y a` is left-cancellable. -/
theorem sigma_mk_right_injective_of_isHSet.{u, v} {X : Type u} {Y : X → Type v} (hX : IsHSet X)
    (x : X) : IsLeftCancellable (@Sigma.mk X Y x) := fun _ _ e ↦
  let ⟨e₁, e₂⟩ := sigmaEqEquiv ⟨x, _⟩ ⟨x, _⟩ e
  (ap (fun p ↦ transport Y p _) (congrArg PLift.down ((hX x x).elim ⟨e₁⟩ ⟨rfl⟩))).symm.trans e₂
/-- If `I` is a set and `A` has decidable equality, every `Fiber t i` has decidable equality. -/
def hasDecidableEqType_fiber_of_isHSet.{u, v} {I : Type u} {A : Type v} (t : A → I) (hI : IsHSet I)
    (hA : HasDecidableEqType A) (i : I) : HasDecidableEqType (Fiber t i) :=
  fun ⟨a, p⟩ ⟨a', p'⟩ ↦ match hA a a' with
    | .inl ⟨e⟩ => .inl ⟨(fiberEquivSigma t i).injective
        ((sigmaEqEquiv (fiberEquivSigma t i ⟨a, p⟩) (fiberEquivSigma t i ⟨a', p'⟩)).symm
          ⟨e, (hI (t a') i).elim (transport (fun x ↦ PLift (t x = i)) e ⟨p⟩) ⟨p'⟩⟩)⟩
    | .inr hne => .inr fun ⟨heq⟩ ↦ hne ⟨congrArg Subtype.val heq⟩

section Hugunin
universe u v w z
variable {I : Type u} {A : Type v} {B : A → Type w} {s : (Σ a : A, B a) → I} {t : A → I}
/-- Immediate subtree decomposition `sub_i` of an `IndexedWType s t i` tree. -/
def IndexedWType.subtrees : ∀ {i : I}, IndexedWType s t i →
    Σ p : Fiber t i, ∀ b : B p.1, IndexedWType s t (s ⟨p.1, b⟩) | _, .isup a f => ⟨⟨a, rfl⟩, f⟩
@[simp] theorem IndexedWType.subtrees_isup (a : A) (f : ∀ b : B a, IndexedWType s t (s ⟨a, b⟩)) :
    (IndexedWType.isup (s := s) (t := t) a f).subtrees = ⟨⟨a, rfl⟩, f⟩ := rfl
/-- When every `Fiber t i` has decidable equality, `IndexedWType.isup a` is injective in `f`. -/
theorem IndexedWType.isup_right_injective (hfib : ∀ i : I, HasDecidableEqType (Fiber t i)) (a : A)
    {f g : ∀ b : B a, IndexedWType s t (s ⟨a, b⟩)}
    (h : IndexedWType.isup (s := s) (t := t) a f = IndexedWType.isup a g) : f = g :=
  sigma_mk_right_injective_of_isHSet
    (Y := fun p : Fiber t (t a) ↦ ∀ b : B p.1, IndexedWType s t (s ⟨p.1, b⟩))
    (hedberg_theorem (hfib (t a))) ⟨a, rfl⟩ (ap IndexedWType.subtrees h)
/-- Root constructor fiber projection `tofib_i : IndexedWType s t i → Fiber t i`. -/
def IndexedWType.toFib : ∀ {i : I}, IndexedWType s t i → Fiber t i | _, .isup a _ => ⟨a, rfl⟩
@[simp] theorem IndexedWType.toFib_isup (a : A) (f : ∀ b : B a, IndexedWType s t (s ⟨a, b⟩)) :
    (IndexedWType.isup (s := s) (t := t) a f).toFib = ⟨a, rfl⟩ := rfl
/-- Interaction of `IndexedWType.toFib` with `transport` along `p : i = j`. -/
theorem IndexedWType.toFib_transport {i j : I} (p : i = j) (w : IndexedWType s t i) :
    (transport (IndexedWType s t) p w).toFib = ⟨w.toFib.1, w.toFib.2.trans p⟩ := by
  cases p; exact Subtype.ext rfl
/-- Hugunin's transport-generalized decidability lemma for `IndexedWType s t`. -/
def IndexedWType.decidableTransportEq (hB : ∀ a : A, IsPiCompact.{z, w} (B a))
    (hfib : ∀ i : I, HasDecidableEqType (Fiber t i)) :
    ∀ {i : I} (u : IndexedWType s t i) {j : I} (p : i = j) (v : IndexedWType s t j),
      DecidableType (PLift (transport (IndexedWType s t) p u = v)) := fun u ↦ IndexedWType.elim
  (fun i u' ↦ ∀ {j : I} (p : i = j) (v : IndexedWType s t j),
    DecidableType (PLift (transport (IndexedWType s t) p u' = v))) (fun a f ih _ p v ↦ by
    cases v with | isup a' f' =>
      rcases hfib (t a') ⟨a', rfl⟩ ⟨a, p⟩ with ⟨⟨heq⟩⟩ | hne
      · obtain ⟨e₁, e₂⟩ := sigmaEqEquiv (fiberEquivSigma t (t a') ⟨a', rfl⟩)
          (fiberEquivSigma t (t a') ⟨a, p⟩) (congrArg (fiberEquivSigma t (t a')) heq)
        change a' = a at e₁; cases e₁
        have ρ : (rfl : t a = t a) = p := congrArg PLift.down e₂; cases ρ
        rcases decidableType_of_maps (fun g b ↦ (g b).down) (fun g b ↦ ULift.up (g b))
            (hB a (fun b ↦ ULift.{z, 0} (PLift (f b = f' b))) fun b ↦
              decidableType_of_maps ULift.up ULift.down (ih b rfl (f' b))) with hfg | hnfg
        · exact .inl ⟨congrArg (IndexedWType.isup a) (funext fun b ↦ (hfg b).down)⟩
        · exact .inr fun ⟨e⟩ ↦
            hnfg fun b ↦ ⟨congrFun (IndexedWType.isup_right_injective hfib a e) b⟩
      · refine .inr fun ⟨e⟩ ↦ hne ⟨((IndexedWType.toFib_transport p
          (IndexedWType.isup a f)).symm.trans (ap IndexedWType.toFib e)).symm.trans
            (Subtype.ext rfl)⟩) u
/-- Hugunin's theorem: `IndexedWType s t i` has decidable equality from `hB` and `hfib`. -/
def IndexedWType.hasDecidableEqType (hB : ∀ a : A, IsPiCompact.{z, w} (B a))
    (hfib : ∀ i : I, HasDecidableEqType (Fiber t i)) (i : I) :
    HasDecidableEqType (IndexedWType s t i) :=
  fun u v ↦ IndexedWType.decidableTransportEq hB hfib u rfl v
/-- `DecidableEq` wrapper for Hugunin's theorem on `IndexedWType s t i`. -/
def IndexedWType.decidableEq (hB : ∀ a : A, IsPiCompact.{z, w} (B a))
    (hfib : ∀ i : I, HasDecidableEqType (Fiber t i)) (i : I) : DecidableEq (IndexedWType s t i) :=
  hasDecidableEqTypeEquivDecidableEq _ (IndexedWType.hasDecidableEqType hB hfib i)
/-- Decidable equality for `IndexedWType s t i` from `IsHSet I`, `HasDecidableEqType A`, `hB`. -/
def IndexedWType.hasDecidableEqType_of_isHSet (hI : IsHSet I) (hA : HasDecidableEqType A)
    (hB : ∀ a : A, IsPiCompact.{z, w} (B a)) (i : I) : HasDecidableEqType (IndexedWType s t i) :=
  IndexedWType.hasDecidableEqType hB (hasDecidableEqType_fiber_of_isHSet t hI hA) i
end Hugunin
/-- Transfer `HasDecidableEqType` across an equivalence `X ≃ Y`. -/
def hasDecidableEqType_of_equiv.{u, v} {X : Type u} {Y : Type v} (e : X ≃ Y)
    (hY : HasDecidableEqType Y) : HasDecidableEqType X :=
  fun x₁ x₂ ↦ decidableType_of_maps (fun p ↦ ⟨e.injective p.down⟩) (fun p ↦ ⟨congrArg e p.down⟩)
    (hY (e x₁) (e x₂))
section DWDecEq
universe u v w z
variable {I : Type u} {A' : I → Type v} {B' : ∀ i, A' i → Type w} {d : ∀ i a, B' i a → I}
/-- Decidable equality (`HasDecidableEqType`) for Petersson–Synek `DWType A' B' d i`. -/
def hasDecidableEqType_dwType (hA : ∀ i, HasDecidableEqType (A' i))
    (hB : ∀ i a, IsPiCompact.{z, w} (B' i a)) (i : I) : HasDecidableEqType (DWType A' B' d i) :=
  hasDecidableEqType_of_equiv (dwTypeEquivIndexedWType A' B' d i)
    (IndexedWType.hasDecidableEqType (fun w ↦ hB w.1 w.2)
      (fun j ↦ hasDecidableEqType_of_equiv (fiberSigmaFstEquiv j) (hA j)) i)
/-- `DecidableEq` wrapper for Petersson–Synek `DWType A' B' d i`. -/
def decidableEq_dwType (hA : ∀ i, HasDecidableEqType (A' i))
    (hB : ∀ i a, IsPiCompact.{z, w} (B' i a)) (i : I) : DecidableEq (DWType A' B' d i) :=
  hasDecidableEqTypeEquivDecidableEq _ (hasDecidableEqType_dwType hA hB i)
end DWDecEq
/-- Non-indexed `WType β` has decidable equality from `HasDecidableEqType α` and `Π`-compact `β`. -/
def hasDecidableEqType_wType.{u, v, z} {α : Type u} {β : α → Type v} (hα : HasDecidableEqType α)
    (hβ : ∀ a : α, IsPiCompact.{z, v} (β a)) : HasDecidableEqType (WType β) :=
  hasDecidableEqType_of_equiv (wTypeEquivIndexedWTypePUnit β)
    (IndexedWType.hasDecidableEqType_of_isHSet
      (isHSet_of_isSubsingleton (isSubsingleton_iff.mpr inferInstance)) hα hβ PUnit.unit)
/-- `DecidableEq` wrapper for `WType β` from `HasDecidableEqType α` and `Π`-compact `β`. -/
def decidableEq_wType.{u, v, z} {α : Type u} {β : α → Type v} (hα : HasDecidableEqType α)
    (hβ : ∀ a : α, IsPiCompact.{z, v} (β a)) : DecidableEq (WType β) :=
  hasDecidableEqTypeEquivDecidableEq _ (hasDecidableEqType_wType hα hβ)
/-- Binary products preserve `HasDecidableEqType`. -/
def hasDecidableEqType_prod.{u, v} {X : Type u} {Y : Type v} (hX : HasDecidableEqType X)
    (hY : HasDecidableEqType Y) : HasDecidableEqType (X × Y) :=
  fun p₁ p₂ ↦ decidableType_of_maps (fun (⟨e₁⟩, ⟨e₂⟩) ↦ ⟨Prod.ext e₁ e₂⟩)
    (fun ⟨e⟩ ↦ (⟨congrArg Prod.fst e⟩, ⟨congrArg Prod.snd e⟩))
    (decidableType_prod (hX p₁.1 p₂.1) (hY p₁.2 p₂.2))
/-- Binary coproducts preserve `HasDecidableEqType`. -/
def hasDecidableEqType_sum.{u, v} {X : Type u} {Y : Type v} (hX : HasDecidableEqType X)
    (hY : HasDecidableEqType Y) : HasDecidableEqType (X ⊕ Y)
  | .inl x₁, .inl x₂ => decidableType_of_maps (fun ⟨e⟩ ↦ ⟨congrArg Sum.inl e⟩)
      (fun ⟨e⟩ ↦ ⟨Sum.inl.inj e⟩) (hX x₁ x₂)
  | .inl _, .inr _ | .inr _, .inl _ => .inr fun ⟨e⟩ ↦ nomatch e
  | .inr y₁, .inr y₂ => decidableType_of_maps (fun ⟨e⟩ ↦ ⟨congrArg Sum.inr e⟩)
      (fun ⟨e⟩ ↦ ⟨Sum.inr.inj e⟩) (hY y₁ y₂)
/-- `TwoType.{u}` has decidable equality. -/
def hasDecidableEqType_twoType.{u} : HasDecidableEqType TwoType.{u} :=
  hasDecidableEqType_sum hasDecidableEqType_punit hasDecidableEqType_punit
/-- PCF types (`SimpleType`) have decidable equality via `simpleTypeEquivWType` and `WType`. -/
def hasDecidableEqType_simpleType : HasDecidableEqType SimpleType :=
  hasDecidableEqType_of_equiv simpleTypeEquivWType.{0}
    (hasDecidableEqType_wType.{0, 0, 0} hasDecidableEqType_twoType
      fun | .inl _ => isPiCompact_pempty | .inr _ => isPiCompact_twoType)
/-- The PCF term family `BasicPCFTerm σ` has decidable equality for every `σ : SimpleType`. -/
def hasDecidableEqType_basicPCFTerm (σ : SimpleType) : HasDecidableEqType (BasicPCFTerm σ) :=
  hasDecidableEqType_of_equiv (basicPCFTermEquivWType σ)
    (IndexedWType.hasDecidableEqType_of_isHSet.{0, 0, 0, 0}
      (hedberg_theorem hasDecidableEqType_simpleType)
      (hasDecidableEqType_sum hasDecidableEqType_twoType
        (hasDecidableEqType_prod hasDecidableEqType_simpleType hasDecidableEqType_simpleType))
      (fun | .inl _ => isPiCompact_pempty | .inr _ => isPiCompact_twoType) σ)
/-- `DecidableEq` witness on `BasicPCFTerm σ` for every `σ : SimpleType`. -/
def decidableEq_basicPCFTerm (σ : SimpleType) : DecidableEq (BasicPCFTerm σ) :=
  hasDecidableEqTypeEquivDecidableEq _ (hasDecidableEqType_basicPCFTerm σ)

end Papers.arxiv_2301_12405
