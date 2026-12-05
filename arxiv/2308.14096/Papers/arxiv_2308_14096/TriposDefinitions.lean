module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, Marcus Briet, "Arrow
   algebras", arXiv:2308.14096 (v5), https://arxiv.org/abs/2308.14096v5. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# PreHeyting Algebras, Set-Based Triposes, and Geometric Morphisms (`arXiv:2308.14096v5`)

Foundational categorical-logic structures for Benno van den Berg and Marcus Briet,
*"Arrow algebras"* (`arXiv:2308.14096v5`), verified under standard Lean axioms.

- `PreorderedSet`, `PreorderHom`, `PreorderEquiv`, and `Antisymmetrization` bridges.
- `PreHeytingAlgebra`, `PreHeytingHom`, `posetReflection`, `ofPosetReflection`, `ofHeytingAlgebra`.
- `IsTypePullback`, `isTypePullback_iff_isPullback`.
- `SetTripos`, `SetTripos.beckChevalleyExists_iff_beckChevalleyForall`, `propSetTripos`.
- `IndexedPreorder`, `IndexedPreorderNatTrans`, `IndexedPreorderEquiv`,
  `TriposGeometricMorphism`, `TriposInclusion`.

Source correspondence (`arrow_algebra_revised.tex`, `v5`):
`{preHeytingalg}`, `{tripos}`, `{BCforexistential}`, `{geometricmorphism}`, `{inclusionoftriposes}`.
-/

public section
namespace Papers.arxiv_2308_14096
open CategoryTheory
universe v v₁ v₂ v₃ u

/-! ### Preordered sets, monotone morphisms, and preorder equivalences -/

/-- A set equipped with a preorder relation. -/
structure PreorderedSet : Type (v + 1) where
  /-- Underlying carrier type. -/ carrier : Type v
  /-- Preorder relation on `carrier`. -/ preorder : Preorder carrier

namespace PreorderedSet
/-- Construct a `PreorderedSet` from a type equipped with a `Preorder` instance. -/
@[expose] def of (α : Type v) [Preorder α] : PreorderedSet.{v} := ⟨α, ‹_›⟩
variable (P : PreorderedSet.{v})
/-- The preorder relation `x ≤ y` on a `PreorderedSet`. -/
def le (x y : P.carrier) : Prop := P.preorder.le x y
theorem le_def (x y : P.carrier) : P.le x y = P.preorder.le x y := by rfl
@[simp, grind =] theorem of_le_iff {α : Type v} [Preorder α] {x y : α} :
    (PreorderedSet.of α).le x y ↔ x ≤ y := by rfl
@[refl] theorem le_refl (x : P.carrier) : P.le x x := P.preorder.le_refl x
theorem le_trans {x y z : P.carrier} (hxy : P.le x y) (hyz : P.le y z) : P.le x z :=
  P.preorder.le_trans x y z hxy hyz
/-- Mutual inequality `x ≤ y ∧ y ≤ x` on a `PreorderedSet`. -/
def equiv (x y : P.carrier) : Prop := P.le x y ∧ P.le y x
theorem equiv_def (x y : P.carrier) : P.equiv x y = (P.le x y ∧ P.le y x) := by rfl
@[simp, grind =] theorem equiv_iff {x y : P.carrier} :
    P.equiv x y ↔ P.le x y ∧ P.le y x := by rfl
theorem equiv_iff_antisymmRel {x y : P.carrier} : P.equiv x y ↔ AntisymmRel P.le x y := by rfl
@[refl] theorem equiv_refl (x : P.carrier) : P.equiv x x := ⟨P.le_refl x, P.le_refl x⟩
@[symm] theorem equiv_symm {x y : P.carrier} (h : P.equiv x y) : P.equiv y x := ⟨h.2, h.1⟩
theorem equiv_trans {x y z : P.carrier} (hxy : P.equiv x y) (hyz : P.equiv y z) : P.equiv x z :=
  ⟨P.le_trans hxy.1 hyz.1, P.le_trans hyz.2 hxy.2⟩
/-- `P.le` is a preorder relation in the sense of `IsPreorder`. -/
instance instIsPreorderLe : IsPreorder P.carrier P.le where
  refl := P.le_refl; trans _ _ _ := P.le_trans
/-- Canonical `PartialOrder` on the poset reflection `Antisymmetrization P.carrier P.le`. -/
instance instPartialOrderAntisymmetrization :
    PartialOrder (Antisymmetrization P.carrier P.le) where
  le := Quotient.lift₂ P.le fun _ _ _ _ h₁ h₂ ↦ propext
    ⟨fun h ↦ P.le_trans h₁.2 (P.le_trans h h₂.1), fun h ↦ P.le_trans h₁.1 (P.le_trans h h₂.2)⟩
  lt := Quotient.lift₂ (fun a b ↦ P.le a b ∧ ¬P.le b a) fun _ _ _ _ h₁ h₂ ↦ propext
    ⟨fun h ↦ ⟨P.le_trans h₁.2 (P.le_trans h.1 h₂.1),
      fun h' ↦ h.2 (P.le_trans h₂.1 (P.le_trans h' h₁.2))⟩,
     fun h ↦ ⟨P.le_trans h₁.1 (P.le_trans h.1 h₂.2),
      fun h' ↦ h.2 (P.le_trans h₂.2 (P.le_trans h' h₁.1))⟩⟩
  le_refl := Quotient.ind P.le_refl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ P.le_trans
  lt_iff_le_not_ge := Quotient.ind₂ fun _ _ ↦ Iff.rfl
  le_antisymm := Quotient.ind₂ fun _ _ h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩
@[simp, grind =] theorem toAntisymmetrization_le_iff {x y : P.carrier} :
    toAntisymmetrization P.le x ≤ toAntisymmetrization P.le y ↔ P.le x y := by rfl
theorem toAntisymmetrization_eq_iff {x y : P.carrier} :
    toAntisymmetrization P.le x = toAntisymmetrization P.le y ↔ P.equiv x y :=
  toAntisymmetrization_eq P.le x y
end PreorderedSet

/-- A monotone map between two `PreorderedSet`s. -/
structure PreorderHom (P : PreorderedSet.{v₁}) (Q : PreorderedSet.{v₂}) :
    Type (max v₁ v₂) where
  /-- Underlying function. -/ toFun : P.carrier → Q.carrier
  /-- Monotonicity with respect to `PreorderedSet.le`. -/
  monotone' : ∀ ⦃x y : P.carrier⦄, P.le x y → Q.le (toFun x) (toFun y)

namespace PreorderHom
variable {P : PreorderedSet.{v₁}} {Q : PreorderedSet.{v₂}} {R : PreorderedSet.{v₃}}
instance : FunLike (PreorderHom P Q) P.carrier Q.carrier where
  coe := PreorderHom.toFun; coe_injective f g h := by cases f; cases g; congr
@[ext] theorem ext {f g : PreorderHom P Q} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
@[simp, grind =] theorem coe_mk (f : P.carrier → Q.carrier)
    (hf : ∀ ⦃x y⦄, P.le x y → Q.le (f x) (f y)) (x : P.carrier) :
    (⟨f, hf⟩ : PreorderHom P Q) x = f x := by rfl
theorem monotone (f : PreorderHom P Q) {x y : P.carrier} (h : P.le x y) : Q.le (f x) (f y) :=
  f.monotone' h
theorem map_equiv (f : PreorderHom P Q) {x y : P.carrier} (h : P.equiv x y) :
    Q.equiv (f x) (f y) := ⟨f.monotone h.1, f.monotone h.2⟩
/-- Identity monotone map on a `PreorderedSet`. -/
def id (P : PreorderedSet.{v}) : PreorderHom P P := ⟨fun x ↦ x, fun _ _ h ↦ h⟩
@[simp, grind =] theorem id_apply (P : PreorderedSet.{v}) (x : P.carrier) :
    PreorderHom.id P x = x := by rfl
/-- Composition of monotone maps between `PreorderedSet`s. -/
def comp (g : PreorderHom Q R) (f : PreorderHom P Q) : PreorderHom P R :=
  ⟨fun x ↦ g (f x), fun _ _ h ↦ g.monotone (f.monotone h)⟩
@[simp, grind =] theorem comp_apply (g : PreorderHom Q R) (f : PreorderHom P Q) (x : P.carrier) :
    (g.comp f) x = g (f x) := by rfl
/-- A `PreorderHom` is full and faithful when it reflects `le`. -/
def IsFullFaithful (f : PreorderHom P Q) : Prop := ∀ ⦃x y⦄, Q.le (f x) (f y) → P.le x y
@[simp, grind =] theorem isFullFaithful_iff (f : PreorderHom P Q) :
    f.IsFullFaithful ↔ ∀ ⦃x y⦄, Q.le (f x) (f y) → P.le x y := by rfl
/-- A `PreorderHom` is essentially surjective when every target is equivalent to an image. -/
def IsEssSurj (f : PreorderHom P Q) : Prop := ∀ y, ∃ x, Q.equiv (f x) y
@[simp, grind =] theorem isEssSurj_iff (f : PreorderHom P Q) :
    f.IsEssSurj ↔ ∀ y, ∃ x, Q.equiv (f x) y := by rfl
/-- Induced `OrderHom` on poset reflections `Antisymmetrization`. -/
def antisymmetrization (f : PreorderHom P Q) :
    Antisymmetrization P.carrier P.le →o Antisymmetrization Q.carrier Q.le :=
  ⟨Quotient.map' f fun _ _ h ↦ f.map_equiv h, Quotient.ind₂ fun _ _ h ↦ f.monotone h⟩
@[simp, grind =] theorem antisymmetrization_apply_mk (f : PreorderHom P Q) (x : P.carrier) :
    f.antisymmetrization (toAntisymmetrization P.le x) = toAntisymmetrization Q.le (f x) := by rfl
end PreorderHom

/-- Equivalence of `PreorderedSet`s up to `PreorderedSet.equiv`. -/
structure PreorderEquiv (P : PreorderedSet.{v₁}) (Q : PreorderedSet.{v₂}) :
    Type (max v₁ v₂) where
  /-- Forward monotone map. -/ toHom : PreorderHom P Q
  /-- Backward monotone map. -/ invHom : PreorderHom Q P
  /-- Left inverse up to `P.equiv`. -/ left_inv : ∀ x : P.carrier, P.equiv (invHom (toHom x)) x
  /-- Right inverse up to `Q.equiv`. -/ right_inv : ∀ y : Q.carrier, Q.equiv (toHom (invHom y)) y

namespace PreorderEquiv
variable {P : PreorderedSet.{v₁}} {Q : PreorderedSet.{v₂}} {R : PreorderedSet.{v₃}}
/-- Reflexive preorder equivalence. -/
def refl (P : PreorderedSet.{v}) : PreorderEquiv P P :=
  ⟨PreorderHom.id P, PreorderHom.id P, P.equiv_refl, P.equiv_refl⟩
/-- Symmetric preorder equivalence. -/
def symm (e : PreorderEquiv P Q) : PreorderEquiv Q P := ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩
/-- Transitive composition of preorder equivalences. -/
def trans (e₁ : PreorderEquiv P Q) (e₂ : PreorderEquiv Q R) : PreorderEquiv P R :=
  ⟨e₂.toHom.comp e₁.toHom, e₁.invHom.comp e₂.invHom,
   fun x ↦ P.equiv_trans (e₁.invHom.map_equiv (e₂.left_inv (e₁.toHom x))) (e₁.left_inv x),
   fun z ↦ R.equiv_trans (e₂.toHom.map_equiv (e₁.right_inv (e₂.invHom z))) (e₂.right_inv z)⟩
theorem toHom_isFullFaithful (e : PreorderEquiv P Q) : e.toHom.IsFullFaithful := fun x y h ↦
  P.le_trans (e.left_inv x).2 (P.le_trans (e.invHom.monotone h) (e.left_inv y).1)
theorem toHom_isEssSurj (e : PreorderEquiv P Q) : e.toHom.IsEssSurj :=
  fun y ↦ ⟨e.invHom y, e.right_inv y⟩
/-- Canonical `OrderIso` on poset reflections induced by a `PreorderEquiv`. -/
def toOrderIso (e : PreorderEquiv P Q) :
    Antisymmetrization P.carrier P.le ≃o Antisymmetrization Q.carrier Q.le :=
  ⟨⟨e.toHom.antisymmetrization, e.invHom.antisymmetrization,
    Quotient.ind fun x ↦ (P.toAntisymmetrization_eq_iff).mpr (e.left_inv x),
    Quotient.ind fun y ↦ (Q.toAntisymmetrization_eq_iff).mpr (e.right_inv y)⟩,
   @fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦
     ⟨fun h ↦ e.toHom_isFullFaithful h, e.toHom.monotone⟩⟩
@[simp, grind =] theorem toOrderIso_apply_mk (e : PreorderEquiv P Q) (x : P.carrier) :
    e.toOrderIso (toAntisymmetrization P.le x) = toAntisymmetrization Q.le (e.toHom x) := by rfl
/-- Construct a `PreorderEquiv` from an `OrderIso` between poset reflections. -/
noncomputable def ofOrderIso
    (e : Antisymmetrization P.carrier P.le ≃o Antisymmetrization Q.carrier Q.le) :
    PreorderEquiv P Q where
  toHom := ⟨fun x ↦ ofAntisymmetrization Q.le (e (toAntisymmetrization P.le x)), fun _ _ h ↦
    (Q.toAntisymmetrization_le_iff).mp (by
      simp only [toAntisymmetrization_ofAntisymmetrization]
      exact e.map_rel_iff.mpr ((P.toAntisymmetrization_le_iff).mpr h))⟩
  invHom := ⟨fun y ↦ ofAntisymmetrization P.le (e.symm (toAntisymmetrization Q.le y)),
    fun _ _ h ↦ (P.toAntisymmetrization_le_iff).mp (by
      simp only [toAntisymmetrization_ofAntisymmetrization]
      exact e.symm.map_rel_iff.mpr ((Q.toAntisymmetrization_le_iff).mpr h))⟩
  left_inv x := (P.toAntisymmetrization_eq_iff).mp (by
    simp only [PreorderHom.coe_mk, toAntisymmetrization_ofAntisymmetrization, e.symm_apply_apply])
  right_inv y := (Q.toAntisymmetrization_eq_iff).mp (by
    simp only [PreorderHom.coe_mk, toAntisymmetrization_ofAntisymmetrization, e.apply_symm_apply])
/-- Construct a `PreorderEquiv` from a full, faithful, essentially surjective `PreorderHom`. -/
noncomputable def ofFullFaithfulEssSurj (f : PreorderHom P Q) (hff : f.IsFullFaithful)
    (hess : f.IsEssSurj) : PreorderEquiv P Q :=
  ⟨f, ⟨fun y ↦ (hess y).choose, fun _ _ hy ↦
    hff (Q.le_trans (hess _).choose_spec.1 (Q.le_trans hy (hess _).choose_spec.2))⟩,
   fun x ↦ ⟨hff (hess (f x)).choose_spec.1, hff (hess (f x)).choose_spec.2⟩,
   fun y ↦ (hess y).choose_spec⟩
/-- Existence of a `PreorderEquiv` is equivalent to an `OrderIso` of poset reflections. -/
theorem nonempty_iff_nonempty_orderIso :
    Nonempty (PreorderEquiv P Q) ↔
      Nonempty (Antisymmetrization P.carrier P.le ≃o Antisymmetrization Q.carrier Q.le) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toOrderIso⟩, fun ⟨e⟩ ↦ ⟨ofOrderIso e⟩⟩
/-- Existence of a `PreorderEquiv` iff there is a full, faithful, ess. surjective monotone map. -/
theorem nonempty_iff_exists_fullFaithful_essSurj :
    Nonempty (PreorderEquiv P Q) ↔ ∃ f : PreorderHom P Q, f.IsFullFaithful ∧ f.IsEssSurj :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toHom, e.toHom_isFullFaithful, e.toHom_isEssSurj⟩,
    fun ⟨f, hff, hess⟩ ↦ ⟨ofFullFaithfulEssSurj f hff hess⟩⟩
end PreorderEquiv

/-! ### PreHeyting algebras -/

/-- A preHeyting algebra: a preorder with finite products, finite coproducts, and exponentials
satisfying the Heyting adjunction. -/
structure PreHeytingAlgebra extends PreorderedSet.{v} where
  /-- Top element `⊤`. -/ top : carrier
  /-- Bottom element `⊥`. -/ bot : carrier
  /-- Binary meet `⊓`. -/ inf : carrier → carrier → carrier
  /-- Binary join `⊔`. -/ sup : carrier → carrier → carrier
  /-- Heyting implication `⇨`. -/ himp : carrier → carrier → carrier
  /-- Universal property of `top`. -/ le_top' : ∀ a, preorder.le a top
  /-- Universal property of `bot`. -/ bot_le' : ∀ a, preorder.le bot a
  /-- Left projection of `inf`. -/ inf_le_left' : ∀ a b, preorder.le (inf a b) a
  /-- Right projection of `inf`. -/ inf_le_right' : ∀ a b, preorder.le (inf a b) b
  /-- Universal property of `inf`. -/
  le_inf' : ∀ a b c, preorder.le a b → preorder.le a c → preorder.le a (inf b c)
  /-- Left injection of `sup`. -/ le_sup_left' : ∀ a b, preorder.le a (sup a b)
  /-- Right injection of `sup`. -/ le_sup_right' : ∀ a b, preorder.le b (sup a b)
  /-- Universal property of `sup`. -/
  sup_le' : ∀ a b c, preorder.le a c → preorder.le b c → preorder.le (sup a b) c
  /-- Heyting residuation `a ≤ b ⇨ c ↔ a ⊓ b ≤ c`. -/
  le_himp_iff' : ∀ a b c, preorder.le a (himp b c) ↔ preorder.le (inf a b) c

namespace PreHeytingAlgebra
section API
variable (H : PreHeytingAlgebra.{v})
@[simp] theorem le_top (a : H.carrier) : H.le a H.top := H.le_top' a
@[simp] theorem bot_le (a : H.carrier) : H.le H.bot a := H.bot_le' a
theorem inf_le_left (a b : H.carrier) : H.le (H.inf a b) a := H.inf_le_left' a b
theorem inf_le_right (a b : H.carrier) : H.le (H.inf a b) b := H.inf_le_right' a b
theorem le_inf {a b c : H.carrier} (hab : H.le a b) (hac : H.le a c) :
    H.le a (H.inf b c) := H.le_inf' a b c hab hac
@[simp, grind =] theorem le_inf_iff {a b c : H.carrier} :
    H.le a (H.inf b c) ↔ H.le a b ∧ H.le a c :=
  ⟨fun h ↦ ⟨H.le_trans h (H.inf_le_left b c), H.le_trans h (H.inf_le_right b c)⟩,
    fun h ↦ H.le_inf h.1 h.2⟩
theorem le_sup_left (a b : H.carrier) : H.le a (H.sup a b) := H.le_sup_left' a b
theorem le_sup_right (a b : H.carrier) : H.le b (H.sup a b) := H.le_sup_right' a b
theorem sup_le {a b c : H.carrier} (hac : H.le a c) (hbc : H.le b c) :
    H.le (H.sup a b) c := H.sup_le' a b c hac hbc
@[simp, grind =] theorem sup_le_iff {a b c : H.carrier} :
    H.le (H.sup a b) c ↔ H.le a c ∧ H.le b c :=
  ⟨fun h ↦ ⟨H.le_trans (H.le_sup_left a b) h, H.le_trans (H.le_sup_right a b) h⟩,
    fun h ↦ H.sup_le h.1 h.2⟩
@[simp, grind =] theorem le_himp_iff (a b c : H.carrier) :
    H.le a (H.himp b c) ↔ H.le (H.inf a b) c := H.le_himp_iff' a b c
theorem himp_inf_le (a b : H.carrier) : H.le (H.inf (H.himp a b) a) b :=
  (H.le_himp_iff (H.himp a b) a b).mp (H.le_refl _)
theorem inf_congr_equiv {a₁ a₂ b₁ b₂ : H.carrier} (ha : H.equiv a₁ a₂) (hb : H.equiv b₁ b₂) :
    H.equiv (H.inf a₁ b₁) (H.inf a₂ b₂) :=
  ⟨H.le_inf (H.le_trans (H.inf_le_left _ _) ha.1) (H.le_trans (H.inf_le_right _ _) hb.1),
    H.le_inf (H.le_trans (H.inf_le_left _ _) ha.2) (H.le_trans (H.inf_le_right _ _) hb.2)⟩
theorem sup_congr_equiv {a₁ a₂ b₁ b₂ : H.carrier} (ha : H.equiv a₁ a₂) (hb : H.equiv b₁ b₂) :
    H.equiv (H.sup a₁ b₁) (H.sup a₂ b₂) :=
  ⟨H.sup_le (H.le_trans ha.1 (H.le_sup_left _ _)) (H.le_trans hb.1 (H.le_sup_right _ _)),
    H.sup_le (H.le_trans ha.2 (H.le_sup_left _ _)) (H.le_trans hb.2 (H.le_sup_right _ _))⟩
theorem himp_congr_equiv {a₁ a₂ b₁ b₂ : H.carrier} (ha : H.equiv a₁ a₂) (hb : H.equiv b₁ b₂) :
    H.equiv (H.himp a₁ b₁) (H.himp a₂ b₂) := by
  constructor <;> rw [H.le_himp_iff]
  · exact H.le_trans (H.le_inf (H.inf_le_left _ _) (H.le_trans (H.inf_le_right _ _) ha.2))
      (H.le_trans (H.himp_inf_le a₁ b₁) hb.1)
  · exact H.le_trans (H.le_inf (H.inf_le_left _ _) (H.le_trans (H.inf_le_right _ _) ha.1))
      (H.le_trans (H.himp_inf_le a₂ b₂) hb.2)
end API

/-- Poset reflection `Antisymmetrization H.carrier H.le` as a Mathlib `HeytingAlgebra`. -/
@[instance_reducible] def posetReflection (H : PreHeytingAlgebra.{v}) :
    HeytingAlgebra (Antisymmetrization H.carrier H.le) where
  __ := H.toPreorderedSet.instPartialOrderAntisymmetrization
  top := toAntisymmetrization H.le H.top; bot := toAntisymmetrization H.le H.bot
  sup := Quotient.lift₂ (fun a b ↦ toAntisymmetrization H.le (H.sup a b))
    fun _ _ _ _ ha hb ↦ Quotient.sound (H.sup_congr_equiv ha hb)
  inf := Quotient.lift₂ (fun a b ↦ toAntisymmetrization H.le (H.inf a b))
    fun _ _ _ _ ha hb ↦ Quotient.sound (H.inf_congr_equiv ha hb)
  himp := Quotient.lift₂ (fun a b ↦ toAntisymmetrization H.le (H.himp a b))
    fun _ _ _ _ ha hb ↦ Quotient.sound (H.himp_congr_equiv ha hb)
  compl := Quotient.lift (fun a ↦ toAntisymmetrization H.le (H.himp a H.bot))
    fun _ _ ha ↦ Quotient.sound (H.himp_congr_equiv ha (H.equiv_refl _))
  le_top := Quotient.ind H.le_top; bot_le := Quotient.ind H.bot_le
  le_sup_left := Quotient.ind₂ H.le_sup_left; le_sup_right := Quotient.ind₂ H.le_sup_right
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ H.sup_le
  inf_le_left := Quotient.ind₂ H.inf_le_left; inf_le_right := Quotient.ind₂ H.inf_le_right
  le_inf a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ H.le_inf
  le_himp_iff a b c := Quotient.inductionOn₃ a b c H.le_himp_iff
  himp_bot := Quotient.ind fun _ ↦ rfl

theorem posetReflection_top (H : PreHeytingAlgebra.{v}) :
    @Top.top _ H.posetReflection.toTop = toAntisymmetrization H.le H.top := by rfl
theorem posetReflection_bot (H : PreHeytingAlgebra.{v}) :
    @Bot.bot _ H.posetReflection.toBot = toAntisymmetrization H.le H.bot := by rfl
theorem posetReflection_sup (H : PreHeytingAlgebra.{v}) (a b : H.carrier) :
    @Max.max _ H.posetReflection.toMax (toAntisymmetrization H.le a)
      (toAntisymmetrization H.le b) = toAntisymmetrization H.le (H.sup a b) := by rfl
theorem posetReflection_inf (H : PreHeytingAlgebra.{v}) (a b : H.carrier) :
    @Min.min _ H.posetReflection.toMin (toAntisymmetrization H.le a)
      (toAntisymmetrization H.le b) = toAntisymmetrization H.le (H.inf a b) := by rfl
theorem posetReflection_himp (H : PreHeytingAlgebra.{v}) (a b : H.carrier) :
    @HImp.himp _ H.posetReflection.toHImp (toAntisymmetrization H.le a)
      (toAntisymmetrization H.le b) = toAntisymmetrization H.le (H.himp a b) := by rfl

private theorem ofPR_l {P : PreorderedSet.{v}}
    (H : HeytingAlgebra (Antisymmetrization P.carrier P.le))
    (hle : ∀ x y : P.carrier,
      @LE.le _ H.toLE (toAntisymmetrization P.le x) (toAntisymmetrization P.le y) ↔ P.le x y)
    {a : Antisymmetrization P.carrier P.le} {y : P.carrier}
    (h : @LE.le _ H.toLE a (toAntisymmetrization P.le y)) :
    P.le (ofAntisymmetrization P.le a) y :=
  (hle _ _).mp (by rw [toAntisymmetrization_ofAntisymmetrization]; exact h)

private theorem ofPR_r {P : PreorderedSet.{v}}
    (H : HeytingAlgebra (Antisymmetrization P.carrier P.le))
    (hle : ∀ x y : P.carrier,
      @LE.le _ H.toLE (toAntisymmetrization P.le x) (toAntisymmetrization P.le y) ↔ P.le x y)
    {x : P.carrier} {b : Antisymmetrization P.carrier P.le}
    (h : @LE.le _ H.toLE (toAntisymmetrization P.le x) b) :
    P.le x (ofAntisymmetrization P.le b) :=
  (hle _ _).mp (by rw [toAntisymmetrization_ofAntisymmetrization]; exact h)

/-- Any `PreorderedSet` whose `Antisymmetrization` carries a compatible `HeytingAlgebra`
yields a `PreHeytingAlgebra`. -/
noncomputable def ofPosetReflection (P : PreorderedSet.{v})
    (H : HeytingAlgebra (Antisymmetrization P.carrier P.le))
    (hle : ∀ x y : P.carrier,
      @LE.le _ H.toLE (toAntisymmetrization P.le x) (toAntisymmetrization P.le y) ↔ P.le x y) :
    PreHeytingAlgebra.{v} where
  toPreorderedSet := P
  top := ofAntisymmetrization P.le (@Top.top _ H.toTop)
  bot := ofAntisymmetrization P.le (@Bot.bot _ H.toBot)
  inf a b := ofAntisymmetrization P.le
    (@Min.min _ H.toMin (toAntisymmetrization P.le a) (toAntisymmetrization P.le b))
  sup a b := ofAntisymmetrization P.le
    (@Max.max _ H.toMax (toAntisymmetrization P.le a) (toAntisymmetrization P.le b))
  himp a b := ofAntisymmetrization P.le
    (@HImp.himp _ H.toHImp (toAntisymmetrization P.le a) (toAntisymmetrization P.le b))
  le_top' _ := ofPR_r H hle (@OrderTop.le_top _ _ H.toOrderTop _)
  bot_le' _ := ofPR_l H hle (@OrderBot.bot_le _ _ H.toOrderBot _)
  inf_le_left' _ _ := ofPR_l H hle (@SemilatticeInf.inf_le_left _ H.toSemilatticeInf _ _)
  inf_le_right' _ _ := ofPR_l H hle (@SemilatticeInf.inf_le_right _ H.toSemilatticeInf _ _)
  le_inf' _ _ _ hab hac := ofPR_r H hle
    (@SemilatticeInf.le_inf _ H.toSemilatticeInf _ _ _ ((hle _ _).mpr hab) ((hle _ _).mpr hac))
  le_sup_left' _ _ := ofPR_r H hle (@SemilatticeSup.le_sup_left _ H.toSemilatticeSup _ _)
  le_sup_right' _ _ := ofPR_r H hle (@SemilatticeSup.le_sup_right _ H.toSemilatticeSup _ _)
  sup_le' _ _ _ hac hbc := ofPR_l H hle
    (@SemilatticeSup.sup_le _ H.toSemilatticeSup _ _ _ ((hle _ _).mpr hac) ((hle _ _).mpr hbc))
  le_himp_iff' _ _ _ := by
    change P.le _ _ ↔ P.le _ _
    rw [← hle, toAntisymmetrization_ofAntisymmetrization, ← hle,
      toAntisymmetrization_ofAntisymmetrization]
    exact @GeneralizedHeytingAlgebra.le_himp_iff _ H.toGeneralizedHeytingAlgebra _ _ _

@[simp, grind =] theorem ofPosetReflection_toPreorderedSet (P : PreorderedSet.{v})
    (H : HeytingAlgebra (Antisymmetrization P.carrier P.le))
    (hle : ∀ x y : P.carrier,
      @LE.le _ H.toLE (toAntisymmetrization P.le x) (toAntisymmetrization P.le y) ↔ P.le x y) :
    (ofPosetReflection P H hle).toPreorderedSet = P := by rfl

/-- Every Mathlib `HeytingAlgebra` defines a `PreHeytingAlgebra`. -/
@[expose] def ofHeytingAlgebra (α : Type v) [HeytingAlgebra α] : PreHeytingAlgebra.{v} :=
  { carrier := α, preorder := inferInstance, top := ⊤, bot := ⊥,
    inf := (· ⊓ ·), sup := (· ⊔ ·), himp := (· ⇨ ·),
    le_top' := fun _ ↦ _root_.le_top, bot_le' := fun _ ↦ _root_.bot_le,
    inf_le_left' := fun _ _ ↦ _root_.inf_le_left, inf_le_right' := fun _ _ ↦ _root_.inf_le_right,
    le_inf' := fun _ _ _ ↦ _root_.le_inf, le_sup_left' := fun _ _ ↦ _root_.le_sup_left,
    le_sup_right' := fun _ _ ↦ _root_.le_sup_right, sup_le' := fun _ _ _ ↦ _root_.sup_le,
    le_himp_iff' := fun _ _ _ ↦ _root_.le_himp_iff }

section OfHeyting
variable (α : Type v) [HeytingAlgebra α]
@[simp, grind =] theorem ofHeytingAlgebra_le_iff {x y : α} :
    (ofHeytingAlgebra α).le x y ↔ x ≤ y := by rfl
@[simp, grind =] theorem ofHeytingAlgebra_equiv_iff {x y : α} :
    (ofHeytingAlgebra α).equiv x y ↔ x = y :=
  ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ h ▸ (ofHeytingAlgebra α).equiv_refl x⟩
@[simp, grind =] theorem ofHeytingAlgebra_top : (ofHeytingAlgebra α).top = (⊤ : α) := by rfl
@[simp, grind =] theorem ofHeytingAlgebra_bot : (ofHeytingAlgebra α).bot = (⊥ : α) := by rfl
@[simp, grind =] theorem ofHeytingAlgebra_inf (x y : α) :
    (ofHeytingAlgebra α).inf x y = x ⊓ y := by rfl
@[simp, grind =] theorem ofHeytingAlgebra_sup (x y : α) :
    (ofHeytingAlgebra α).sup x y = x ⊔ y := by rfl
@[simp, grind =] theorem ofHeytingAlgebra_himp (x y : α) :
    (ofHeytingAlgebra α).himp x y = x ⇨ y := by rfl
end OfHeyting
end PreHeytingAlgebra

/-- A 1-cell of preHeyting algebras: a monotone map preserving finite products, finite
coproducts, and exponentials up to preorder equivalence. -/
structure PreHeytingHom (H₁ : PreHeytingAlgebra.{v₁}) (H₂ : PreHeytingAlgebra.{v₂})
    extends PreorderHom H₁.toPreorderedSet H₂.toPreorderedSet where
  /-- Preservation of `top` up to `H₂.equiv`. -/ map_top' : H₂.equiv (toFun H₁.top) H₂.top
  /-- Preservation of `bot` up to `H₂.equiv`. -/ map_bot' : H₂.equiv (toFun H₁.bot) H₂.bot
  /-- Preservation of `inf` up to `H₂.equiv`. -/
  map_inf' : ∀ a b, H₂.equiv (toFun (H₁.inf a b)) (H₂.inf (toFun a) (toFun b))
  /-- Preservation of `sup` up to `H₂.equiv`. -/
  map_sup' : ∀ a b, H₂.equiv (toFun (H₁.sup a b)) (H₂.sup (toFun a) (toFun b))
  /-- Preservation of `himp` up to `H₂.equiv`. -/
  map_himp' : ∀ a b, H₂.equiv (toFun (H₁.himp a b)) (H₂.himp (toFun a) (toFun b))

namespace PreHeytingHom
variable {H₁ : PreHeytingAlgebra.{v₁}} {H₂ : PreHeytingAlgebra.{v₂}} {H₃ : PreHeytingAlgebra.{v₃}}
instance : FunLike (PreHeytingHom H₁ H₂) H₁.carrier H₂.carrier where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact PreorderHom.ext (congr_fun h)
@[ext] theorem ext {f g : PreHeytingHom H₁ H₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
@[simp, grind =] theorem toPreorderHom_apply (f : PreHeytingHom H₁ H₂) (x : H₁.carrier) :
    f.toPreorderHom x = f x := by rfl
theorem monotone (f : PreHeytingHom H₁ H₂) {x y : H₁.carrier} (h : H₁.le x y) :
    H₂.le (f x) (f y) := f.monotone' h
theorem map_equiv (f : PreHeytingHom H₁ H₂) {x y : H₁.carrier} (h : H₁.equiv x y) :
    H₂.equiv (f x) (f y) := ⟨f.monotone h.1, f.monotone h.2⟩
theorem map_top (f : PreHeytingHom H₁ H₂) : H₂.equiv (f H₁.top) H₂.top := f.map_top'
theorem map_bot (f : PreHeytingHom H₁ H₂) : H₂.equiv (f H₁.bot) H₂.bot := f.map_bot'
theorem map_inf (f : PreHeytingHom H₁ H₂) (a b : H₁.carrier) :
    H₂.equiv (f (H₁.inf a b)) (H₂.inf (f a) (f b)) := f.map_inf' a b
theorem map_sup (f : PreHeytingHom H₁ H₂) (a b : H₁.carrier) :
    H₂.equiv (f (H₁.sup a b)) (H₂.sup (f a) (f b)) := f.map_sup' a b
theorem map_himp (f : PreHeytingHom H₁ H₂) (a b : H₁.carrier) :
    H₂.equiv (f (H₁.himp a b)) (H₂.himp (f a) (f b)) := f.map_himp' a b
/-- Identity morphism of `PreHeytingAlgebra`. -/
def id (H : PreHeytingAlgebra.{v}) : PreHeytingHom H H :=
  ⟨PreorderHom.id H.toPreorderedSet, H.equiv_refl _, H.equiv_refl _,
    fun _ _ ↦ H.equiv_refl _, fun _ _ ↦ H.equiv_refl _, fun _ _ ↦ H.equiv_refl _⟩
@[simp, grind =] theorem id_apply (H : PreHeytingAlgebra.{v}) (x : H.carrier) :
    PreHeytingHom.id H x = x := by rfl
/-- Composition of `PreHeytingHom` morphisms. -/
def comp (g : PreHeytingHom H₂ H₃) (f : PreHeytingHom H₁ H₂) : PreHeytingHom H₁ H₃ :=
  ⟨g.toPreorderHom.comp f.toPreorderHom, H₃.equiv_trans (g.map_equiv f.map_top) g.map_top,
    H₃.equiv_trans (g.map_equiv f.map_bot) g.map_bot,
    fun a b ↦ H₃.equiv_trans (g.map_equiv (f.map_inf a b)) (g.map_inf (f a) (f b)),
    fun a b ↦ H₃.equiv_trans (g.map_equiv (f.map_sup a b)) (g.map_sup (f a) (f b)),
    fun a b ↦ H₃.equiv_trans (g.map_equiv (f.map_himp a b)) (g.map_himp (f a) (f b))⟩
@[simp, grind =] theorem comp_apply (g : PreHeytingHom H₂ H₃) (f : PreHeytingHom H₁ H₂)
    (x : H₁.carrier) : (g.comp f) x = g (f x) := by rfl
end PreHeytingHom

/-! ### Pullback squares in `Type u` -/

/-- A commutative square `g₁ ∘ f₁ = g₂ ∘ f₂` is a pullback square in `Type u`. -/
def IsTypePullback {W X Y Z : Type u} (f₁ : W → X) (f₂ : W → Y) (g₁ : X → Z)
    (g₂ : Y → Z) : Prop :=
  g₁ ∘ f₁ = g₂ ∘ f₂ ∧ ∀ x y, g₁ x = g₂ y → ∃! w, f₁ w = x ∧ f₂ w = y
@[simp, grind =] theorem isTypePullback_iff {W X Y Z : Type u} (f₁ : W → X) (f₂ : W → Y)
    (g₁ : X → Z) (g₂ : Y → Z) :
    IsTypePullback f₁ f₂ g₁ g₂ ↔
      g₁ ∘ f₁ = g₂ ∘ f₂ ∧ ∀ x y, g₁ x = g₂ y → ∃! w, f₁ w = x ∧ f₂ w = y := by rfl
theorem IsTypePullback.flip {W X Y Z : Type u} {f₁ : W → X} {f₂ : W → Y} {g₁ : X → Z}
    {g₂ : Y → Z} (h : IsTypePullback f₁ f₂ g₁ g₂) : IsTypePullback f₂ f₁ g₂ g₁ := by
  refine ⟨h.1.symm, fun y x hyx ↦ ?_⟩
  obtain ⟨w, ⟨hw₁, hw₂⟩, huniq⟩ := h.2 x y hyx.symm
  exact ⟨w, ⟨hw₂, hw₁⟩, fun w' ⟨h₁, h₂⟩ ↦ huniq w' ⟨h₂, h₁⟩⟩
/-- Bridge between `IsTypePullback` and Mathlib's `CategoryTheory.IsPullback` in `Type u`. -/
theorem isTypePullback_iff_isPullback {W X Y Z : Type u} (f₁ : W → X) (f₂ : W → Y)
    (g₁ : X → Z) (g₂ : Y → Z) :
    IsTypePullback f₁ f₂ g₁ g₂ ↔
      IsPullback (TypeCat.ofHom f₁) (TypeCat.ofHom f₂) (TypeCat.ofHom g₁) (TypeCat.ofHom g₂) := by
  rw [Limits.Types.isPullback_iff]; constructor
  · rintro ⟨hcomm, huniq⟩
    refine ⟨ConcreteCategory.ext (TypeCat.Fun.ext hcomm), ?_, ?_⟩
    · intro w₁ w₂ ⟨h₁, h₂⟩
      obtain ⟨w, _, hw⟩ := huniq (f₁ w₁) (f₂ w₁) (congr_fun hcomm w₁)
      exact (hw w₁ ⟨rfl, rfl⟩).trans (hw w₂ ⟨h₁.symm, h₂.symm⟩).symm
    · intro x y hxy; obtain ⟨w, hw, _⟩ := huniq x y hxy; exact ⟨w, hw⟩
  · rintro ⟨hcomm, hinj, hex⟩
    refine ⟨funext (fun w ↦ congr_arg (fun k ↦ k w) hcomm), fun x y hxy ↦ ?_⟩
    obtain ⟨w, hw₁, hw₂⟩ := hex x y hxy
    exact ⟨w, ⟨hw₁, hw₂⟩, fun w' ⟨h₁, h₂⟩ ↦ hinj w' w ⟨h₁.trans hw₁.symm, h₂.trans hw₂.symm⟩⟩

/-! ### Indexed preorders and `Set`-based triposes -/

/-- A pseudofunctor `(Type u)ᵒᵖ → Preorder`. -/
structure IndexedPreorder : Type (max (v + 1) (u + 1)) where
  /-- Fiber preorder over `I : Type u`. -/ obj : Type u → PreorderedSet.{v}
  /-- Contravariant reindexing along `f : I → J`. -/
  reindex : ∀ {I J : Type u}, (I → J) → PreorderHom (obj J) (obj I)
  /-- Identity coherence up to `(obj I).equiv`. -/
  reindex_id : ∀ (I : Type u) (α : (obj I).carrier), (obj I).equiv (reindex id α) α
  /-- Composition coherence up to `(obj I).equiv`. -/
  reindex_comp : ∀ {I J K : Type u} (f : I → J) (g : J → K) (α : (obj K).carrier),
    (obj I).equiv (reindex (g ∘ f) α) (reindex f (reindex g α))

/-- A `Set`-based tripos. -/
structure SetTripos : Type (max (v + 1) (u + 1)) where
  /-- Fiber preHeyting algebra over `I : Type u`. -/ obj : Type u → PreHeytingAlgebra.{v}
  /-- Contravariant reindexing `PreHeytingHom` along `f : I → J`. -/
  reindex : ∀ {I J : Type u}, (I → J) → PreHeytingHom (obj J) (obj I)
  /-- Identity coherence for reindexing. -/
  reindex_id : ∀ (I : Type u) (α : (obj I).carrier), (obj I).equiv (reindex id α) α
  /-- Composition coherence for reindexing. -/
  reindex_comp : ∀ {I J K : Type u} (f : I → J) (g : J → K) (α : (obj K).carrier),
    (obj I).equiv (reindex (g ∘ f) α) (reindex f (reindex g α))
  /-- Existential quantifier along `f : I → J`. -/
  existsQuant : ∀ {I J : Type u}, (I → J) → (obj I).carrier → (obj J).carrier
  /-- Existential adjunction `∃_f α ≤ β ↔ α ≤ f^* β`. -/
  exists_adj : ∀ {I J : Type u} (f : I → J) (α : (obj I).carrier) (β : (obj J).carrier),
    (obj J).le (existsQuant f α) β ↔ (obj I).le α (reindex f β)
  /-- Universal quantifier along `f : I → J`. -/
  forallQuant : ∀ {I J : Type u}, (I → J) → (obj I).carrier → (obj J).carrier
  /-- Universal adjunction `β ≤ ∀_f α ↔ f^* β ≤ α`. -/
  forall_adj : ∀ {I J : Type u} (f : I → J) (β : (obj J).carrier) (α : (obj I).carrier),
    (obj J).le β (forallQuant f α) ↔ (obj I).le (reindex f β) α
  /-- Universal Beck–Chevalley condition on pullback squares in `Type u`. -/
  beckChevalleyForall : ∀ {W X Y Z : Type u} {f₁ : W → X} {f₂ : W → Y} {g₁ : X → Z}
    {g₂ : Y → Z}, IsTypePullback f₁ f₂ g₁ g₂ → ∀ (α : (obj Y).carrier),
      (obj X).equiv (reindex g₁ (forallQuant g₂ α)) (forallQuant f₁ (reindex f₂ α))
  /-- Carrier set of the generic predicate. -/ genericObj : Type u
  /-- Generic predicate in `obj genericObj`. -/ genericElem : (obj genericObj).carrier
  /-- Generic element specification. -/
  generic_spec : ∀ (I : Type u) (φ : (obj I).carrier),
    ∃ chi : I → genericObj, (obj I).equiv φ (reindex chi genericElem)

/-- Mate duality: equivalence of existential and universal Beck–Chevalley for any commutative
square `g₁ ∘ f₁ = g₂ ∘ f₂`. -/
theorem beckChevalleyExists_iff_beckChevalleyForall_of_adj (obj : Type u → PreorderedSet.{v})
    (reindex : ∀ {I J : Type u}, (I → J) → PreorderHom (obj J) (obj I))
    (reindex_comp : ∀ {I J K : Type u} (f : I → J) (g : J → K) (α : (obj K).carrier),
      (obj I).equiv (reindex (g ∘ f) α) (reindex f (reindex g α)))
    (existsQuant : ∀ {I J : Type u}, (I → J) → (obj I).carrier → (obj J).carrier)
    (exists_adj : ∀ {I J : Type u} (f : I → J) (α : (obj I).carrier) (β : (obj J).carrier),
      (obj J).le (existsQuant f α) β ↔ (obj I).le α (reindex f β))
    (forallQuant : ∀ {I J : Type u}, (I → J) → (obj I).carrier → (obj J).carrier)
    (forall_adj : ∀ {I J : Type u} (f : I → J) (β : (obj J).carrier) (α : (obj I).carrier),
      (obj J).le β (forallQuant f α) ↔ (obj I).le (reindex f β) α)
    {W X Y Z : Type u} {f₁ : W → X} {f₂ : W → Y} {g₁ : X → Z} {g₂ : Y → Z}
    (hcomm : g₁ ∘ f₁ = g₂ ∘ f₂) :
    (∀ β : (obj X).carrier,
      (obj Y).equiv (reindex g₂ (existsQuant g₁ β)) (existsQuant f₂ (reindex f₁ β))) ↔
    (∀ α : (obj Y).carrier,
      (obj X).equiv (reindex g₁ (forallQuant g₂ α)) (forallQuant f₁ (reindex f₂ α))) := by
  constructor
  · intro hEx α; constructor
    · rw [forall_adj]
      have h1 := (reindex f₂).monotone ((forall_adj g₂ _ α).mp ((obj Z).le_refl _))
      have h2 : (obj W).le (reindex (g₁ ∘ f₁) (forallQuant g₂ α)) (reindex f₂ α) := by
        simpa [hcomm] using (obj W).le_trans (reindex_comp f₂ g₂ (forallQuant g₂ α)).1 h1
      exact (obj W).le_trans (reindex_comp f₁ g₁ (forallQuant g₂ α)).2 h2
    · set β := forallQuant f₁ (reindex f₂ α)
      have hc := (exists_adj f₂ _ α).mpr ((forall_adj f₁ β _).mp ((obj X).le_refl β))
      exact (exists_adj g₁ β _).mp ((forall_adj g₂ _ α).mpr ((obj Y).le_trans (hEx β).1 hc))
  · intro hAll β; constructor
    · set α := existsQuant f₂ (reindex f₁ β)
      have hu := (forall_adj f₁ β _).mpr ((exists_adj f₂ _ α).mp ((obj Y).le_refl α))
      exact (forall_adj g₂ _ α).mp ((exists_adj g₁ β _).mpr ((obj X).le_trans hu (hAll α).2))
    · rw [exists_adj]
      have h1 := (reindex f₁).monotone ((exists_adj g₁ β _).mp ((obj Z).le_refl _))
      have h2 : (obj W).le (reindex f₁ β) (reindex (g₂ ∘ f₂) (existsQuant g₁ β)) := by
        simpa [hcomm] using (obj W).le_trans h1 (reindex_comp f₁ g₁ (existsQuant g₁ β)).2
      exact (obj W).le_trans h2 (reindex_comp f₂ g₂ (existsQuant g₁ β)).1

namespace SetTripos
variable (P : SetTripos.{v, u})
/-- Forgetful conversion of a `SetTripos` to an `IndexedPreorder`. -/
@[expose] def toIndexedPreorder : IndexedPreorder.{v, u} :=
  ⟨fun I ↦ (P.obj I).toPreorderedSet, fun f ↦ (P.reindex f).toPreorderHom,
    P.reindex_id, P.reindex_comp⟩
@[simp, grind =] theorem toIndexedPreorder_obj (I : Type u) :
    P.toIndexedPreorder.obj I = (P.obj I).toPreorderedSet := by rfl
@[simp, grind =] theorem toIndexedPreorder_reindex {I J : Type u} (f : I → J) :
    P.toIndexedPreorder.reindex f = (P.reindex f).toPreorderHom := by rfl
/-- `existsQuant f ⊣ reindex f` as a Mathlib `GaloisConnection`. -/
theorem exists_galoisConnection {I J : Type u} (f : I → J) :
    @GaloisConnection (P.obj I).carrier (P.obj J).carrier
      (P.obj I).preorder (P.obj J).preorder (P.existsQuant f) (P.reindex f) := P.exists_adj f
/-- `reindex f ⊣ forallQuant f` as a Mathlib `GaloisConnection`. -/
theorem forall_galoisConnection {I J : Type u} (f : I → J) :
    @GaloisConnection (P.obj J).carrier (P.obj I).carrier
      (P.obj J).preorder (P.obj I).preorder (P.reindex f) (P.forallQuant f) :=
  fun β α ↦ (P.forall_adj f β α).symm
theorem monotone_existsQuant {I J : Type u} (f : I → J) {α₁ α₂ : (P.obj I).carrier}
    (h : (P.obj I).le α₁ α₂) : (P.obj J).le (P.existsQuant f α₁) (P.existsQuant f α₂) :=
  (P.exists_adj f _ _).mpr <| (P.obj I).le_trans h ((P.exists_adj f _ _).mp ((P.obj J).le_refl _))
theorem monotone_forallQuant {I J : Type u} (f : I → J) {α₁ α₂ : (P.obj I).carrier}
    (h : (P.obj I).le α₁ α₂) : (P.obj J).le (P.forallQuant f α₁) (P.forallQuant f α₂) :=
  (P.forall_adj f _ _).mpr <| (P.obj I).le_trans ((P.forall_adj f _ _).mp ((P.obj J).le_refl _)) h
/-- Equivalence of existential and universal Beck–Chevalley in a `SetTripos`. -/
theorem beckChevalleyExists_iff_beckChevalleyForall
    {W X Y Z : Type u} {f₁ : W → X} {f₂ : W → Y} {g₁ : X → Z} {g₂ : Y → Z}
    (hcomm : g₁ ∘ f₁ = g₂ ∘ f₂) :
    (∀ β : (P.obj X).carrier,
      (P.obj Y).equiv (P.reindex g₂ (P.existsQuant g₁ β))
        (P.existsQuant f₂ (P.reindex f₁ β))) ↔
    (∀ α : (P.obj Y).carrier,
      (P.obj X).equiv (P.reindex g₁ (P.forallQuant g₂ α))
        (P.forallQuant f₁ (P.reindex f₂ α))) :=
  beckChevalleyExists_iff_beckChevalleyForall_of_adj
    (fun I ↦ (P.obj I).toPreorderedSet) (fun f ↦ (P.reindex f).toPreorderHom)
    P.reindex_comp P.existsQuant P.exists_adj P.forallQuant P.forall_adj hcomm
/-- Existential Beck–Chevalley condition on pullback squares in a `SetTripos`. -/
theorem beckChevalleyExists {W X Y Z : Type u} {f₁ : W → X} {f₂ : W → Y} {g₁ : X → Z}
    {g₂ : Y → Z} (hpb : IsTypePullback f₁ f₂ g₁ g₂) (β : (P.obj X).carrier) :
    (P.obj Y).equiv (P.reindex g₂ (P.existsQuant g₁ β)) (P.existsQuant f₂ (P.reindex f₁ β)) :=
  (P.beckChevalleyExists_iff_beckChevalleyForall hpb.1).mpr (P.beckChevalleyForall hpb) β
end SetTripos

/-- Canonical classical powerset `SetTripos.{u, u}` assigning `I ↦ (I → Prop)`. -/
@[expose] def propSetTripos : SetTripos.{u, u} where
  obj I := PreHeytingAlgebra.ofHeytingAlgebra (I → Prop)
  reindex {I J} f :=
    { toFun := fun (α : J → Prop) i ↦ α (f i)
      monotone' := fun (α β : J → Prop) h ↦ by
        change (∀ j, α j → β j) at h; change ∀ i, α (f i) → β (f i); exact fun i hα ↦ h (f i) hα
      map_top' := PreorderedSet.equiv_refl _ _, map_bot' := PreorderedSet.equiv_refl _ _
      map_inf' _ _ := PreorderedSet.equiv_refl _ _, map_sup' _ _ := PreorderedSet.equiv_refl _ _
      map_himp' _ _ := PreorderedSet.equiv_refl _ _ }
  reindex_id _ α := PreorderedSet.equiv_refl _ α
  reindex_comp _ _ α := PreorderedSet.equiv_refl _ _
  existsQuant f (α : _ → Prop) j := ∃ i, f i = j ∧ α i
  exists_adj f α β := by
    change (∀ j, (∃ i, f i = j ∧ α i) → β j) ↔ (∀ i, α i → β (f i))
    exact ⟨fun h i hα ↦ h (f i) ⟨i, rfl, hα⟩, fun h _ ⟨i, hfi, hα⟩ ↦ hfi ▸ h i hα⟩
  forallQuant f (α : _ → Prop) j := ∀ i, f i = j → α i
  forall_adj f β α := by
    change (∀ j, β j → ∀ i, f i = j → α i) ↔ (∀ i, β (f i) → α i)
    exact ⟨fun h i hβ ↦ h (f i) hβ i rfl, fun h _ hβ i hfi ↦ h i (hfi.symm ▸ hβ)⟩
  beckChevalleyForall {W X Y Z} {f₁ f₂ g₁ g₂} hpb α :=
    (PreHeytingAlgebra.ofHeytingAlgebra_equiv_iff _).mpr <| funext fun x ↦ propext
      ⟨fun h w hw ↦ h (f₂ w)
        ((congr_fun ((isTypePullback_iff _ _ _ _).mp hpb).1 w).symm.trans (congr_arg g₁ hw)),
       fun h y hy ↦ by
         obtain ⟨w, ⟨hw₁, hw₂⟩, _⟩ := ((isTypePullback_iff _ _ _ _).mp hpb).2 x y hy.symm
         exact hw₂ ▸ h w hw₁⟩
  genericObj := ULift.{u} Prop; genericElem p := p.down
  generic_spec I φ := ⟨fun i ↦ ULift.up (φ i), PreorderedSet.equiv_refl _ φ⟩

@[simp, grind =] theorem propSetTripos_le_iff (I : Type u) (α β : I → Prop) :
    (propSetTripos.{u}.obj I).le α β ↔ ∀ i, α i → β i := by rfl

/-! ### Pseudonatural transformations, indexed equivalences, and tripos geometric morphisms -/

/-- A pseudonatural transformation `P → Q` between `IndexedPreorder`s over `Type u`. -/
structure IndexedPreorderNatTrans (P : IndexedPreorder.{v₁, u})
    (Q : IndexedPreorder.{v₂, u}) : Type (max (u + 1) v₁ v₂) where
  /-- Component monotone map over each set `I : Type u`. -/
  app : ∀ I : Type u, PreorderHom (P.obj I) (Q.obj I)
  /-- Pseudonaturality up to `(Q.obj I).equiv`. -/
  naturality : ∀ {I J : Type u} (f : I → J) (α : (P.obj J).carrier),
    (Q.obj I).equiv (app I (P.reindex f α)) (Q.reindex f (app J α))

namespace IndexedPreorderNatTrans
variable {P : IndexedPreorder.{v₁, u}} {Q : IndexedPreorder.{v₂, u}}
  {R : IndexedPreorder.{v₃, u}}
/-- Identity pseudonatural transformation on an `IndexedPreorder`. -/
def id (P : IndexedPreorder.{v, u}) : IndexedPreorderNatTrans P P :=
  ⟨fun I ↦ PreorderHom.id (P.obj I), fun _ _ ↦ (P.obj _).equiv_refl _⟩
@[simp, grind =] theorem id_app (P : IndexedPreorder.{v, u}) (I : Type u)
    (α : (P.obj I).carrier) : (IndexedPreorderNatTrans.id P).app I α = α := by rfl
/-- Composition of pseudonatural transformations. -/
def comp (G : IndexedPreorderNatTrans Q R) (F : IndexedPreorderNatTrans P Q) :
    IndexedPreorderNatTrans P R where
  app I := (G.app I).comp (F.app I)
  naturality {I J} f α :=
    (R.obj I).equiv_trans ((G.app I).map_equiv (F.naturality f α)) (G.naturality f (F.app J α))
@[simp, grind =] theorem comp_app (G : IndexedPreorderNatTrans Q R)
    (F : IndexedPreorderNatTrans P Q) (I : Type u) (α : (P.obj I).carrier) :
    (G.comp F).app I α = G.app I (F.app I α) := by rfl
/-- Pointwise full-and-faithful predicate: every component `F.app I` reflects `le`. -/
def IsPointwiseFullyFaithful (F : IndexedPreorderNatTrans P Q) : Prop :=
  ∀ I, (F.app I).IsFullFaithful
@[simp, grind =] theorem isPointwiseFullyFaithful_iff (F : IndexedPreorderNatTrans P Q) :
    F.IsPointwiseFullyFaithful ↔
      ∀ (I : Type u) (α β : (P.obj I).carrier),
        (Q.obj I).le (F.app I α) (F.app I β) → (P.obj I).le α β := by rfl
/-- Pointwise essential surjectivity: every component `F.app I` is essentially surjective. -/
def IsPointwiseEssSurj (F : IndexedPreorderNatTrans P Q) : Prop := ∀ I, (F.app I).IsEssSurj
@[simp, grind =] theorem isPointwiseEssSurj_iff (F : IndexedPreorderNatTrans P Q) :
    F.IsPointwiseEssSurj ↔ ∀ (I : Type u) (β : (Q.obj I).carrier),
      ∃ α : (P.obj I).carrier, (Q.obj I).equiv (F.app I α) β := by rfl
end IndexedPreorderNatTrans

/-- Equivalence of `IndexedPreorder`s up to pointwise `PreorderedSet.equiv`. -/
structure IndexedPreorderEquiv (P : IndexedPreorder.{v₁, u})
    (Q : IndexedPreorder.{v₂, u}) : Type (max (u + 1) v₁ v₂) where
  /-- Forward pseudonatural transformation `P → Q`. -/ toTrans : IndexedPreorderNatTrans P Q
  /-- Backward pseudonatural transformation `Q → P`. -/ invTrans : IndexedPreorderNatTrans Q P
  /-- Pointwise left inverse up to `(P.obj I).equiv`. -/
  left_inv : ∀ (I : Type u) (α : (P.obj I).carrier),
    (P.obj I).equiv (invTrans.app I (toTrans.app I α)) α
  /-- Pointwise right inverse up to `(Q.obj I).equiv`. -/
  right_inv : ∀ (I : Type u) (β : (Q.obj I).carrier),
    (Q.obj I).equiv (toTrans.app I (invTrans.app I β)) β

namespace IndexedPreorderEquiv
variable {P : IndexedPreorder.{v₁, u}} {Q : IndexedPreorder.{v₂, u}}
  {R : IndexedPreorder.{v₃, u}}
/-- Reflexive equivalence of `IndexedPreorder`s. -/
def refl (P : IndexedPreorder.{v, u}) : IndexedPreorderEquiv P P :=
  ⟨IndexedPreorderNatTrans.id P, IndexedPreorderNatTrans.id P,
    fun I α ↦ (P.obj I).equiv_refl α, fun I α ↦ (P.obj I).equiv_refl α⟩
/-- Symmetric equivalence of `IndexedPreorder`s. -/
def symm (e : IndexedPreorderEquiv P Q) : IndexedPreorderEquiv Q P :=
  ⟨e.invTrans, e.toTrans, e.right_inv, e.left_inv⟩
/-- Transitive composition of `IndexedPreorderEquiv`s. -/
def trans (e₁ : IndexedPreorderEquiv P Q) (e₂ : IndexedPreorderEquiv Q R) :
    IndexedPreorderEquiv P R :=
  ⟨e₂.toTrans.comp e₁.toTrans, e₁.invTrans.comp e₂.invTrans,
    fun I α ↦ (P.obj I).equiv_trans
      ((e₁.invTrans.app I).map_equiv (e₂.left_inv I (e₁.toTrans.app I α))) (e₁.left_inv I α),
    fun I γ ↦ (R.obj I).equiv_trans
      ((e₂.toTrans.app I).map_equiv (e₁.right_inv I (e₂.invTrans.app I γ))) (e₂.right_inv I γ)⟩
/-- Pointwise `PreorderEquiv` extracted from an `IndexedPreorderEquiv`. -/
def appEquiv (e : IndexedPreorderEquiv P Q) (I : Type u) : PreorderEquiv (P.obj I) (Q.obj I) :=
  ⟨e.toTrans.app I, e.invTrans.app I, e.left_inv I, e.right_inv I⟩
theorem toTrans_isPointwiseFullyFaithful (e : IndexedPreorderEquiv P Q) :
    e.toTrans.IsPointwiseFullyFaithful := fun I ↦ (e.appEquiv I).toHom_isFullFaithful
theorem toTrans_isPointwiseEssSurj (e : IndexedPreorderEquiv P Q) :
    e.toTrans.IsPointwiseEssSurj := fun I ↦ (e.appEquiv I).toHom_isEssSurj
/-- Construct an `IndexedPreorderEquiv` from a pointwise ff, ess. surjective nat. trans. -/
noncomputable def ofNatTrans (F : IndexedPreorderNatTrans P Q) (hff : F.IsPointwiseFullyFaithful)
    (hess : F.IsPointwiseEssSurj) : IndexedPreorderEquiv P Q where
  toTrans := F
  invTrans :=
    { app := fun I ↦ (PreorderEquiv.ofFullFaithfulEssSurj (F.app I) (hff I) (hess I)).invHom
      naturality := fun {I J} f β ↦ by
        let G K := PreorderEquiv.ofFullFaithfulEssSurj (F.app K) (hff K) (hess K)
        have h1 := (Q.obj I).equiv_trans ((G I).right_inv (Q.reindex f β))
          ((Q.reindex f).map_equiv ((G J).right_inv β).symm)
        have h2 := (Q.obj I).equiv_trans h1 (F.naturality f ((G J).invHom β)).symm
        exact ⟨hff I h2.1, hff I h2.2⟩ }
  left_inv I α := (PreorderEquiv.ofFullFaithfulEssSurj (F.app I) (hff I) (hess I)).left_inv α
  right_inv I β := (PreorderEquiv.ofFullFaithfulEssSurj (F.app I) (hff I) (hess I)).right_inv β
/-- Existence of an `IndexedPreorderEquiv` iff a pointwise ff, ess. surj. nat. trans. exists. -/
theorem nonempty_iff_exists_natTrans :
    Nonempty (IndexedPreorderEquiv P Q) ↔
      ∃ F : IndexedPreorderNatTrans P Q, F.IsPointwiseFullyFaithful ∧ F.IsPointwiseEssSurj :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toTrans, e.toTrans_isPointwiseFullyFaithful, e.toTrans_isPointwiseEssSurj⟩,
    fun ⟨F, hff, hess⟩ ↦ ⟨ofNatTrans F hff hess⟩⟩
end IndexedPreorderEquiv

/-- A geometric morphism `Q → P` of `Set`-based triposes. -/
structure TriposGeometricMorphism (Q : SetTripos.{v₁, u}) (P : SetTripos.{v₂, u}) :
    Type (max (u + 1) v₁ v₂) where
  /-- Inverse image functor `Φ^+ : P → Q`. -/
  invImg : IndexedPreorderNatTrans P.toIndexedPreorder Q.toIndexedPreorder
  /-- Direct image functor `Φ_+ : Q → P`. -/
  dirImg : IndexedPreorderNatTrans Q.toIndexedPreorder P.toIndexedPreorder
  /-- Pointwise adjunction `invImg_I ⊣ dirImg_I`. -/
  adj : ∀ (I : Type u) (α : (P.obj I).carrier) (β : (Q.obj I).carrier),
    (Q.obj I).le (invImg.app I α) β ↔ (P.obj I).le α (dirImg.app I β)
  /-- Preservation of `top` by `invImg` up to `(Q.obj I).equiv`. -/
  map_top : ∀ I : Type u, (Q.obj I).equiv (invImg.app I (P.obj I).top) (Q.obj I).top
  /-- Preservation of binary meets by `invImg` up to `(Q.obj I).equiv`. -/
  map_inf : ∀ (I : Type u) (α₁ α₂ : (P.obj I).carrier),
    (Q.obj I).equiv (invImg.app I ((P.obj I).inf α₁ α₂))
      ((Q.obj I).inf (invImg.app I α₁) (invImg.app I α₂))

namespace TriposGeometricMorphism
variable {R : SetTripos.{v₁, u}} {Q : SetTripos.{v₂, u}} {P : SetTripos.{v₃, u}}
/-- Pointwise adjunction `invImg_I ⊣ dirImg_I` as a Mathlib `GaloisConnection`. -/
theorem adj_galoisConnection (Φ : TriposGeometricMorphism Q P) (I : Type u) :
    @GaloisConnection (P.obj I).carrier (Q.obj I).carrier
      (P.obj I).preorder (Q.obj I).preorder (Φ.invImg.app I) (Φ.dirImg.app I) := Φ.adj I
/-- Identity geometric morphism on a `SetTripos`. -/
def id (P : SetTripos.{v, u}) : TriposGeometricMorphism P P :=
  ⟨IndexedPreorderNatTrans.id P.toIndexedPreorder, IndexedPreorderNatTrans.id P.toIndexedPreorder,
    fun _ _ _ ↦ Iff.rfl, fun I ↦ (P.obj I).equiv_refl _, fun I _ _ ↦ (P.obj I).equiv_refl _⟩
/-- Composition of geometric morphisms `R → Q` and `Q → P`. -/
def comp (ψ : TriposGeometricMorphism R Q) (φ : TriposGeometricMorphism Q P) :
    TriposGeometricMorphism R P where
  invImg := ψ.invImg.comp φ.invImg
  dirImg := φ.dirImg.comp ψ.dirImg
  adj I α γ := (ψ.adj I (φ.invImg.app I α) γ).trans (φ.adj I α (ψ.dirImg.app I γ))
  map_top I := (R.obj I).equiv_trans ((ψ.invImg.app I).map_equiv (φ.map_top I)) (ψ.map_top I)
  map_inf I α₁ α₂ := (R.obj I).equiv_trans ((ψ.invImg.app I).map_equiv (φ.map_inf I α₁ α₂))
    (ψ.map_inf I (φ.invImg.app I α₁) (φ.invImg.app I α₂))
/-- In any geometric morphism, `dirImg` reflects `le` iff `invImg ∘ dirImg ≈ id`. -/
theorem dirImg_reflects_le_iff_invImg_dirImg_equiv (Φ : TriposGeometricMorphism Q P) :
    Φ.dirImg.IsPointwiseFullyFaithful ↔
      ∀ (I : Type u) (β : (Q.obj I).carrier),
        (Q.obj I).equiv (Φ.invImg.app I (Φ.dirImg.app I β)) β := by
  constructor
  · intro hff I β
    refine ⟨(Φ.adj I (Φ.dirImg.app I β) β).mpr ((P.obj I).le_refl _), hff I ?_⟩
    exact (Φ.adj I (Φ.dirImg.app I β) (Φ.invImg.app I (Φ.dirImg.app I β))).mp ((Q.obj I).le_refl _)
  · intro heq I β₁ β₂ hle
    exact (Q.obj I).le_trans (heq I β₁).2 ((Φ.adj I (Φ.dirImg.app I β₁) β₂).mpr hle)
end TriposGeometricMorphism

/-- An inclusion of `Set`-based triposes: a geometric morphism `Q → P` whose direct image
`dirImg` preserves and reflects the preorder pointwise. -/
structure TriposInclusion (Q : SetTripos.{v₁, u}) (P : SetTripos.{v₂, u})
    extends TriposGeometricMorphism Q P where
  /-- Pointwise reflection of `le` by `dirImg`. -/
  dirImg_reflects_le : ∀ (I : Type u) (α β : (Q.obj I).carrier),
    (P.obj I).le (dirImg.app I α) (dirImg.app I β) → (Q.obj I).le α β

namespace TriposInclusion
variable {R : SetTripos.{v₁, u}} {Q : SetTripos.{v₂, u}} {P : SetTripos.{v₃, u}}
/-- Identity inclusion of a `SetTripos` into itself. -/
def id (P : SetTripos.{v, u}) : TriposInclusion P P :=
  ⟨TriposGeometricMorphism.id P, fun _ _ _ h ↦ h⟩
/-- Composition of tripos inclusions. -/
def comp (ψ : TriposInclusion R Q) (φ : TriposInclusion Q P) : TriposInclusion R P :=
  ⟨ψ.toTriposGeometricMorphism.comp φ.toTriposGeometricMorphism,
    fun I _ _ h ↦ ψ.dirImg_reflects_le I _ _ (φ.dirImg_reflects_le I _ _ h)⟩
theorem dirImg_isPointwiseFullyFaithful (Φ : TriposInclusion Q P) :
    Φ.dirImg.IsPointwiseFullyFaithful := Φ.dirImg_reflects_le
@[simp, grind =] theorem dirImg_le_iff (Φ : TriposInclusion Q P) (I : Type u)
    (α β : (Q.obj I).carrier) :
    (P.obj I).le (Φ.dirImg.app I α) (Φ.dirImg.app I β) ↔ (Q.obj I).le α β :=
  ⟨fun h ↦ Φ.dirImg_reflects_le I α β h, fun h ↦ (Φ.dirImg.app I).monotone h⟩
/-- In a `TriposInclusion`, `invImg ∘ dirImg` is pointwise equivalent to the identity. -/
theorem invImg_dirImg_equiv (Φ : TriposInclusion Q P) (I : Type u) (β : (Q.obj I).carrier) :
    (Q.obj I).equiv (Φ.invImg.app I (Φ.dirImg.app I β)) β :=
  (Φ.toTriposGeometricMorphism.dirImg_reflects_le_iff_invImg_dirImg_equiv.mp
    Φ.dirImg_isPointwiseFullyFaithful) I β
end TriposInclusion

end Papers.arxiv_2308_14096
