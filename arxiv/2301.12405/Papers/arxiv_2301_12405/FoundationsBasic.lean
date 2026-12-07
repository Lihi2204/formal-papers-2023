module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, "Domain Theory in Constructive
   and Predicative Univalent Foundations", arXiv:2301.12405 (v8),
   https://arxiv.org/abs/2301.12405v8. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Nontrivial.Defs
public import Mathlib.Basic.Unique
public import Mathlib.Data.Quot
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.BoundedOrder.Basic

/-!
# Constructive and Predicative Univalent Foundations: Basic Type Theory

Chapter 2, Sections 2.1–2.6 of Tom de Jong, *Domain Theory in Constructive and Predicative
Univalent Foundations* (`arXiv:2301.12405v8`), formalized under standard Lean axioms.

## Main declarations

- `univLift`, `univLiftEquiv`, `TwoType`, `twoZero`, `twoOne`, `twoTypeEquivBool`: explicit
  non-cumulative universe lifts and the universe-polymorphic two-element type.
- `transport`, `ap`, `ap_def`, `ap_rfl`, `InvertibleData`, `IsLeftCancellable`, `sigmaEqEquiv`,
  `NaiveFunExt`, `happly`, `happly_rfl`, `funEqEquivHomotopy`: path operations and funext.
- `IsSubsingleton`, `Omega`, `SingletonData`, `IsSingleton`, `IsHSet`, `IsConstantMap`,
  `hedbergPathAdjust`, `hedberg_lemma`, `PropExtType`, `omegaEqEquivElEquiv`: subsingletons,
  `Omega`, singletons, sets, Hedberg's Lemma, closure laws, and propositional extensionality.
- `Fiber`, `IsEmbeddingMap`, `IsEquivMap`, `IsEquivData`, `EmbeddingType`, `EquivMapType`,
  `SectionRetract`, `IsRetractOf`, `FunExtIn`: fibers, embeddings, equivalences, and retracts.
- `PTrunc`, `truncRecSubsingleton`, `TruncExists`, `piSigmaDistrEquiv`, `IsInhabitedType`,
  `MapImage`, `corestriction`, `IsSurjection`, `surjection_induction`, `factorThroughTrunc`:
  propositional truncations, images, surjections, and Kraus–Escardó–Coquand–Altenkirch.

## Source correspondence

- §§2.1–2.2 (`no-cumulativity`, `lift-to-higher-universes`, `lc-if-invertible`, `Id-of-Sigma`) →
  `univLift`, `univLiftEquiv`, `isLeftCancellable_of_invertibleData`, `sigmaEqEquiv`, `prodEqEquiv`
- §2.2 & §2.5 (`naive-fun-ext`, `fun-ext-alt`, `def:fun-ext`) → `NonDepNaiveFunExt`,
  `NaiveFunExt`, `naiveFunExt_of_nonDepNaiveFunExt`, `funExt_alt_equiv`, `naiveFunExt_holds`,
  `funEqEquivHomotopy`, `FunExtIn`, `isEquivMap_happly`, `subsingleton_funExtIn`
- §2.3 (`def:Omega`, `singleton-type-is-singleton`, `examples-of-(sub)singletons`) →
  `Omega`, `singletonData_cospan`, `singletonDataSigmaEq`, `leastRootType`
- §2.3 (`Hedberg-Lemma`, `set-if-subsingleton`, `lc-to-prop`) →
  `hedbergPathAdjust`, `hedberg_lemma`, `isHSet_of_isSubsingleton`, `isHSet_of_isLeftCancellable`
- §2.3 (`Sigma-is-prop`, `Pi-is-prop`, `subsingleton-criterion`, `being-prop-is-prop`) →
  `subsingleton_sigma`, `isHSet_sigma`, `subsingleton_pi`,
  `isHSet_pi`, `isSubsingleton_of_to_isSingleton`, `instSubsingletonSingletonData`
- §2.3.3 (`def:prop-ext`, `Omega-is-set`) → `PropExtType`, `omegaEqEquivElEquiv`,
  `isHSet_omega`, `isHSet_subtype_subsingleton_of_propExt`, `subsingleton_propExtType`
- §2.4 (`def:embedding-equivalence`, `being-equiv-is-prop`, `equiv-iff-invertible`,
  `embedding-criterion`, `def:subtype`, `prop-subtype`, `subtype-of-equivalences`,
  `sections-to-sets-are-embeddings`) → `IsEmbeddingMap`, `IsEquivMap`,
  `isEquivMap_iff_bijective`, `isEmbeddingMap_iff_ap_bijective`, `SubtypeData`, `sigmaSubtypeData`,
  `embeddingSubtypeData`, `equivSubtypeData`, `isEmbeddingMap_sigma_fst`, `sigma_eq_iff_fst_eq`,
  `SectionRetract.isEmbeddingMap_sec`
- §2.6 (`Pi-Sigma-distr`, `def:inhabited`, `corestrictions-are-surjections`,
  `surjection-induction`, `factor-map-through-corestriction`,
  `constant-map-to-set-factors-through-truncation`) → `piSigmaDistrEquiv`, `IsInhabitedType`,
  `isSurjection_corestriction`, `surjection_induction`, `factor_through_corestriction`,
  `factorThroughTrunc`, `constant_map_to_set_factors_through_trunc`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12405

/-! ## Universe operations and explicit lifts -/

/-- Explicit non-cumulative lift of `X : Type u` into `Type (max u v)` via `X × PUnit.{v + 1}`. -/
def univLift.{u, v} (X : Type u) : Type (max u v) := X × PUnit.{v + 1}
theorem univLift_def.{u, v} (X : Type u) : univLift.{u, v} X = (X × PUnit.{v + 1}) := rfl
/-- Canonical equivalence between `X : Type u` and `univLift.{u, v} X`. -/
def univLiftEquiv.{u, v} (X : Type u) : X ≃ univLift.{u, v} X :=
  ⟨fun x ↦ (x, PUnit.unit), Prod.fst, fun _ ↦ rfl, fun (_, PUnit.unit) ↦ rfl⟩
@[simp] theorem univLiftEquiv_apply.{u, v} {X : Type u} (x : X) :
    univLiftEquiv.{u, v} X x = (x, PUnit.unit) := rfl
@[simp] theorem univLiftEquiv_symm_apply.{u, v} {X : Type u} (p : univLift.{u, v} X) :
    (univLiftEquiv.{u, v} X).symm p = p.1 := rfl
/-- Universe-polymorphic two-element type `1_U + 1_U` in `Type u`. -/
abbrev TwoType.{u} : Type u := PUnit.{u + 1} ⊕ PUnit.{u + 1}
/-- The first canonical inhabitant `0` of `TwoType.{u}`. -/
def twoZero.{u} : TwoType.{u} := Sum.inl PUnit.unit
/-- The second canonical inhabitant `1` of `TwoType.{u}`. -/
def twoOne.{u} : TwoType.{u} := Sum.inr PUnit.unit
/-- The two canonical inhabitants of `TwoType.{u}` are distinct. -/
theorem twoZero_ne_twoOne.{u} : (twoZero.{u} : TwoType.{u}) ≠ twoOne.{u} := by rintro ⟨⟩
/-- Canonical equivalence between `TwoType.{u}` and `Bool`. -/
def twoTypeEquivBool.{u} : TwoType.{u} ≃ Bool :=
  ⟨fun | Sum.inl _ => false | Sum.inr _ => true, fun | false => twoZero | true => twoOne,
   fun | Sum.inl PUnit.unit => rfl | Sum.inr PUnit.unit => rfl, fun | false => rfl | true => rfl⟩
@[simp] theorem twoTypeEquivBool_twoZero.{u} : twoTypeEquivBool.{u} twoZero = false := rfl
@[simp] theorem twoTypeEquivBool_twoOne.{u} : twoTypeEquivBool.{u} twoOne = true := rfl
@[simp] theorem twoTypeEquivBool_symm_false.{u} : twoTypeEquivBool.{u}.symm false = twoZero := rfl
@[simp] theorem twoTypeEquivBool_symm_true.{u} : twoTypeEquivBool.{u}.symm true = twoOne := rfl

/-! ## Identity types and naive function extensionality -/

/-- Transport of an element in a family `Y : X → Sort v` along an identification `p : x = y`. -/
def transport.{u, v} {X : Sort u} (Y : X → Sort v) {x y : X} (p : x = y) : Y x → Y y := (p ▸ ·)
theorem transport_def.{u, v} {X : Sort u} (Y : X → Sort v) {x y : X} (p : x = y) (u : Y x) :
    transport Y p u = (p ▸ u) := rfl
@[simp] theorem transport_rfl.{u, v} {X : Sort u} (Y : X → Sort v) (x : X) (u : Y x) :
    transport Y (rfl : x = x) u = u := rfl
/-- Transport along a composite path equals sequential transport along its factors. -/
theorem transport_trans.{u, v} {X : Sort u} (Y : X → Sort v) {x y z : X} (p : x = y) (q : y = z)
    (u : Y x) : transport Y (p.trans q) u = transport Y q (transport Y p u) := by
  cases p; cases q; rfl
/-- Action of a function `f : X → Y` on paths `p : x = y`. -/
theorem ap.{u, v} {X : Sort u} {Y : Sort v} (f : X → Y) {x y : X} (p : x = y) : f x = f y :=
  congrArg f p
theorem ap_def.{u, v} {X : Sort u} {Y : Sort v} (f : X → Y) {x y : X} (p : x = y) :
    ap f p = congrArg f p := rfl
theorem ap_rfl.{u, v} {X : Sort u} {Y : Sort v} (f : X → Y) (x : X) :
    ap f (rfl : x = x) = rfl := rfl
/-- Action of the identity map on a path is the path itself. -/
theorem ap_id.{u} {X : Sort u} {x y : X} (p : x = y) : ap (id : X → X) p = p := by cases p; rfl
/-- Action of a composite map `g ∘ f` on a path equals the composite of the actions on paths. -/
theorem ap_comp.{u, v, w} {X : Sort u} {Y : Sort v} {Z : Sort w} (g : Y → Z) (f : X → Y)
    {x y : X} (p : x = y) : ap (g ∘ f) p = ap g (ap f p) := by cases p; rfl

/-- Specified two-sided inverse data witnessing that `f : X → Y` is invertible. -/
structure InvertibleData.{u, v} {X : Sort u} {Y : Sort v} (f : X → Y) where
  /-- The specified inverse function `Y → X`. -/
  inv : Y → X
  /-- Left-inverse homotopy `inv (f x) = x`. -/
  left_inv : ∀ x : X, inv (f x) = x
  /-- Right-inverse homotopy `f (inv y) = y`. -/
  right_inv : ∀ y : Y, f (inv y) = y
/-- Convert specified invertibility data on `f : X → Y` into an `Equiv`. -/
def InvertibleData.toEquiv.{u, v} {X : Sort u} {Y : Sort v} {f : X → Y}
    (hf : InvertibleData f) : X ≃ Y := ⟨f, hf.inv, hf.left_inv, hf.right_inv⟩
/-- Canonical invertibility data associated to an equivalence `e : X ≃ Y`. -/
def InvertibleData.ofEquiv.{u, v} {X : Sort u} {Y : Sort v} (e : X ≃ Y) : InvertibleData e :=
  ⟨e.symm, e.left_inv, e.right_inv⟩
/-- A map `f : X → Y` is left-cancellable if `f x = f x'` implies `x = x'`. -/
def IsLeftCancellable.{u, v} {X : Sort u} {Y : Sort v} (f : X → Y) : Prop :=
  ∀ ⦃x x' : X⦄, f x = f x' → x = x'
theorem isLeftCancellable_def.{u, v} {X : Sort u} {Y : Sort v} (f : X → Y) :
    IsLeftCancellable f = ∀ ⦃x x' : X⦄, f x = f x' → x = x' := rfl
theorem isLeftCancellable_iff.{u, v} {X : Sort u} {Y : Sort v} {f : X → Y} :
    IsLeftCancellable f ↔ Function.Injective f := Iff.rfl
/-- Every invertible map is left-cancellable, proved via `ap` of its specified inverse. -/
theorem isLeftCancellable_of_invertibleData.{u, v} {X : Sort u} {Y : Sort v} {f : X → Y}
    (hf : InvertibleData f) : IsLeftCancellable f :=
  fun x x' h ↦ (hf.left_inv x).symm.trans ((ap hf.inv h).trans (hf.left_inv x'))

/-- Characterization of the identity type of `Σ x : X, Y x` as dependent path pairs. -/
def sigmaEqEquiv.{u, v} {X : Type u} {Y : X → Type v} (w w' : Σ x : X, Y x) :
    (w = w') ≃ Σ' p : w.1 = w'.1, transport Y p w.2 = w'.2 where
  toFun | rfl => ⟨rfl, rfl⟩
  invFun := by
    rintro ⟨p, q⟩; obtain ⟨_, _⟩ := w; obtain ⟨_, _⟩ := w'; dsimp only at p q; cases p; cases q; rfl
  left_inv := by rintro rfl; cases w; rfl
  right_inv := by
    rintro ⟨p, q⟩; obtain ⟨_, _⟩ := w; obtain ⟨_, _⟩ := w'; dsimp only at p q; cases p; cases q; rfl
/-- Characterization of the identity type of `X × Y` as a pair of component identifications. -/
def prodEqEquiv.{u, v} {X : Type u} {Y : Type v} (z z' : X × Y) :
    (z = z') ≃ PProd (z.1 = z'.1) (z.2 = z'.2) where
  toFun | rfl => ⟨rfl, rfl⟩
  invFun := by rintro ⟨p, q⟩; obtain ⟨_, _⟩ := z; obtain ⟨_, _⟩ := z'; cases p; cases q; rfl
  left_inv := by rintro rfl; cases z; rfl
  right_inv := by rintro ⟨p, q⟩; obtain ⟨_, _⟩ := z; obtain ⟨_, _⟩ := z'; cases p; cases q; rfl

/-- Naive function extensionality for non-dependent functions `X → Y`. -/
def NonDepNaiveFunExt.{u, v} : Prop :=
  ∀ {X : Type u} {Y : Type v} (f g : X → Y), (∀ x, f x = g x) → f = g
theorem nonDepNaiveFunExt_def.{u, v} :
    NonDepNaiveFunExt.{u, v} =
      ∀ {X : Type u} {Y : Type v} (f g : X → Y), (∀ x, f x = g x) → f = g := rfl
/-- Naive function extensionality for dependent functions `∀ x : X, Y x`. -/
def NaiveFunExt.{u, v} : Prop :=
  ∀ {X : Type u} {Y : X → Type v} (f g : ∀ x, Y x), (∀ x, f x = g x) → f = g
theorem naiveFunExt_def.{u, v} :
    NaiveFunExt.{u, v} =
      ∀ {X : Type u} {Y : X → Type v} (f g : ∀ x, Y x), (∀ x, f x = g x) → f = g := rfl
/-- Dependent naive function extensionality specializes directly to non-dependent functions. -/
theorem nonDepNaiveFunExt_of_naiveFunExt.{u, v} (hfe : NaiveFunExt.{u, v}) :
    NonDepNaiveFunExt.{u, v} := fun f g h ↦ hfe f g h
/-- Constructive derivation of dependent `NaiveFunExt.{u, v}` from non-dependent
`NonDepNaiveFunExt.{u, max u v}` without `funext`, via sections `X → Σ x : X, Y x` of
`Sigma.fst`. -/
theorem naiveFunExt_of_nonDepNaiveFunExt.{u, v} (hnd : NonDepNaiveFunExt.{u, max u v}) :
    NaiveFunExt.{u, v} := fun {X Y} f g h ↦
  let Sec := { s : X → Σ x : X, Y x // (fun x ↦ (s x).1) = id }
  let readSec : Sec → (∀ x : X, Y x) :=
    fun w x ↦ transport Y (congrArg (fun k : X → X ↦ k x) w.2) (w.1 x).2
  let sf : Sec := ⟨fun x ↦ ⟨x, f x⟩, rfl⟩
  let sg : Sec := ⟨fun x ↦ ⟨x, g x⟩, rfl⟩
  @ap Sec _ readSec sf sg (Subtype.ext (hnd sf.1 sg.1 fun x ↦ ap (Sigma.mk x) (h x)))
/-- Equivalence between non-dependent and dependent naive function extensionality. -/
theorem nonDepNaiveFunExt_iff_naiveFunExt.{u, v} :
    NonDepNaiveFunExt.{u, max u v} ↔ NaiveFunExt.{u, max u v} :=
  ⟨naiveFunExt_of_nonDepNaiveFunExt.{u, max u v}, nonDepNaiveFunExt_of_naiveFunExt⟩
/-- Naive function extensionality holds via `funext`. -/
theorem naiveFunExt_holds.{u, v} : NaiveFunExt.{u, v} := fun _ _ h ↦ funext h
/-- Non-dependent naive function extensionality holds via `funext`. -/
theorem nonDepNaiveFunExt_holds.{u, v} : NonDepNaiveFunExt.{u, v} :=
  nonDepNaiveFunExt_of_naiveFunExt naiveFunExt_holds
/-- Canonical map sending an identification `e : f = g` to the homotopy `x ↦ ap (· x) e`. -/
theorem happly.{u, v} {X : Sort u} {Y : X → Sort v} {f g : ∀ x : X, Y x} (e : f = g) (x : X) :
    f x = g x := ap (fun h ↦ h x) e
theorem happly_rfl.{u, v} {X : Sort u} {Y : X → Sort v} (f : ∀ x : X, Y x) (x : X) :
    happly (rfl : f = f) x = rfl := rfl
/-- Equivalence between function equality `f = g` and pointwise homotopy `∀ x, f x = g x`. -/
def funEqEquivHomotopy.{u, v} {X : Sort u} {Y : X → Sort v} (f g : ∀ x : X, Y x) :
    (f = g) ≃ (∀ x : X, f x = g x) :=
  ⟨happly, funext, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
theorem funEqEquivHomotopy_apply.{u, v} {X : Sort u} {Y : X → Sort v} {f g : ∀ x : X, Y x}
    (e : f = g) (x : X) : funEqEquivHomotopy f g e x = happly e x := rfl
theorem funEqEquivHomotopy_symm_apply.{u, v} {X : Sort u} {Y : X → Sort v}
    {f g : ∀ x : X, Y x} (h : ∀ x : X, f x = g x) :
    (funEqEquivHomotopy f g).symm h = funext h := rfl
/-- Invertibility of `e ↦ fun x ↦ ap (· x) e` for non-dependent functions `f, g : X → Y`. -/
def NonDepHapplyInvertible.{u, v} : Prop :=
  ∀ {X : Type u} {Y : Type v} (f g : X → Y),
    Nonempty (InvertibleData (fun (e : f = g) (x : X) ↦ ap (fun h : X → Y ↦ h x) e))
/-- Invertibility of `happly` for dependent functions `f, g : ∀ x : X, Y x`. -/
def DepHapplyInvertible.{u, v} : Prop :=
  ∀ {X : Type u} {Y : X → Type v} (f g : ∀ x : X, Y x),
    Nonempty (InvertibleData (@happly X Y f g))
/-- Equivalence between `NonDepNaiveFunExt` and invertibility of non-dependent `happly`. -/
theorem nonDepNaiveFunExt_iff_nonDepHapplyInvertible.{u, v} :
    NonDepNaiveFunExt.{u, v} ↔ NonDepHapplyInvertible.{u, v} :=
  ⟨fun hnd _ _ f g ↦ ⟨⟨hnd f g, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩,
   fun hinv _ _ f g h ↦ let ⟨inv⟩ := hinv f g; inv.inv h⟩
/-- Equivalence between `NaiveFunExt` and invertibility of `happly` on dependent functions. -/
theorem naiveFunExt_iff_happly_invertible.{u, v} :
    NaiveFunExt.{u, v} ↔
      ∀ {X : Type u} {Y : X → Type v} (f g : ∀ x : X, Y x),
        Nonempty (InvertibleData (@happly X Y f g)) :=
  ⟨fun hfe _ _ f g ↦ ⟨⟨hfe f g, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩,
   fun hinv _ _ f g h ↦ let ⟨inv⟩ := hinv f g; inv.inv h⟩
/-- Full four-way equivalence between `NonDepNaiveFunExt` and items `(i)`–`(iii)`: dependent
`NaiveFunExt`, `NonDepHapplyInvertible`, and `DepHapplyInvertible`. -/
theorem funExt_alt_equiv.{u, v} :
    (NonDepNaiveFunExt.{u, max u v} ↔ NaiveFunExt.{u, max u v}) ∧
      (NaiveFunExt.{u, max u v} ↔ NonDepHapplyInvertible.{u, max u v}) ∧
      (NonDepHapplyInvertible.{u, max u v} ↔ DepHapplyInvertible.{u, max u v}) :=
  ⟨nonDepNaiveFunExt_iff_naiveFunExt,
   nonDepNaiveFunExt_iff_naiveFunExt.symm.trans nonDepNaiveFunExt_iff_nonDepHapplyInvertible,
   nonDepNaiveFunExt_iff_nonDepHapplyInvertible.symm.trans
     (nonDepNaiveFunExt_iff_naiveFunExt.trans naiveFunExt_iff_happly_invertible)⟩

/-! ## Subsingletons, `Omega`, singletons, sets, and Hedberg's Lemma -/

/-- A type `X` is a subsingleton (proposition or truth value) if any two elements are equal. -/
def IsSubsingleton.{u} (X : Sort u) : Prop := ∀ x y : X, x = y
theorem isSubsingleton_def.{u} (X : Sort u) : IsSubsingleton X = ∀ x y : X, x = y := rfl
@[simp] theorem isSubsingleton_iff.{u} {X : Sort u} : IsSubsingleton X ↔ Subsingleton X :=
  ⟨fun h ↦ ⟨h⟩, fun h x y ↦ h.elim x y⟩
/-- The classifier of subsingletons in universe `v`, living in `Type (v + 1)`. -/
def Omega.{v} : Type (v + 1) := ULift.{v + 1, 0} Prop
theorem omega_def.{v} : Omega.{v} = ULift.{v + 1, 0} Prop := rfl
/-- Underlying `Prop` truth value of `P : Omega.{v}`. -/
def Omega.Hold.{v} (P : Omega.{v}) : Prop := P.down
/-- Lift a `Prop` into `Omega.{v}`. -/
def Omega.mkProp.{v} (p : Prop) : Omega.{v} := ⟨p⟩
@[simp] theorem Omega.hold_mkProp.{v} (p : Prop) : (Omega.mkProp.{v} p).Hold ↔ p := Iff.rfl
/-- Classify a type `P : Type v` by its inhabitedness truth value in `Omega.{v}` (recovering `P`
up to equivalence whenever `P` is a subsingleton). -/
def Omega.ofSubsingleton.{v} (P : Type v) : Omega.{v} := ⟨Nonempty P⟩
@[simp] theorem Omega.hold_ofSubsingleton.{v} (P : Type v) :
    (Omega.ofSubsingleton P).Hold ↔ Nonempty P := Iff.rfl
/-- Tarski decoding of `P : Omega.{v}` as a subsingleton type in `Type v`. -/
def Omega.El.{v} (P : Omega.{v}) : Type v := ULift.{v, 0} (PLift P.down)
/-- Coercion viewing `P : Omega.{v}` as its decoded subsingleton type `P.El : Type v`. -/
instance instCoeSortOmega.{v} : CoeSort Omega.{v} (Type v) := ⟨Omega.El⟩
/-- Every decoded proposition `P.El` in `Type v` is a subsingleton. -/
instance instSubsingletonOmegaEl.{v} (P : Omega.{v}) : Subsingleton P.El :=
  ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl⟩
@[simp] theorem nonempty_el_iff.{v} {P : Omega.{v}} : Nonempty P.El ↔ P.Hold :=
  ⟨fun ⟨x⟩ ↦ x.down.down, fun h ↦ ⟨ULift.up ⟨h⟩⟩⟩
@[simp] theorem elEquiv_iff.{v} {P Q : Omega.{v}} :
    Nonempty (P.El ≃ Q.El) ↔ (P.Hold ↔ Q.Hold) :=
  ⟨fun ⟨e⟩ ↦ ⟨fun hP ↦ (e (ULift.up ⟨hP⟩)).down.down,
              fun hQ ↦ (e.symm (ULift.up ⟨hQ⟩)).down.down⟩,
   fun h ↦ ⟨⟨fun x ↦ ULift.up ⟨h.mp x.down.down⟩, fun y ↦ ULift.up ⟨h.mpr y.down.down⟩,
              fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩⟩
/-- Propositional extensionality on `Omega.{v}`: logically equivalent elements are equal. -/
@[ext] theorem Omega.ext.{v} {P Q : Omega.{v}} (h : P.Hold ↔ Q.Hold) : P = Q := by
  cases P; cases Q; exact congrArg ULift.up (propext h)
/-- Partial order on `Omega.{v}` ordered by logical implication `P.Hold → Q.Hold`. -/
instance instPartialOrderOmega.{v} : PartialOrder Omega.{v} where
  le P Q := P.Hold → Q.Hold
  le_refl _ := id
  le_trans _ _ _ hPQ hQR hP := hQR (hPQ hP)
  le_antisymm _ _ hPQ hQP := Omega.ext ⟨hPQ, hQP⟩
@[simp] theorem Omega.le_iff.{v} {P Q : Omega.{v}} : (P ≤ Q) ↔ (P.Hold → Q.Hold) := Iff.rfl
/-- Bottom truth value `⊥` in `Omega.{v}`, corresponding to `False`. -/
instance instOrderBotOmega.{v} : OrderBot Omega.{v} where
  bot := ⟨False⟩
  bot_le _ := False.elim
@[simp] theorem Omega.not_hold_bot.{v} : ¬ (⊥ : Omega.{v}).Hold := id
/-- Top truth value `⊤` in `Omega.{v}`, corresponding to `True`. -/
instance instOrderTopOmega.{v} : OrderTop Omega.{v} where
  top := ⟨True⟩
  le_top _ _ := trivial
@[simp] theorem Omega.hold_top.{v} : (⊤ : Omega.{v}).Hold := trivial
/-- `⊥` and `⊤` are distinct in `Omega.{v}`. -/
theorem Omega.bot_ne_top.{v} : (⊥ : Omega.{v}) ≠ ⊤ := fun h ↦
  Omega.not_hold_bot (h ▸ Omega.hold_top)
/-- `Omega.{v}` has at least two distinct elements `⊥` and `⊤`. -/
instance instNontrivialOmega.{v} : Nontrivial Omega.{v} := ⟨⟨⊥, ⊤, Omega.bot_ne_top⟩⟩

/-- Specified contractibility (singleton) data on `X`. -/
structure SingletonData.{u} (X : Sort u) where
  /-- Center of contraction in `X`. -/
  center : X
  /-- Contraction path from `center` to each `x : X`. -/
  central : ∀ x : X, center = x
/-- Convert `SingletonData X` into Mathlib's `Unique X`. -/
@[instance_reducible]
def SingletonData.toUnique.{u} {X : Sort u} (s : SingletonData X) : Unique X :=
  ⟨⟨s.center⟩, fun x ↦ (s.central x).symm⟩
/-- Construct `SingletonData X` from `Unique X`. -/
def SingletonData.ofUnique.{u} {X : Sort u} (u : Unique X) : SingletonData X :=
  ⟨u.default, fun x ↦ (u.uniq x).symm⟩
/-- A type `X` is a singleton (contractible) if it is a subsingleton and nonempty. -/
def IsSingleton.{u} (X : Sort u) : Prop := IsSubsingleton X ∧ Nonempty X
theorem isSingleton_def.{u} (X : Sort u) : IsSingleton X = (IsSubsingleton X ∧ Nonempty X) := rfl
theorem isSingleton_iff_nonempty_singletonData.{u} {X : Sort u} :
    IsSingleton X ↔ Nonempty (SingletonData X) :=
  ⟨fun ⟨hsub, ⟨c⟩⟩ ↦ ⟨⟨c, fun x ↦ hsub c x⟩⟩,
   fun ⟨s⟩ ↦ ⟨fun x y ↦ (s.central x).symm.trans (s.central y), ⟨s.center⟩⟩⟩
theorem isSingleton_iff_nonempty_unique.{u} {X : Sort u} :
    IsSingleton X ↔ Nonempty (Unique X) :=
  isSingleton_iff_nonempty_singletonData.trans
    ⟨fun ⟨s⟩ ↦ ⟨s.toUnique⟩, fun ⟨u⟩ ↦ ⟨SingletonData.ofUnique u⟩⟩
/-- For every `x : X`, `{ y : X // x = y }` is a singleton centered at `⟨x, rfl⟩`. -/
def singletonData_cospan.{u} {X : Type u} (x : X) : SingletonData { y : X // x = y } :=
  ⟨⟨x, rfl⟩, by rintro ⟨y, p⟩; cases p; rfl⟩
/-- Sigma-type formulation of contractibility of `Σ y : X, PLift (x = y)` at `⟨x, ⟨rfl⟩⟩`. -/
def singletonDataSigmaEq.{u} {X : Type u} (x : X) : SingletonData (Σ y : X, PLift (x = y)) :=
  ⟨⟨x, ⟨rfl⟩⟩, by rintro ⟨y, ⟨p⟩⟩; cases p; rfl⟩
/-- Scoped `Unique` instance on `{ y : X // x = y }` centered at `⟨x, rfl⟩`. -/
scoped instance instUniqueSubtypeEq.{u} {X : Type u} (x : X) : Unique { y : X // x = y } :=
  (singletonData_cospan x).toUnique
/-- Type of least roots of a boolean sequence `α : ℕ → Bool`, where `false` encodes `0`. -/
def leastRootType (α : ℕ → Bool) : Type := { n : ℕ // α n = false ∧ ∀ k : ℕ, α k = false → n ≤ k }
/-- The type of least roots of `α : ℕ → Bool` is a subsingleton. -/
instance instSubsingletonLeastRootType (α : ℕ → Bool) : Subsingleton (leastRootType α) :=
  ⟨fun ⟨n, hn₀, hmin_n⟩ ⟨m, hm₀, hmin_m⟩ ↦
    Subtype.ext (Nat.le_antisymm (hmin_n m hm₀) (hmin_m n hn₀))⟩
/-- Arbitrary root subtypes `{ n : ℕ // α n = false }` need not be subsingletons. -/
theorem not_all_rootSubtype_subsingleton :
    ¬ ∀ α : ℕ → Bool, IsSubsingleton { n : ℕ // α n = false } := fun h ↦
  Nat.zero_ne_one (congrArg Subtype.val (h (fun _ ↦ false) ⟨0, rfl⟩ ⟨1, rfl⟩))

/-- A type `X` is a set (0-type / h-set) if all of its identity types are subsingletons. -/
def IsHSet.{u} (X : Type u) : Prop := ∀ x y : X, Subsingleton (PLift (x = y))
theorem isHSet_def.{u} (X : Type u) : IsHSet X = ∀ x y : X, Subsingleton (PLift (x = y)) := rfl
/-- A map `f : X → Y` is (weakly) constant if `f x = f x'` for all `x, x' : X`. -/
def IsConstantMap.{u, v} {X : Sort u} {Y : Sort v} (f : X → Y) : Prop := ∀ x x' : X, f x = f x'
theorem isConstantMap_def.{u, v} {X : Sort u} {Y : Sort v} (f : X → Y) :
    IsConstantMap f = ∀ x x' : X, f x = f x' := rfl

private theorem symm_trans_self_path.{u} {X : Type u} {a b : X} (r : a = b) :
    r.symm.trans r = rfl := by cases r; rfl
/-- Path-induction step of Hedberg's Lemma: every `p : x = y` equals
`(f x rfl).symm.trans (f y p)`, proved strictly by based path induction on `p`. -/
theorem hedbergPathAdjust.{u} {X : Type u} (x : X) (f : ∀ y : X, (x = y) → (x = y))
    {y : X} (p : x = y) : p = (f x rfl).symm.trans (f y p) := by
  cases p; exact (symm_trans_self_path (f x rfl)).symm
/-- Hedberg's Lemma: constant endomaps `f y` on `x = y` force any two paths `p, q : x = y` to be
equal via `p = (f x rfl)⁻¹ ∙ f y p = (f x rfl)⁻¹ ∙ f y q = q`. -/
theorem hedberg_lemma.{u} {X : Type u} (x : X) (f : ∀ y : X, (x = y) → (x = y))
    (hf : ∀ y : X, IsConstantMap (f y)) {y : X} (p q : x = y) : p = q :=
  (hedbergPathAdjust x f p).trans
    ((ap (fun r ↦ (f x rfl).symm.trans r) (hf y p q)).trans (hedbergPathAdjust x f q).symm)
/-- Criterion for `IsHSet X` deduced directly from `hedberg_lemma`. -/
theorem isHSet_of_constant_endo.{u} {X : Type u}
    (f : ∀ x y : X, (x = y) → (x = y)) (hf : ∀ x y : X, IsConstantMap (f x y)) : IsHSet X :=
  fun x _ ↦ ⟨fun ⟨p⟩ ⟨q⟩ ↦ congrArg PLift.up (hedberg_lemma x (f x) (hf x) p q)⟩

/-! ## Closure properties of subsingletons and sets -/

/-- Every subsingleton is a set, proved via `hedberg_lemma`. -/
theorem isHSet_of_isSubsingleton.{u} {X : Type u} (hX : IsSubsingleton X) : IsHSet X :=
  isHSet_of_constant_endo (fun x y _ ↦ hX x y) (fun _ _ _ _ ↦ rfl)
/-- Subsingletons pull back along left-cancellable maps. -/
theorem isSubsingleton_of_isLeftCancellable.{u, v} {X : Sort u} {Y : Sort v} {f : X → Y}
    (hf : IsLeftCancellable f) (hY : IsSubsingleton Y) : IsSubsingleton X :=
  fun x x' ↦ hf (hY (f x) (f x'))
/-- Sets pull back along left-cancellable maps, proved via `hedberg_lemma` on `p ↦ hf (ap f p)`. -/
theorem isHSet_of_isLeftCancellable.{u, v} {X : Type u} {Y : Type v} {f : X → Y}
    (hf : IsLeftCancellable f) (hY : IsHSet Y) : IsHSet X :=
  isHSet_of_constant_endo (fun _ _ p ↦ hf (ap f p))
    (fun x x' p q ↦ congrArg (@hf x x')
      (congrArg PLift.down ((hY (f x) (f x')).elim ⟨ap f p⟩ ⟨ap f q⟩)))
/-- Subsingletons pull back along invertible maps. -/
theorem isSubsingleton_of_invertibleData.{u, v} {X : Sort u} {Y : Sort v} {f : X → Y}
    (hf : InvertibleData f) (hY : IsSubsingleton Y) : IsSubsingleton X :=
  isSubsingleton_of_isLeftCancellable (isLeftCancellable_of_invertibleData hf) hY
/-- Sets pull back along invertible maps. -/
theorem isHSet_of_invertibleData.{u, v} {X : Type u} {Y : Type v} {f : X → Y}
    (hf : InvertibleData f) (hY : IsHSet Y) : IsHSet X :=
  isHSet_of_isLeftCancellable (isLeftCancellable_of_invertibleData hf) hY
/-- Dependent sums of subsingletons over a subsingleton base are subsingletons. -/
theorem subsingleton_sigma.{u, v} {X : Type u} {Y : X → Type v} [Subsingleton X]
    [∀ x, Subsingleton (Y x)] : Subsingleton (Σ x : X, Y x) :=
  ⟨fun w w' ↦ (sigmaEqEquiv w w').symm ⟨Subsingleton.elim w.1 w'.1, Subsingleton.elim _ _⟩⟩
/-- Predicate form of closure of subsingletons under dependent sums. -/
theorem isSubsingleton_sigma.{u, v} {X : Type u} {Y : X → Type v} (hX : IsSubsingleton X)
    (hY : ∀ x, IsSubsingleton (Y x)) : IsSubsingleton (Σ x : X, Y x) := by
  have := isSubsingleton_iff.mp hX; have := fun x ↦ isSubsingleton_iff.mp (hY x)
  exact isSubsingleton_iff.mpr subsingleton_sigma
/-- Dependent sums of sets over a set base are sets, proved via `sigmaEqEquiv`. -/
theorem isHSet_sigma.{u, v} {X : Type u} {Y : X → Type v} (hX : IsHSet X)
    (hY : ∀ x, IsHSet (Y x)) : IsHSet (Σ x : X, Y x) := by
  intro w w'
  have htot : Subsingleton (Σ p : PLift (w.1 = w'.1), PLift (transport Y p.down w.2 = w'.2)) :=
    @subsingleton_sigma _ _ (hX w.1 w'.1) fun p ↦ hY w'.1 (transport Y p.down w.2) w'.2
  refine isSubsingleton_iff.mp (isSubsingleton_of_isLeftCancellable
    (f := fun q : PLift (w = w') ↦
      (⟨⟨(sigmaEqEquiv w w' q.down).1⟩, ⟨(sigmaEqEquiv w w' q.down).2⟩⟩ :
        Σ p : PLift (w.1 = w'.1), PLift (transport Y p.down w.2 = w'.2))) ?_
    (isSubsingleton_iff.mpr htot))
  rintro ⟨q₁⟩ ⟨q₂⟩ hq
  obtain ⟨p₁, r₁⟩ := sigmaEqEquiv w w' q₁; obtain ⟨p₂, r₂⟩ := sigmaEqEquiv w w' q₂
  cases congrArg PLift.down (congrArg Sigma.fst hq); cases Subsingleton.elim r₁ r₂
  exact congrArg PLift.up ((sigmaEqEquiv w w').injective rfl)
/-- Binary products of sets are sets. -/
theorem isHSet_prod.{u, v} {X : Type u} {Y : Type v} (hX : IsHSet X) (hY : IsHSet Y) :
    IsHSet (X × Y) :=
  isHSet_of_invertibleData (f := fun p : X × Y ↦ (⟨p.1, p.2⟩ : Σ _ : X, Y))
    ⟨fun w ↦ (w.1, w.2), fun (_, _) ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩ (isHSet_sigma hX fun _ ↦ hY)
/-- Dependent products of subsingleton families over an arbitrary index sort are subsingletons. -/
theorem subsingleton_pi.{u, v} {X : Sort u} {Y : X → Sort v} [∀ x, Subsingleton (Y x)] :
    Subsingleton (∀ x : X, Y x) := ⟨fun f g ↦ funext fun x ↦ Subsingleton.elim (f x) (g x)⟩
/-- Predicate form of closure of subsingletons under dependent products. -/
theorem isSubsingleton_pi.{u, v} {X : Sort u} {Y : X → Sort v}
    (hY : ∀ x : X, IsSubsingleton (Y x)) : IsSubsingleton (∀ x : X, Y x) := by
  have := fun x ↦ isSubsingleton_iff.mp (hY x); exact isSubsingleton_iff.mpr subsingleton_pi
/-- Dependent products of families of sets over an arbitrary index type are sets. -/
theorem isHSet_pi.{u, v} {X : Type u} {Y : X → Type v} (hY : ∀ x : X, IsHSet (Y x)) :
    IsHSet (∀ x : X, Y x) := fun f g ↦
  let hhom : Subsingleton (∀ x : X, PLift (f x = g x)) :=
    @subsingleton_pi X (fun x ↦ PLift (f x = g x)) fun x ↦ hY x (f x) (g x)
  isSubsingleton_iff.mp (isSubsingleton_of_isLeftCancellable
    (f := fun e : PLift (f = g) ↦ (fun x ↦ ⟨happly e.down x⟩ : ∀ x : X, PLift (f x = g x)))
    (fun ⟨_⟩ ⟨_⟩ he ↦ congrArg PLift.up ((funEqEquivHomotopy f g).injective
      (funext fun x ↦ congrArg PLift.down (congrFun he x))))
    (isSubsingleton_iff.mpr hhom))
/-- Subsingleton criterion: if `X → IsSubsingleton X`, then `X` is a subsingleton. -/
theorem isSubsingleton_of_to_isSubsingleton.{u} {X : Sort u} (h : X → IsSubsingleton X) :
    IsSubsingleton X := fun x y ↦ h x x y
/-- Subsingleton criterion from singleton witness map: `(X → IsSingleton X) → IsSubsingleton X`. -/
theorem isSubsingleton_of_to_isSingleton.{u} {X : Sort u} (h : X → IsSingleton X) :
    IsSubsingleton X := isSubsingleton_of_to_isSubsingleton fun x ↦ (h x).1
/-- Typeclass-valued subsingleton criterion: `(X → Subsingleton X) → Subsingleton X`. -/
theorem subsingleton_of_to_subsingleton.{u} {X : Sort u} (h : X → Subsingleton X) :
    Subsingleton X := ⟨fun x y ↦ (h x).elim x y⟩
/-- Data-level type expressing that `X` is a subsingleton. -/
def IsSubsingletonData.{u} (X : Type u) : Type u := ∀ x y : X, PLift (x = y)
/-- Data-level type expressing that `X` is a set. -/
def IsHSetData.{u} (X : Type u) : Type u := ∀ x y : X, IsSubsingletonData (PLift (x = y))
/-- Being a subsingleton is a property: `IsSubsingletonData X` is a subsingleton. -/
instance instSubsingletonIsSubsingletonData.{u} (X : Type u) :
    Subsingleton (IsSubsingletonData X) :=
  subsingleton_of_to_subsingleton fun h ↦
    let hset : IsHSet X := isHSet_of_isSubsingleton fun x y ↦ (h x y).down
    @subsingleton_pi X _ fun x ↦ @subsingleton_pi X _ fun y ↦ hset x y
/-- Being a singleton is a property: `SingletonData X` is a subsingleton. -/
instance instSubsingletonSingletonData.{u} (X : Sort u) : Subsingleton (SingletonData X) :=
  subsingleton_of_to_subsingleton fun s₀ ↦ by
    have hsub : IsSubsingleton X := fun x y ↦ (s₀.central x).symm.trans (s₀.central y)
    refine ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ?_⟩
    cases hsub c₁ c₂; cases (funext fun _ ↦ Subsingleton.elim _ _ : hc₁ = hc₂); rfl
/-- Being a set is a property: `IsHSetData X` is a subsingleton. -/
instance instSubsingletonIsHSetData.{u} (X : Type u) : Subsingleton (IsHSetData X) :=
  @subsingleton_pi X _ fun _ ↦ @subsingleton_pi X _ fun _ ↦ inferInstance

/-! ## Propositional extensionality and `Omega` as a set -/

/-- Data-level type expressing propositional extensionality for subsingletons in `Type v`. -/
def PropExtType.{v} : Type (v + 1) :=
  ∀ (P Q : Type v) [Subsingleton P] [Subsingleton Q], (P → Q) → (Q → P) → PLift (P = Q)
/-- Propositional extensionality on `Omega.{v}` in terms of maps between decoded types. -/
theorem omega_propExt.{v} {P Q : Omega.{v}} (f : P.El → Q.El) (g : Q.El → P.El) : P = Q :=
  Omega.ext ⟨fun hP ↦ (f (ULift.up ⟨hP⟩)).down.down, fun hQ ↦ (g (ULift.up ⟨hQ⟩)).down.down⟩
/-- Equivalence `(P = Q) ≃ (P.El ≃ Q.El)` for `P, Q : Omega.{v}`. -/
def omegaEqEquivElEquiv.{v} (P Q : Omega.{v}) : (P = Q) ≃ (P.El ≃ Q.El) :=
  ⟨fun p ↦ p ▸ Equiv.refl P.El, fun e ↦ Omega.ext (elEquiv_iff.mp ⟨e⟩),
   fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Equiv.ext fun _ ↦ Subsingleton.elim _ _⟩
@[simp] theorem omegaEqEquivElEquiv_rfl.{v} (P : Omega.{v}) :
    omegaEqEquivElEquiv P P rfl = Equiv.refl P.El := rfl
/-- `Omega.{v}` is a set, proved via `hedberg_lemma` and `omega_propExt`. -/
theorem isHSet_omega.{v} : IsHSet Omega.{v} :=
  isHSet_of_constant_endo
    (fun _ _ p ↦ omega_propExt (transport Omega.El p) (transport Omega.El p.symm))
    fun _ _ p q ↦ congrArg₂ omega_propExt
      (subsingleton_pi.elim (transport Omega.El p) (transport Omega.El q))
      (subsingleton_pi.elim (transport Omega.El p.symm) (transport Omega.El q.symm))
/-- Assuming propositional extensionality `PropExtType.{v}`, `{ P : Type v // IsSubsingleton P }`
is a set, proved via `hedberg_lemma`. -/
theorem isHSet_subtype_subsingleton_of_propExt.{v} (hpe : PropExtType.{v}) :
    IsHSet { P : Type v // IsSubsingleton P } :=
  isHSet_of_constant_endo
    (fun P Q p ↦
      let hP : Subsingleton P.1 := isSubsingleton_iff.mp P.2
      let hQ : Subsingleton Q.1 := isSubsingleton_iff.mp Q.2
      Subtype.ext ((@hpe P.1 Q.1 hP hQ
        (transport Subtype.val p) (transport Subtype.val p.symm)).down))
    fun P Q p q ↦
      let hP : Subsingleton P.1 := isSubsingleton_iff.mp P.2
      let hQ : Subsingleton Q.1 := isSubsingleton_iff.mp Q.2
      have h1 : transport Subtype.val p = transport Subtype.val q :=
        (@subsingleton_pi P.1 (fun _ ↦ Q.1) fun _ ↦ hQ).elim _ _
      have h2 : transport Subtype.val p.symm = transport Subtype.val q.symm :=
        (@subsingleton_pi Q.1 (fun _ ↦ P.1) fun _ ↦ hP).elim _ _
      congrArg Subtype.ext (congrArg PLift.down (congrArg₂ (@hpe P.1 Q.1 hP hQ) h1 h2))
/-- Propositional extensionality `PropExtType.{v}` is a subsingleton assuming function
extensionality. -/
theorem subsingleton_propExtType.{v} : Subsingleton PropExtType.{v} :=
  subsingleton_of_to_subsingleton fun hpe ↦
    ⟨fun h₁ h₂ ↦ funext fun P ↦ funext fun Q ↦ funext fun hP ↦ funext fun hQ ↦
      funext fun f ↦ funext fun g ↦ by
        obtain ⟨e₁⟩ := @h₁ P Q hP hQ f g; obtain ⟨e₂⟩ := @h₂ P Q hP hQ f g
        have hPQ := isHSet_subtype_subsingleton_of_propExt hpe
          ⟨P, isSubsingleton_iff.mpr hP⟩ ⟨Q, isSubsingleton_iff.mpr hQ⟩
        injection hPQ.elim ⟨Subtype.ext e₁⟩ ⟨Subtype.ext e₂⟩ with he'
        exact congrArg PLift.up (congrArg (congrArg Subtype.val) he')⟩

/-! ## Fibers, embeddings, equivalences, subtypes, and retracts -/

/-- The fiber `{ x : X // f x = y }` of a map `f : X → Y` over `y : Y`. -/
def Fiber.{u, v} {X : Sort u} {Y : Sort v} (f : X → Y) (y : Y) : Sort (max 1 u) :=
  { x : X // f x = y }
theorem fiber_def.{u, v} {X : Sort u} {Y : Sort v} (f : X → Y) (y : Y) :
    Fiber f y = { x : X // f x = y } := rfl
/-- Equivalence between `Fiber f y` and `Σ x : X, PLift (f x = y)` for `X : Type u`. -/
def fiberEquivSigma.{u, v} {X : Type u} {Y : Sort v} (f : X → Y) (y : Y) :
    Fiber f y ≃ Σ x : X, PLift (f x = y) :=
  ⟨fun w ↦ ⟨w.1, ⟨w.2⟩⟩, fun w ↦ ⟨w.1, w.2.down⟩, fun _ ↦ rfl, fun ⟨_, ⟨_⟩⟩ ↦ rfl⟩
/-- A map `f : X → Y` is an embedding if all of its fibers are subsingletons. -/
def IsEmbeddingMap.{u, v} {X : Sort u} {Y : Sort v} (f : X → Y) : Prop :=
  ∀ y : Y, Subsingleton (Fiber f y)
theorem isEmbeddingMap_def.{u, v} {X : Sort u} {Y : Sort v} (f : X → Y) :
    IsEmbeddingMap f = ∀ y : Y, Subsingleton (Fiber f y) := rfl
theorem isEmbeddingMap_iff_injective.{u, v} {X : Sort u} {Y : Sort v} {f : X → Y} :
    IsEmbeddingMap f ↔ Function.Injective f :=
  ⟨fun hf x₁ x₂ h ↦ congrArg Subtype.val ((hf (f x₂)).elim ⟨x₁, h⟩ ⟨x₂, rfl⟩),
   fun hf _ ↦ ⟨fun ⟨_, p₁⟩ ⟨_, p₂⟩ ↦ Subtype.ext (hf (p₁.trans p₂.symm))⟩⟩
/-- A map `f : X → Y` is an equivalence if all of its fibers are singletons. -/
def IsEquivMap.{u, v} {X : Sort u} {Y : Sort v} (f : X → Y) : Prop :=
  ∀ y : Y, IsSingleton (Fiber f y)
theorem isEquivMap_def.{u, v} {X : Sort u} {Y : Sort v} (f : X → Y) :
    IsEquivMap f = ∀ y : Y, IsSingleton (Fiber f y) := rfl
/-- Data-level witness that `f : X → Y` is an embedding. -/
def IsEmbeddingData.{u, v} {X : Type u} {Y : Type v} (f : X → Y) : Type (max u v) :=
  ∀ y : Y, IsSubsingletonData (Fiber f y)
/-- Data-level witness that `f : X → Y` is an equivalence. -/
def IsEquivData.{u, v} {X : Sort u} {Y : Sort v} (f : X → Y) : Sort (max 1 u v) :=
  ∀ y : Y, SingletonData (Fiber f y)
/-- Extract `Unique (Fiber f y)` computably from `IsEquivData f`. -/
@[instance_reducible] def IsEquivData.uniqueFiber.{u, v} {X : Sort u} {Y : Sort v} {f : X → Y}
    (hf : IsEquivData f) (y : Y) : Unique (Fiber f y) := (hf y).toUnique
/-- Extract `Unique (Fiber f y)` from `IsEquivMap f`. -/
@[instance_reducible] noncomputable def IsEquivMap.uniqueFiber.{u, v} {X : Sort u} {Y : Sort v}
    {f : X → Y} (hf : IsEquivMap f) (y : Y) : Unique (Fiber f y) :=
  Classical.choice (isSingleton_iff_nonempty_unique.mp (hf y))
/-- Being an embedding is a property: `IsEmbeddingData f` is a subsingleton. -/
instance instSubsingletonIsEmbeddingData.{u, v} {X : Type u} {Y : Type v} (f : X → Y) :
    Subsingleton (IsEmbeddingData f) := @subsingleton_pi Y _ fun _ ↦ inferInstance
/-- Being an equivalence is a property: `IsEquivData f` is a subsingleton. -/
instance instSubsingletonIsEquivData.{u, v} {X : Sort u} {Y : Sort v} (f : X → Y) :
    Subsingleton (IsEquivData f) := @subsingleton_pi Y _ fun _ ↦ inferInstance
/-- Constructive extraction of `InvertibleData f` from `IsEquivData f` without choice. -/
def IsEquivData.toInvertibleData.{u, v} {X : Sort u} {Y : Sort v} {f : X → Y}
    (hf : IsEquivData f) : InvertibleData f :=
  ⟨fun y ↦ (hf y).center.1, fun x ↦ congrArg Subtype.val ((hf (f x)).central ⟨x, rfl⟩),
   fun y ↦ (hf y).center.2⟩
/-- Constructive promotion of `InvertibleData f` to `IsEquivData f`. -/
def InvertibleData.toIsEquivData.{u, v} {X : Sort u} {Y : Sort v} {f : X → Y}
    (hf : InvertibleData f) : IsEquivData f :=
  fun y ↦ ⟨⟨hf.inv y, hf.right_inv y⟩,
    fun ⟨x, p⟩ ↦ Subtype.ext ((ap hf.inv p).symm.trans (hf.left_inv x))⟩
/-- A map `f : X → Y` is an equivalence if and only if it is invertible. -/
theorem isEquivMap_iff_nonempty_invertibleData.{u, v} {X : Sort u} {Y : Sort v} {f : X → Y} :
    IsEquivMap f ↔ Nonempty (InvertibleData f) :=
  ⟨fun hf ↦ ⟨IsEquivData.toInvertibleData fun y ↦
      Classical.choice (isSingleton_iff_nonempty_singletonData.mp (hf y))⟩,
   fun ⟨hf⟩ y ↦ isSingleton_iff_nonempty_singletonData.mpr ⟨hf.toIsEquivData y⟩⟩
/-- Every invertible map is an equivalence. -/
theorem InvertibleData.isEquivMap.{u, v} {X : Sort u} {Y : Sort v} {f : X → Y}
    (hf : InvertibleData f) : IsEquivMap f := isEquivMap_iff_nonempty_invertibleData.mpr ⟨hf⟩
/-- Equivalence between `IsEquivMap f` and `Function.Bijective f`. -/
theorem isEquivMap_iff_bijective.{u, v} {X : Sort u} {Y : Sort v} {f : X → Y} :
    IsEquivMap f ↔ Function.Bijective f :=
  ⟨fun hf ↦ by
    obtain ⟨inv, hleft, hright⟩ := Classical.choice
      (isEquivMap_iff_nonempty_invertibleData.mp hf)
    exact ⟨fun _ _ h ↦ (hleft _).symm.trans ((congrArg inv h).trans (hleft _)),
           fun y ↦ ⟨inv y, hright y⟩⟩,
   fun ⟨hinj, hsurj⟩ y ↦
    ⟨fun ⟨_, p₁⟩ ⟨_, p₂⟩ ↦ Subtype.ext (hinj (p₁.trans p₂.symm)),
     let ⟨x, hx⟩ := hsurj y; ⟨⟨x, hx⟩⟩⟩⟩
/-- Construct an `Equiv` from a map satisfying `IsEquivMap`. -/
noncomputable def equivOfIsEquivMap.{u, v} {X : Sort u} {Y : Sort v} {f : X → Y}
    (hf : IsEquivMap f) : X ≃ Y :=
  (Classical.choice (isEquivMap_iff_nonempty_invertibleData.mp hf)).toEquiv
@[simp] theorem equivOfIsEquivMap_apply.{u, v} {X : Sort u} {Y : Sort v} {f : X → Y}
    (hf : IsEquivMap f) (x : X) : equivOfIsEquivMap hf x = f x := rfl
/-- Embedding criterion: `f` is an embedding iff `@ap X Y f x y` is bijective for all `x, y`. -/
theorem isEmbeddingMap_iff_ap_bijective.{u, v} {X : Sort u} {Y : Sort v} {f : X → Y} :
    IsEmbeddingMap f ↔ ∀ x y : X, Function.Bijective (@ap X Y f x y) :=
  ⟨fun hf x y ↦ ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun q ↦
    ⟨congrArg Subtype.val ((hf (f y)).elim ⟨x, q⟩ ⟨y, rfl⟩), Subsingleton.elim _ _⟩⟩,
   fun hap _ ↦ ⟨fun ⟨x₁, p₁⟩ ⟨x₂, p₂⟩ ↦
    let ⟨q, _⟩ := (hap x₁ x₂).2 (p₁.trans p₂.symm); Subtype.ext q⟩⟩
/-- Embedding criterion in terms of `IsEquivMap` on action-on-paths maps `@ap X Y f x y`. -/
theorem isEmbeddingMap_iff_ap_isEquivMap.{u, v} {X : Sort u} {Y : Sort v} {f : X → Y} :
    IsEmbeddingMap f ↔ ∀ x y : X, IsEquivMap (@ap X Y f x y) :=
  isEmbeddingMap_iff_ap_bijective.trans
    (forall_congr' fun _ ↦ forall_congr' fun _ ↦ isEquivMap_iff_bijective.symm)
/-- The type of embeddings `X ↪ Y` as `{ f : X → Y // IsEmbeddingMap f }`. -/
def EmbeddingType.{u, v} (X : Type u) (Y : Type v) : Type (max u v) :=
  { f : X → Y // IsEmbeddingMap f }
/-- The type of equivalences `X ≃ Y` as `{ f : X → Y // IsEquivMap f }`. -/
def EquivMapType.{u, v} (X : Type u) (Y : Type v) : Type (max u v) := { f : X → Y // IsEquivMap f }
/-- A subtype of `X` in universe `v`, consisting of a carrier and an embedding into `X`. -/
structure SubtypeData.{u, v} (X : Type u) : Type (max (v + 1) u) where
  /-- Underlying carrier type of the subtype. -/
  carrier : Type v
  /-- Witnessing embedding from `carrier` into `X`. -/
  emb : EmbeddingType carrier X
/-- For any family `Y : X → Type v`, `Fiber Sigma.fst x` is equivalent to `Y x`. -/
def fiberSigmaFstEquiv.{u, v} {X : Type u} {Y : X → Type v} (x : X) :
    Fiber (@Sigma.fst X Y) x ≃ Y x where
  toFun w := transport Y w.2 w.1.2
  invFun y := ⟨⟨x, y⟩, rfl⟩
  left_inv := by rintro ⟨⟨x', y'⟩, p⟩; dsimp only at p; cases p; rfl
  right_inv _ := rfl
/-- If `Y : X → Type v` is subsingleton-valued, `Sigma.fst : (Σ x, Y x) → X` is an embedding. -/
theorem isEmbeddingMap_sigma_fst.{u, v} {X : Type u} {Y : X → Type v}
    [∀ x, Subsingleton (Y x)] : IsEmbeddingMap (@Sigma.fst X Y) :=
  fun x ↦ isSubsingleton_iff.mp
    (isSubsingleton_of_invertibleData (InvertibleData.ofEquiv (fiberSigmaFstEquiv x))
      (isSubsingleton_iff.mpr inferInstance))
/-- Bundled `SubtypeData` witness showing `Σ x : X, Y x` is a subtype of `X` for subsingleton-valued
`Y : X → Type v`. -/
def sigmaSubtypeData.{u, v} {X : Type u} (Y : X → Type v) [∀ x, Subsingleton (Y x)] :
    SubtypeData.{u, max u v} X :=
  ⟨Σ x : X, Y x, ⟨Sigma.fst, isEmbeddingMap_sigma_fst⟩⟩
@[simp] theorem sigmaSubtypeData_carrier.{u, v} {X : Type u} (Y : X → Type v)
    [∀ x, Subsingleton (Y x)] : (sigmaSubtypeData Y).carrier = (Σ x : X, Y x) := rfl
@[simp] theorem sigmaSubtypeData_emb_val.{u, v} {X : Type u} (Y : X → Type v)
    [∀ x, Subsingleton (Y x)] (w : Σ x : X, Y x) : (sigmaSubtypeData Y).emb.val w = w.1 := rfl
/-- Two elements of `Σ x : X, Y x` over a subsingleton-valued family `Y` are equal iff their first
components are equal. -/
theorem sigma_eq_iff_fst_eq.{u, v} {X : Type u} {Y : X → Type v} [∀ x, Subsingleton (Y x)]
    {x x' : X} {y : Y x} {y' : Y x'} : (⟨x, y⟩ : Σ x, Y x) = ⟨x', y'⟩ ↔ x = x' :=
  ⟨congrArg Sigma.fst, fun h ↦
    ((isEmbeddingMap_iff_ap_bijective.mp isEmbeddingMap_sigma_fst ⟨x, y⟩ ⟨x', y'⟩).2 h).choose⟩
/-- First projection from `{ x : X // P x }` is an embedding. -/
theorem isEmbeddingMap_subtype_val.{u} {X : Type u} {P : X → Prop} :
    IsEmbeddingMap (@Subtype.val X P) := isEmbeddingMap_iff_injective.mpr Subtype.val_injective
/-- Embeddings `EmbeddingType X Y` form a subtype of `X → Y`. -/
theorem isEmbeddingMap_embeddingType_val.{u, v} {X : Type u} {Y : Type v} :
    IsEmbeddingMap (@Subtype.val (X → Y) IsEmbeddingMap) := isEmbeddingMap_subtype_val
/-- Bundled `SubtypeData` witness exhibiting `EmbeddingType X Y` as a subtype of `X → Y`. -/
def embeddingSubtypeData.{u, v} (X : Type u) (Y : Type v) :
    SubtypeData.{max u v, max u v} (X → Y) :=
  ⟨EmbeddingType X Y, ⟨Subtype.val, isEmbeddingMap_embeddingType_val⟩⟩
@[simp] theorem embeddingSubtypeData_carrier.{u, v} (X : Type u) (Y : Type v) :
    (embeddingSubtypeData X Y).carrier = EmbeddingType X Y := rfl
@[simp] theorem embeddingSubtypeData_emb_val.{u, v} {X : Type u} {Y : Type v}
    (e : EmbeddingType X Y) : (embeddingSubtypeData X Y).emb.val e = e.val := rfl
/-- Equivalences `EquivMapType X Y` form a subtype of `X → Y`. -/
theorem isEmbeddingMap_equivMapType_val.{u, v} {X : Type u} {Y : Type v} :
    IsEmbeddingMap (@Subtype.val (X → Y) IsEquivMap) := isEmbeddingMap_subtype_val
/-- Bundled `SubtypeData` witness exhibiting `EquivMapType X Y` as a subtype of `X → Y`. -/
def equivSubtypeData.{u, v} (X : Type u) (Y : Type v) :
    SubtypeData.{max u v, max u v} (X → Y) :=
  ⟨EquivMapType X Y, ⟨Subtype.val, isEmbeddingMap_equivMapType_val⟩⟩
@[simp] theorem equivSubtypeData_carrier.{u, v} (X : Type u) (Y : Type v) :
    (equivSubtypeData X Y).carrier = EquivMapType X Y := rfl
@[simp] theorem equivSubtypeData_emb_val.{u, v} {X : Type u} {Y : Type v}
    (e : EquivMapType X Y) : (equivSubtypeData X Y).emb.val e = e.val := rfl
/-- Section-retraction data witnessing that `X` is a retract of `Y`. -/
structure SectionRetract.{u, v} (X : Type u) (Y : Type v) : Type (max u v) where
  /-- The section `X → Y`. -/
  sec : X → Y
  /-- The retraction `Y → X`. -/
  ret : Y → X
  /-- Left-inverse identity `ret (sec x) = x`. -/
  ret_sec : ∀ x : X, ret (sec x) = x
@[simp] theorem SectionRetract.ret_sec_apply.{u, v} {X : Type u} {Y : Type v}
    (sr : SectionRetract X Y) (x : X) : sr.ret (sr.sec x) = x := sr.ret_sec x
/-- Predicate asserting that `X` is a retract of `Y`. -/
def IsRetractOf.{u, v} (X : Type u) (Y : Type v) : Prop := Nonempty (SectionRetract X Y)
theorem isRetractOf_def.{u, v} (X : Type u) (Y : Type v) :
    IsRetractOf X Y = Nonempty (SectionRetract X Y) := rfl
/-- Sections to sets are embeddings, proved via `fiberEquivSigma`, `sigma_eq_iff_fst_eq` on the
subsingleton family `x ↦ PLift (sr.sec x = y)`, and left-cancellation by `sr.ret`. -/
theorem SectionRetract.isEmbeddingMap_sec.{u, v} {X : Type u} {Y : Type v}
    (sr : SectionRetract X Y) (hY : IsHSet Y) : IsEmbeddingMap sr.sec := fun y ↦
  let hfib : ∀ x : X, Subsingleton (PLift (sr.sec x = y)) := fun x ↦ hY (sr.sec x) y
  ⟨fun u₁ u₂ ↦ (fiberEquivSigma sr.sec y).injective
    ((@sigma_eq_iff_fst_eq X (fun x ↦ PLift (sr.sec x = y)) hfib u₁.1 u₂.1 ⟨u₁.2⟩ ⟨u₂.2⟩).mpr
      ((sr.ret_sec u₁.1).symm.trans
        ((ap sr.ret (u₁.2.trans u₂.2.symm)).trans (sr.ret_sec u₂.1))))⟩

/-! ## Function extensionality revisited -/

/-- Data-level type expressing official function extensionality in universe `u`. -/
def FunExtIn.{u} : Type (u + 1) :=
  ∀ {X : Type u} {Y : X → Type u} (f g : ∀ x : X, Y x), IsEquivData (@happly X Y f g)
/-- Propositional form of official function extensionality across universes `u, v`. -/
def FunExtProp.{u, v} : Prop :=
  ∀ {X : Type u} {Y : X → Type v} (f g : ∀ x : X, Y x), IsEquivMap (@happly X Y f g)
/-- Data-level equivalence witness for `happly : (f = g) → ∀ x, f x = g x`. -/
def isEquivData_happly.{u, v} {X : Sort u} {Y : X → Sort v} (f g : ∀ x : X, Y x) :
    IsEquivData (@happly X Y f g) :=
  (InvertibleData.ofEquiv (funEqEquivHomotopy f g)).toIsEquivData
/-- The canonical map `happly : (f = g) → ∀ x, f x = g x` is an equivalence. -/
theorem isEquivMap_happly.{u, v} {X : Sort u} {Y : X → Sort v} (f g : ∀ x : X, Y x) :
    IsEquivMap (@happly X Y f g) :=
  (InvertibleData.ofEquiv (funEqEquivHomotopy f g)).isEquivMap
/-- Official function extensionality is logically equivalent to naive function extensionality. -/
theorem funExtProp_iff_naiveFunExt.{u, v} : FunExtProp.{u, v} ↔ NaiveFunExt.{u, v} :=
  ⟨fun hfe _ _ f g h ↦ (Classical.choice
      (isEquivMap_iff_nonempty_invertibleData.mp (hfe f g))).inv h,
   fun hnaive _ _ f g ↦ InvertibleData.isEquivMap
    ⟨hnaive f g, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩
/-- The type `FunExtIn.{u}` expressing official function extensionality is a subsingleton. -/
theorem subsingleton_funExtIn.{u} : Subsingleton FunExtIn.{u} :=
  ⟨fun h₁ h₂ ↦ funext fun _ ↦ funext fun _ ↦ funext fun f ↦ funext fun g ↦
    Subsingleton.elim (h₁ f g) (h₂ f g)⟩
/-- `PLift (IsEquivMap (@happly X Y f g))` is a subsingleton. -/
instance instSubsingletonPliftIsEquivMapHapply.{u, v} {X : Sort u} {Y : X → Sort v}
    (f g : ∀ x : X, Y x) : Subsingleton (PLift (IsEquivMap (@happly X Y f g))) :=
  ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

/-! ## Propositional truncation, images, surjections, and Kraus et al. -/

/-- Propositional truncation of `X : Type u` in `Type u`, realized via `Trunc X`. -/
abbrev PTrunc.{u} (X : Type u) : Type u := Trunc X
/-- Elimination of `Trunc X` into any subsingleton `Q : Type w` in an arbitrary universe `w`. -/
def truncRecSubsingleton.{u, w} {X : Type u} {Q : Type w} [Subsingleton Q] (f : X → Q) :
    Trunc X → Q := Trunc.lift f fun _ _ ↦ Subsingleton.elim _ _
@[simp] theorem truncRecSubsingleton_mk.{u, w} {X : Type u} {Q : Type w} [Subsingleton Q]
    (f : X → Q) (x : X) : truncRecSubsingleton f (Trunc.mk x) = f x := rfl
/-- Uniqueness of factorization of `f : X → Q` through `Trunc.mk` for a subsingleton `Q`. -/
theorem truncRecSubsingleton_unique.{u, w} {X : Type u} {Q : Type w} [Subsingleton Q]
    (f : X → Q) (g : Trunc X → Q) : g = truncRecSubsingleton f :=
  subsingleton_pi.elim g (truncRecSubsingleton f)
/-- Unspecified existence `∃_{x : X} Y(x)`, defined as `Trunc (Σ x : X, Y x)`. -/
def TruncExists.{u, v} {X : Type u} (Y : X → Type v) : Type (max u v) := Trunc (Σ x : X, Y x)
theorem truncExists_def.{u, v} {X : Type u} (Y : X → Type v) :
    TruncExists Y = Trunc (Σ x : X, Y x) := rfl
/-- `TruncExists Y` is a subsingleton. -/
instance instSubsingletonTruncExists.{u, v} {X : Type u} (Y : X → Type v) :
    Subsingleton (TruncExists Y) := inferInstanceAs (Subsingleton (Trunc (Σ x : X, Y x)))
@[simp] theorem nonempty_truncExists_iff.{u, v} {X : Type u} {Y : X → Type v} :
    Nonempty (TruncExists Y) ↔ ∃ x : X, Nonempty (Y x) :=
  ⟨fun ⟨t⟩ ↦ Trunc.ind (β := fun _ ↦ ∃ x, Nonempty (Y x)) (fun ⟨x, y⟩ ↦ ⟨x, ⟨y⟩⟩) t,
   fun ⟨x, ⟨y⟩⟩ ↦ ⟨Trunc.mk ⟨x, y⟩⟩⟩
/-- Distributivity of `Π` over `Σ` (the specified witness equivalence). -/
def piSigmaDistrEquiv.{u, v, w} {X : Type u} {Y : X → Type v} {P : ∀ x : X, Y x → Type w} :
    (∀ x : X, Σ y : Y x, P x y) ≃ (Σ f : ∀ x : X, Y x, ∀ x : X, P x (f x)) :=
  ⟨fun φ ↦ ⟨fun x ↦ (φ x).1, fun x ↦ (φ x).2⟩, fun w x ↦ ⟨w.1 x, w.2 x⟩,
   fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
@[simp] theorem piSigmaDistrEquiv_apply.{u, v, w} {X : Type u} {Y : X → Type v}
    {P : ∀ x : X, Y x → Type w} (φ : ∀ x : X, Σ y : Y x, P x y) :
    piSigmaDistrEquiv φ = ⟨fun x ↦ (φ x).1, fun x ↦ (φ x).2⟩ := rfl
@[simp] theorem piSigmaDistrEquiv_symm_apply.{u, v, w} {X : Type u} {Y : X → Type v}
    {P : ∀ x : X, Y x → Type w} (w : Σ f : ∀ x : X, Y x, ∀ x : X, P x (f x)) (x : X) :
    piSigmaDistrEquiv.symm w x = ⟨w.1 x, w.2 x⟩ := rfl
/-- Type-level predicate expressing that `X : Type u` is inhabited (`Trunc X`). -/
abbrev IsInhabitedType.{u} (X : Type u) : Type u := Trunc X
@[scoped simp] theorem nonempty_trunc_iff.{u} {X : Type u} : Nonempty (Trunc X) ↔ Nonempty X :=
  ⟨fun ⟨t⟩ ↦ Trunc.ind (β := fun _ ↦ Nonempty X) (fun x ↦ ⟨x⟩) t, fun ⟨x⟩ ↦ ⟨Trunc.mk x⟩⟩
/-- The image `im(f) := Σ y : Y, Trunc (Fiber f y)` of a map `f : X → Y`. -/
def MapImage.{u, v} {X : Type u} {Y : Type v} (f : X → Y) : Type (max u v) :=
  Σ y : Y, Trunc (Fiber f y)
theorem mapImage_def.{u, v} {X : Type u} {Y : Type v} (f : X → Y) :
    MapImage f = (Σ y : Y, Trunc (Fiber f y)) := rfl
/-- First projection `im(f) → Y` from the image of `f`. -/
def MapImage.fst.{u, v} {X : Type u} {Y : Type v} {f : X → Y} (w : MapImage f) : Y := w.1
@[simp] theorem MapImage.fst_mk.{u, v} {X : Type u} {Y : Type v} {f : X → Y} (y : Y)
    (h : Trunc (Fiber f y)) : MapImage.fst (f := f) ⟨y, h⟩ = y := rfl
/-- The corestriction `X → MapImage f` sending `x` to `⟨f x, Trunc.mk ⟨x, rfl⟩⟩`. -/
def corestriction.{u, v} {X : Type u} {Y : Type v} (f : X → Y) (x : X) : MapImage f :=
  ⟨f x, Trunc.mk ⟨x, rfl⟩⟩
@[simp] theorem MapImage.fst_corestriction.{u, v} {X : Type u} {Y : Type v} (f : X → Y) (x : X) :
    (corestriction f x).fst = f x := rfl
/-- A map `f : X → Y` is a surjection if all of its fibers are inhabited. -/
def IsSurjection.{u, v} {X : Type u} {Y : Type v} (f : X → Y) : Prop :=
  ∀ y : Y, Nonempty (Trunc (Fiber f y))
theorem isSurjection_def.{u, v} {X : Type u} {Y : Type v} (f : X → Y) :
    IsSurjection f = ∀ y : Y, Nonempty (Trunc (Fiber f y)) := rfl
theorem isSurjection_iff_surjective.{u, v} {X : Type u} {Y : Type v} {f : X → Y} :
    IsSurjection f ↔ Function.Surjective f :=
  forall_congr' fun _ ↦ nonempty_trunc_iff.trans
    ⟨fun ⟨⟨x, hx⟩⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨⟨x, hx⟩⟩⟩
/-- The type of surjections `X ↠ Y` as `{ f : X → Y // IsSurjection f }`. -/
def SurjectionType.{u, v} (X : Type u) (Y : Type v) : Type (max u v) :=
  { f : X → Y // IsSurjection f }
/-- Every corestriction `X → MapImage f` is a surjection. -/
theorem isSurjection_corestriction.{u, v} {X : Type u} {Y : Type v} (f : X → Y) :
    IsSurjection (corestriction f) :=
  fun ⟨_, t⟩ ↦ ⟨truncRecSubsingleton (fun ⟨x, p⟩ ↦ Trunc.mk ⟨x, sigma_eq_iff_fst_eq.mpr p⟩) t⟩
/-- Surjection induction: if `f : X → Y` is a surjection and `P : Y → Type w` is
subsingleton-valued in an arbitrary universe `w`, then `(∀ x, P (f x))` implies `∀ y, P y`. -/
noncomputable def surjection_induction.{u, v, w} {X : Type u} {Y : Type v} {P : Y → Type w}
    {f : X → Y} (hf : IsSurjection f) [∀ y, Subsingleton (P y)] (hP : ∀ x : X, P (f x))
    (y : Y) : P y :=
  truncRecSubsingleton (fun ⟨x, p⟩ ↦ transport P p (hP x)) (Classical.choice (hf y))
/-- Converse of surjection induction instantiated at `y ↦ Trunc (Fiber f y)`. -/
theorem isSurjection_of_induction.{u, v} {X : Type u} {Y : Type v} {f : X → Y}
    (hind : (∀ x : X, Trunc (Fiber f (f x))) → ∀ y : Y, Trunc (Fiber f y)) : IsSurjection f :=
  fun y ↦ ⟨hind (fun x ↦ Trunc.mk ⟨x, rfl⟩) y⟩
/-- The first projection `MapImage.fst : MapImage f → Y` is an embedding. -/
theorem isEmbeddingMap_mapImage_fst.{u, v} {X : Type u} {Y : Type v} (f : X → Y) :
    IsEmbeddingMap (MapImage.fst (f := f)) := isEmbeddingMap_sigma_fst
/-- Every map `f : X → Y` factors through `MapImage f` as `corestriction f` followed by
`MapImage.fst`. -/
theorem factor_through_corestriction.{u, v} {X : Type u} {Y : Type v} (f : X → Y) :
    MapImage.fst ∘ corestriction f = f ∧
      IsSurjection (corestriction f) ∧ IsEmbeddingMap (MapImage.fst (f := f)) :=
  ⟨rfl, isSurjection_corestriction f, isEmbeddingMap_mapImage_fst f⟩
/-- Key step of Kraus–Escardó–Coquand–Altenkirch: if `f : X → Y` is a constant map to a set `Y`,
its image `MapImage f` is a subsingleton. -/
theorem subsingleton_mapImage_of_isConstantMap_to_hset.{u, v} {X : Type u} {Y : Type v}
    {f : X → Y} (hY : IsHSet Y) (hf : IsConstantMap f) : Subsingleton (MapImage f) := by
  refine ⟨fun ⟨y, ty⟩ ⟨y', ty'⟩ ↦ sigma_eq_iff_fst_eq.mpr ?_⟩
  have hsub : Subsingleton (PLift (y = y')) := hY y y'
  exact (@truncRecSubsingleton _ (PLift (y = y')) hsub
    (fun ⟨x, px⟩ ↦ @truncRecSubsingleton _ (PLift (y = y')) hsub
      (fun ⟨x', px'⟩ ↦ ⟨px.symm.trans ((hf x x').trans px')⟩) ty') ty).down
/-- For any constant map `f : X → Y`, `MapImage f` is a subsingleton. -/
theorem subsingleton_mapImage.{u, v} {X : Type u} {Y : Type v} {f : X → Y}
    (hf : IsConstantMap f) : Subsingleton (MapImage f) :=
  subsingleton_mapImage_of_isConstantMap_to_hset (fun _ _ ↦ ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩) hf
/-- Factorization of a constant map `f : X → Y` through `Trunc X` via `MapImage f`. -/
def factorThroughTrunc.{u, v} {X : Type u} {Y : Type v} (f : X → Y) (hf : IsConstantMap f) :
    Trunc X → Y :=
  let _ : Subsingleton (MapImage f) := subsingleton_mapImage hf
  fun t ↦ (truncRecSubsingleton (corestriction f) t).fst
@[simp] theorem factorThroughTrunc_mk.{u, v} {X : Type u} {Y : Type v} (f : X → Y)
    (hf : IsConstantMap f) (x : X) : factorThroughTrunc f hf (Trunc.mk x) = f x := rfl
/-- Uniqueness of the factorization of a constant map `f : X → Y` through `Trunc.mk`. -/
theorem factorThroughTrunc_unique.{u, v} {X : Type u} {Y : Type v} (f : X → Y)
    (hf : IsConstantMap f) (g : Trunc X → Y) (hg : ∀ x : X, g (Trunc.mk x) = f x) :
    g = factorThroughTrunc f hf :=
  funext fun t ↦ Trunc.ind (β := fun t ↦ g t = factorThroughTrunc f hf t) (fun x ↦ hg x) t
/-- Theorem of Kraus–Escardó–Coquand–Altenkirch: every constant map `f : X → Y` to a set `Y`
factors uniquely through `Trunc.mk : X → Trunc X`. -/
theorem constant_map_to_set_factors_through_trunc.{u, v} {X : Type u} {Y : Type v} (f : X → Y)
    (hY : IsHSet Y) (hf : IsConstantMap f) :
    ∃! g : Trunc X → Y, ∀ x : X, g (Trunc.mk x) = f x := by
  have hsub : Subsingleton (MapImage f) := subsingleton_mapImage_of_isConstantMap_to_hset hY hf
  let g₀ : Trunc X → Y := fun t ↦ (@truncRecSubsingleton _ _ hsub (corestriction f) t).fst
  refine ⟨g₀, fun _ ↦ rfl, fun g hg ↦ funext fun t ↦ ?_⟩
  exact (@truncRecSubsingleton X (PLift (g t = g₀ t)) (hY (g t) (g₀ t))
    (fun x ↦ ⟨by cases Subsingleton.elim t (Trunc.mk x); exact hg x⟩) t).down

end Papers.arxiv_2301_12405
