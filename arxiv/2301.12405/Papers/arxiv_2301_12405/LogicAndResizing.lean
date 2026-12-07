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

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Logic.Small.Defs
public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2301_12405.FoundationsBasic

/-!
# Logic, Decidability, Univalent Universes, Smallness, and Resizing

Chapter 2, Sections 2.7–2.10 (`mainmatter/univalent-foundations.tex`, lines 1289–2061) of
Tom de Jong, *Domain Theory in Constructive and Predicative Univalent Foundations*
(`arXiv:2301.12405v8`), formalized under standard Lean axioms.

## Main declarations

- `TruncOr`, `TypeNot`, `Powerset`, `MemPowerset`, `unionPowerset`, `interPowerset`,
  `emptyPowerset`, `singletonPowerset`, `SubsetInclusion`, `powersetOrderIsoSet`, `DecidableType`,
  `WeaklyDecidableType`, `HasDecidableEqType`, `hedberg_theorem`, `IsSemidecidable`,
  `IsNonemptyType`, `OmegaNotNot`, `ExcludedMiddleType`, `WeakExcludedMiddleType`, `LPOType`.
- `tarskiIdToEquiv`, `IsUnivalentTarski`, `isUnivalentTarski_omega`, `IsUniverseEmbedding`,
  `SmallTypeData`, `LocallySmallData`, `IsLocallySmallEq`, `TarskiSmallData`, `IsSmallMap`,
  `smallTypeData_of_retract`, `PropositionalResizing`, `OmegaResizing`, `OmegaNotNotResizing`.

## Source correspondence

- §2.7.1 (`def:powerset`, `powerset-is-set`) → `Powerset`, `isHSet_powerset`,
  `unionPowerset`, `interPowerset`, `emptyPowerset`, `singletonPowerset`, `powersetOrderIsoSet`
- §2.7.2 (`item:decidable`, `decidable-iff`, `Hedberg-Theorem`, `semidecidable-criterion`) →
  `DecidableType`, `WeaklyDecidableType`, `HasDecidableEqType`, `hedberg_theorem`,
  `isSemidecidable_iff_exists_nat_vec`
- §2.7.3 (`Nonemptiness`, `def:(w)em`, `em-and-wem-equivalent-formulations`, `def:LPO`,
  `def:axiom-of-choice`) → `IsNonemptyType`, `OmegaNotNot`, `ExcludedMiddleType`,
  `excludedMiddle_tfae_1_to_6`, `weakExcludedMiddleTypeEquivEqBotOrTop`,
  `weakExcludedMiddleTypeEquivDecEq`, `weakExcludedMiddleTypeEquivTwoToOmegaNotNot`,
  `lpoProp_iff_semidecidable_decidable`, `AxiomOfChoiceIn`, `CountableChoiceIn`
- §2.8 (`def:univalence`, `univalent-iff-contractibility`, `universe-embeddings-are-embeddings`,
  `lift-is-embedding`) → `IsUnivalentTarski`, `isUnivalentTarski_omega`,
  `TarskiPathSpaceCode`, `TarskiSigmaCode`, `nonDepFunExt_of_isUnivalentTarski`,
  `depFunExt_of_isUnivalentTarski`, `propExt_and_funExt_of_isUnivalentTarski`,
  `omega_depFunExt`, `isUnivalentTarski_iff_singleton`,
  `isEmbeddingMap_of_isUniverseEmbedding`, `isEmbeddingMap_omegaLift`
- §2.9 (`def:smallness`, `is-small-is-prop`, `is-small-univalence`, `small-maps-lemmas`,
  `is-small-retract`) →
  `SmallTypeData`, `IsLocallySmallEq`, `subsingleton_tarskiSmall_iff_univalent`,
  `not_isUnivalentTarski_universal`, `not_tarskiSmall_omegaNotNot_of_isUnivalentTarski`,
  `small_iff_isSmallMap_to_punit`, `isSmallMap_iff_small_domain`, `smallTypeData_of_retract`
- §2.10 (`item-prop-res`, `Omega-prop-resizing-iff`, `em-implies-Omegaresizing`) →
  `PropositionalResizing`, `OmegaResizing`, `OmegaNotNotResizing`,
  `propositionalResizing_of_omegaResizing`, `omegaResizingData_of_propositionalResizingData`,
  `omegaResizingData_of_excludedMiddle`, `omegaNotNotResizingData_of_weakExcludedMiddle`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12405

/-! ## Subsingleton logic, subsets, and powersets -/

/-- Logical disjunction `X ∨ Y` as the propositional truncation `Trunc (X ⊕ Y)`. -/
def TruncOr.{u, v} (X : Type u) (Y : Type v) : Type (max u v) := Trunc (X ⊕ Y)
/-- `TruncOr X Y` is a subsingleton. -/
instance instSubsingletonTruncOr.{u, v} (X : Type u) (Y : Type v) : Subsingleton (TruncOr X Y) :=
  inferInstanceAs (Subsingleton (Trunc (X ⊕ Y)))
@[simp] theorem nonempty_truncOr_iff.{u, v} {X : Type u} {Y : Type v} :
    Nonempty (TruncOr X Y) ↔ Nonempty X ∨ Nonempty Y :=
  ⟨fun h ↦ match nonempty_trunc_iff.mp h with
    | ⟨Sum.inl x⟩ => Or.inl ⟨x⟩ | ⟨Sum.inr y⟩ => Or.inr ⟨y⟩,
   fun | Or.inl ⟨x⟩ => ⟨Trunc.mk (Sum.inl x)⟩ | Or.inr ⟨y⟩ => ⟨Trunc.mk (Sum.inr y)⟩⟩
/-- Type-theoretic negation `¬X := X → PEmpty.{1}` valued in the lowest empty type. -/
def TypeNot.{u} (X : Type u) : Type u := X → PEmpty.{1}
/-- The negation `TypeNot X` of any type `X` is a subsingleton. -/
instance instSubsingletonTypeNot.{u} (X : Type u) : Subsingleton (TypeNot X) := subsingleton_pi
@[simp] theorem nonempty_typeNot_iff.{u} {X : Type u} : Nonempty (TypeNot X) ↔ IsEmpty X :=
  ⟨fun ⟨f⟩ ↦ ⟨fun x ↦ PEmpty.elim (f x)⟩, fun ⟨h⟩ ↦ ⟨fun x ↦ False.elim (h x)⟩⟩
/-- The `t`-powerset `X → Omega.{t}` of `t`-valued subsets of `X : Type u`. -/
def Powerset.{t, u} (X : Type u) : Type (max u (t + 1)) := X → Omega.{t}
/-- Membership truth value `x ∈ A` of `x : X` in `A : Powerset.{t, u} X`, defined as `A x`. -/
def MemPowerset.{t, u} {X : Type u} (x : X) (A : Powerset.{t, u} X) : Omega.{t} := A x
@[simp] theorem memPowerset_eq.{t, u} {X : Type u} (x : X) (A : Powerset.{t, u} X) :
    MemPowerset x A = A x := rfl
/-- Extensionality for `t`-valued subsets: pointwise logically equivalent subsets are equal. -/
@[ext] theorem Powerset.ext.{t, u} {X : Type u} {A B : Powerset.{t, u} X}
    (h : ∀ x : X, (A x).Hold ↔ (B x).Hold) : A = B := funext fun x ↦ Omega.ext (h x)
/-- The `t`-powerset of any type `X` is a set (`IsHSet`). -/
theorem isHSet_powerset.{t, u} {X : Type u} : IsHSet (Powerset.{t, u} X) :=
  isHSet_pi fun _ ↦ isHSet_omega
/-- Binary union `x ↦ (x ∈ A) ∨ (x ∈ B)` of `t`-valued subsets of `X`. -/
def unionPowerset.{t, u} {X : Type u} (A B : Powerset.{t, u} X) : Powerset.{t, u} X :=
  fun x ↦ Omega.ofSubsingleton (TruncOr (A x).El (B x).El)
@[simp] theorem hold_unionPowerset.{t, u} {X : Type u} (A B : Powerset.{t, u} X) (x : X) :
    (unionPowerset A B x).Hold ↔ (A x).Hold ∨ (B x).Hold := by simp [unionPowerset]
/-- Binary intersection `x ↦ (x ∈ A) × (x ∈ B)` of `t`-valued subsets of `X`. -/
def interPowerset.{t, u} {X : Type u} (A B : Powerset.{t, u} X) : Powerset.{t, u} X :=
  fun x ↦ Omega.ofSubsingleton ((A x).El × (B x).El)
@[simp] theorem hold_interPowerset.{t, u} {X : Type u} (A B : Powerset.{t, u} X) (x : X) :
    (interPowerset A B x).Hold ↔ (A x).Hold ∧ (B x).Hold := by simp [interPowerset, nonempty_prod]
/-- The empty `t`-valued subset `x ↦ ⊥` of `X`. -/
def emptyPowerset.{t, u} {X : Type u} : Powerset.{t, u} X := fun _ ↦ ⊥
@[simp] theorem not_hold_emptyPowerset.{t, u} {X : Type u} (x : X) : ¬ (emptyPowerset.{t} x).Hold :=
  id
/-- The singleton `t`-valued subset `{x}` of `X`, mapping `y` to `Omega.mkProp (x = y)`. -/
def singletonPowerset.{t, u} {X : Type u} (x : X) : Powerset.{t, u} X := fun y ↦ ⟨x = y⟩
@[simp] theorem hold_singletonPowerset.{t, u} {X : Type u} (x y : X) :
    (singletonPowerset.{t, u} x y).Hold ↔ x = y := Iff.rfl
/-- Cross-universe subset inclusion `A ⊆ B` between a `t`-valued subset and a `w`-valued subset. -/
def SubsetInclusion.{t, w, u} {X : Type u} (A : Powerset.{t, u} X) (B : Powerset.{w, u} X) : Prop :=
  ∀ x : X, (A x).Hold → (B x).Hold
/-- Pointwise inclusion `PartialOrder` on `Powerset.{t, u} X`. -/
instance instPartialOrderPowerset.{t, u} {X : Type u} : PartialOrder (Powerset.{t, u} X) where
  le := SubsetInclusion; le_refl _ _ := id; le_trans _ _ _ hAB hBC x hA := hBC x (hAB x hA)
  le_antisymm _ _ hAB hBA := Powerset.ext fun x ↦ ⟨hAB x, hBA x⟩
@[simp] theorem Powerset.le_iff.{t, u} {X : Type u} {A B : Powerset.{t, u} X} :
    (A ≤ B) ↔ ∀ x : X, (A x).Hold → (B x).Hold := Iff.rfl
/-- Least element `⊥ = emptyPowerset` on `Powerset.{t, u} X`. -/
instance instOrderBotPowerset.{t, u} {X : Type u} : OrderBot (Powerset.{t, u} X) where
  bot := emptyPowerset; bot_le _ _ := False.elim
/-- Greatest element `⊤ = (fun _ ↦ ⊤)` on `Powerset.{t, u} X`. -/
instance instOrderTopPowerset.{t, u} {X : Type u} : OrderTop (Powerset.{t, u} X) where
  top _ := ⊤; le_top _ _ _ := trivial
/-- Canonical order isomorphism `Powerset.{t, u} X ≃o Set X`. -/
def powersetOrderIsoSet.{t, u} (X : Type u) : Powerset.{t, u} X ≃o Set X :=
  ⟨⟨fun A ↦ { x : X | (A x).Hold }, fun S x ↦ Omega.mkProp.{t} (x ∈ S),
    fun _ ↦ Powerset.ext fun _ ↦ Iff.rfl, fun _ ↦ Set.ext fun _ ↦ Iff.rfl⟩, Iff.rfl⟩
@[simp] theorem mem_powersetOrderIsoSet.{t, u} {X : Type u} (A : Powerset.{t, u} X) (x : X) :
    x ∈ powersetOrderIsoSet.{t, u} X A ↔ (A x).Hold := Iff.rfl
@[simp] theorem powersetOrderIsoSet_symm_hold.{t, u} {X : Type u} (S : Set X) (x : X) :
    ((powersetOrderIsoSet.{t, u} X).symm S x).Hold ↔ x ∈ S := Iff.rfl

/-! ## Decidability, Hedberg's Theorem, and semidecidability -/

/-- Type-level decidability `X ⊕ TypeNot X` of `X : Type u`. -/
def DecidableType.{u} (X : Type u) : Type u := X ⊕ TypeNot X
/-- Decidability of a subsingleton type `P` is itself a subsingleton. -/
instance instSubsingletonDecidableType.{u} (P : Type u) [Subsingleton P] :
    Subsingleton (DecidableType P) := ⟨fun
  | Sum.inl p₁, Sum.inl p₂ => congrArg Sum.inl (Subsingleton.elim p₁ p₂)
  | Sum.inl p, Sum.inr np | Sum.inr np, Sum.inl p => PEmpty.elim (np p)
  | Sum.inr f₁, Sum.inr f₂ => congrArg Sum.inr (Subsingleton.elim f₁ f₂)⟩
/-- Type-level weak decidability `TypeNot (TypeNot X) ⊕ TypeNot X` of `X : Type u`. -/
def WeaklyDecidableType.{u} (X : Type u) : Type u := TypeNot (TypeNot X) ⊕ TypeNot X
/-- Weak decidability of any type `X` is a subsingleton. -/
instance instSubsingletonWeaklyDecidableType.{u} (X : Type u) :
    Subsingleton (WeaklyDecidableType X) := ⟨fun
  | Sum.inl f₁, Sum.inl f₂ => congrArg Sum.inl (Subsingleton.elim f₁ f₂)
  | Sum.inl nnx, Sum.inr nx | Sum.inr nx, Sum.inl nnx => PEmpty.elim (nnx nx)
  | Sum.inr g₁, Sum.inr g₂ => congrArg Sum.inr (Subsingleton.elim g₁ g₂)⟩
/-- Type-level decidable equality `∀ x y : X, DecidableType (PLift (x = y))` on `X : Type u`. -/
def HasDecidableEqType.{u} (X : Type u) : Type u := ∀ x y : X, DecidableType (PLift (x = y))
/-- Constructive equivalence between `HasDecidableEqType X` and Mathlib's `DecidableEq X`. -/
def hasDecidableEqTypeEquivDecidableEq.{u} (X : Type u) : HasDecidableEqType X ≃ DecidableEq X :=
  ⟨fun h x y ↦ match h x y with
     | Sum.inl ⟨p⟩ => isTrue p | Sum.inr np => isFalse fun p ↦ PEmpty.elim (np ⟨p⟩),
   fun d x y ↦ match d x y with
     | isTrue p => Sum.inl ⟨p⟩ | isFalse np => Sum.inr fun ⟨p⟩ ↦ False.elim (np p),
   fun h ↦ funext fun x ↦ funext fun y ↦ by
     cases hxy : h x y with
     | inl p => obtain ⟨p⟩ := p; simp only [hxy]; rfl
     | inr _ => simp only [hxy]; exact congrArg Sum.inr (Subsingleton.elim _ _),
   fun d ↦ funext fun x ↦ funext fun y ↦ by cases dxy : d x y <;> simp [dxy]⟩
/-- `PEmpty` has decidable equality. -/
def hasDecidableEqType_pempty.{u} : HasDecidableEqType PEmpty.{u + 1} := fun x ↦ PEmpty.elim x
/-- `PUnit` has decidable equality. -/
def hasDecidableEqType_punit.{u} : HasDecidableEqType PUnit.{u + 1} := fun _ _ ↦ Sum.inl ⟨rfl⟩
/-- `ℕ` has decidable equality. -/
def hasDecidableEqType_nat : HasDecidableEqType ℕ :=
  (hasDecidableEqTypeEquivDecidableEq ℕ).symm inferInstance
/-- Decidability transfers across maps `f : X → Y` and `g : Y → X` in both directions. -/
def decidableType_of_maps.{u, v} {X : Type u} {Y : Type v} (f : X → Y) (g : Y → X) :
    DecidableType X → DecidableType Y
  | Sum.inl x => Sum.inl (f x) | Sum.inr nx => Sum.inr fun y ↦ nx (g y)
private theorem hedbergEndo.{u} {X : Type u} (hdec : HasDecidableEqType X) (x y : X) (q : x = y) :
    x = y := match hdec x y with | Sum.inl p => p.down | Sum.inr np => PEmpty.elim (np ⟨q⟩)
private theorem isConstantMap_hedbergEndo.{u} {X : Type u} (hdec : HasDecidableEqType X) (x y : X) :
    IsConstantMap (hedbergEndo hdec x y) :=
  fun q _ ↦ match hdec x y with | Sum.inl _ => rfl | Sum.inr np => PEmpty.elim (np ⟨q⟩)
/-- Hedberg's Theorem: every type with decidable equality is a set, proved via `hedberg_lemma`. -/
theorem hedberg_theorem.{u} {X : Type u} (hdec : HasDecidableEqType X) : IsHSet X :=
  isHSet_of_constant_endo (hedbergEndo hdec) (isConstantMap_hedbergEndo hdec)
/-- Having decidable equality is a property: `HasDecidableEqType X` is a subsingleton. -/
instance instSubsingletonHasDecidableEqType.{u} (X : Type u) :
    Subsingleton (HasDecidableEqType X) := subsingleton_of_to_subsingleton fun hdec ↦
  let _ : ∀ x y : X, Subsingleton (PLift (x = y)) := hedberg_theorem hdec
  @subsingleton_pi X _ fun _ ↦ @subsingleton_pi X _ fun _ ↦ inferInstance
/-- A proposition `P : Omega.{u}` is semidecidable if `∃ α : ℕ → Bool, P.Hold ↔ ∃ n, α n = true`. -/
def IsSemidecidable.{u} (P : Omega.{u}) : Prop := ∃ α : ℕ → Bool, P.Hold ↔ ∃ n : ℕ, α n = true
/-- `Trunc`-valued witness of semidecidability of `P : Omega.{u}`. -/
def SemidecidableData.{u} (P : Omega.{u}) : Type := Trunc { α : ℕ → Bool // P.Hold ↔ ∃ n, α n }
/-- `SemidecidableData P` is a subsingleton. -/
instance instSubsingletonSemidecidableData.{u} (P : Omega.{u}) :
    Subsingleton (SemidecidableData P) := inferInstanceAs (Subsingleton (Trunc _))
@[simp] theorem nonempty_semidecidableData_iff.{u} {P : Omega.{u}} :
    Nonempty (SemidecidableData P) ↔ IsSemidecidable P :=
  ⟨fun h ↦ let ⟨⟨α, hα⟩⟩ := nonempty_trunc_iff.mp h; ⟨α, hα⟩, fun ⟨α, hα⟩ ↦ ⟨Trunc.mk ⟨α, hα⟩⟩⟩
/-- Every decidable proposition `P : Omega.{u}` is semidecidable via a constant sequence. -/
theorem isSemidecidable_of_decidable.{u} {P : Omega.{u}} : DecidableType P.El → IsSemidecidable P
  | Sum.inl p => ⟨fun _ ↦ true, ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ p.down.down⟩⟩
  | Sum.inr np => ⟨fun _ ↦ false,
      ⟨fun hP ↦ PEmpty.elim (np (ULift.up ⟨hP⟩)), fun ⟨_, hn⟩ ↦ Bool.noConfusion hn⟩⟩
private def natVecSuccEquiv : ∀ k : ℕ, (Fin (k + 1) → ℕ) ≃ ℕ
  | 0 => ⟨fun v ↦ v 0, fun n _ ↦ n, fun v ↦ funext fun i ↦
      congrArg v (Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.2)).symm), fun _ ↦ rfl⟩
  | k + 1 => ⟨fun v ↦ Nat.pairEquiv (v 0, natVecSuccEquiv k (fun i ↦ v i.succ)),
     fun n ↦ Fin.cases (Nat.pairEquiv.symm n).1
       (fun i ↦ (natVecSuccEquiv k).symm (Nat.pairEquiv.symm n).2 i),
     fun v ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp,
     fun n ↦ by simp only [Fin.cases_zero, Fin.cases_succ, Equiv.apply_symm_apply, Prod.mk.eta]⟩
/-- Semidecidability criterion via decidable predicates on `Fin k → ℕ`. -/
theorem isSemidecidable_iff_exists_nat_vec.{u} {P : Omega.{u}} : IsSemidecidable P ↔
    ∃ (k : ℕ) (Q : (Fin k → ℕ) → Prop) (_ : DecidablePred Q), P.Hold ↔ ∃ v : Fin k → ℕ, Q v := by
  refine ⟨fun ⟨α, hα⟩ ↦ ⟨1, fun v ↦ α (v 0) = true, inferInstance, hα.trans
    ⟨fun ⟨n, hn⟩ ↦ ⟨fun _ ↦ n, hn⟩, fun ⟨v, hv⟩ ↦ ⟨v 0, hv⟩⟩⟩, ?_⟩
  rintro ⟨_ | k, Q, hQ, hiff⟩
  · exact ⟨fun _ ↦ @decide (Q Fin.elim0) (hQ Fin.elim0), hiff.trans
      ⟨fun ⟨v, hv⟩ ↦ ⟨0, decide_eq_true_iff.mpr (Subsingleton.elim v Fin.elim0 ▸ hv)⟩,
       fun ⟨_, hn⟩ ↦ ⟨Fin.elim0, decide_eq_true_iff.mp hn⟩⟩⟩
  · let e := natVecSuccEquiv k
    exact ⟨fun n ↦ @decide (Q (e.symm n)) (hQ (e.symm n)), hiff.trans
      ⟨fun ⟨v, hv⟩ ↦ ⟨e v, decide_eq_true_iff.mpr (by simpa using hv)⟩,
       fun ⟨n, hn⟩ ↦ ⟨e.symm n, decide_eq_true_iff.mp hn⟩⟩⟩

/-! ## Constructivity, `¬¬`-stability, excluded middle, LPO, and choice -/

/-- Double-negation nonemptiness `¬¬X := TypeNot (TypeNot X)` of a type `X : Type u`. -/
def IsNonemptyType.{u} (X : Type u) : Type u := TypeNot (TypeNot X)
/-- `IsNonemptyType X` is a subsingleton. -/
instance instSubsingletonIsNonemptyType.{u} (X : Type u) : Subsingleton (IsNonemptyType X) :=
  inferInstanceAs (Subsingleton (TypeNot (TypeNot X)))
@[simp] theorem nonempty_isNonemptyType_iff_not_isEmpty.{u} {X : Type u} :
    Nonempty (IsNonemptyType X) ↔ ¬ IsEmpty X :=
  ⟨fun ⟨nnx⟩ ⟨h⟩ ↦ PEmpty.elim (nnx fun x ↦ False.elim (h x)),
   fun h ↦ ⟨fun nx ↦ False.elim (h ⟨fun x ↦ PEmpty.elim (nx x)⟩)⟩⟩
/-- Every inhabited type (`Trunc X`) is nonempty (`IsNonemptyType X`) without choice. -/
def isNonemptyType_of_trunc.{u} {X : Type u} : Trunc X → IsNonemptyType X :=
  truncRecSubsingleton fun x f ↦ f x
/-- A type `X : Type u` is `¬¬`-stable if `IsNonemptyType X → X`. -/
def IsNotNotStable.{u} (X : Type u) : Type u := IsNonemptyType X → X
/-- When `X` is a subsingleton, `IsNotNotStable X` is a subsingleton. -/
instance instSubsingletonIsNotNotStable.{u} (X : Type u) [Subsingleton X] :
    Subsingleton (IsNotNotStable X) := subsingleton_pi
/-- The classifier of `¬¬`-stable propositions in universe `u`, living in `Type (u + 1)`. -/
def OmegaNotNot.{u} : Type (u + 1) := { P : Omega.{u} // Nonempty (IsNotNotStable P.El) }
/-- Underlying `Prop` truth value of `P : OmegaNotNot.{u}`. -/
def OmegaNotNot.Hold.{u} (P : OmegaNotNot.{u}) : Prop := P.1.Hold
/-- Underlying decoded subsingleton type in `Type u` of `P : OmegaNotNot.{u}`. -/
def OmegaNotNot.El.{u} (P : OmegaNotNot.{u}) : Type u := P.1.El
/-- Decoded `P.El` of `P : OmegaNotNot.{u}` is a subsingleton. -/
instance instSubsingletonOmegaNotNotEl.{u} (P : OmegaNotNot.{u}) : Subsingleton P.El :=
  inferInstanceAs (Subsingleton P.1.El)
/-- Computable extraction of `IsNotNotStable P.El` from `P : OmegaNotNot.{u}` without choice. -/
def OmegaNotNot.elim.{u} (P : OmegaNotNot.{u}) : IsNotNotStable P.El :=
  fun nnp ↦ ULift.up ⟨let ⟨s⟩ := P.2; (s nnp).down.down⟩
/-- Construct `OmegaNotNot.{u}` from `P : Omega.{u}` and `¬¬ P.Hold → P.Hold` without choice. -/
def OmegaNotNot.mkOfNotNot.{u} (P : Omega.{u}) (h : ¬¬ P.Hold → P.Hold) : OmegaNotNot.{u} :=
  ⟨P, ⟨fun nnp ↦ ULift.up ⟨h fun hP ↦ PEmpty.elim (nnp fun x ↦ False.elim (hP x.down.down))⟩⟩⟩
/-- Propositional extensionality on `OmegaNotNot.{u}`. -/
@[ext] theorem OmegaNotNot.ext.{u} {P Q : OmegaNotNot.{u}} (h : P.Hold ↔ Q.Hold) : P = Q :=
  Subtype.ext (Omega.ext h)
/-- `OmegaNotNot.{u}` is a set (`IsHSet`). -/
theorem isHSet_omegaNotNot.{u} : IsHSet OmegaNotNot.{u} :=
  isHSet_of_isLeftCancellable Subtype.val_injective isHSet_omega
/-- Partial order on `OmegaNotNot.{u}` induced by logical implication. -/
instance instPartialOrderOmegaNotNot.{u} : PartialOrder OmegaNotNot.{u} where
  le P Q := P.Hold → Q.Hold; le_refl _ := id; le_trans _ _ _ hPQ hQR hP := hQR (hPQ hP)
  le_antisymm _ _ hPQ hQP := OmegaNotNot.ext ⟨hPQ, hQP⟩
@[simp] theorem OmegaNotNot.le_iff.{u} {P Q : OmegaNotNot.{u}} : (P ≤ Q) ↔ (P.Hold → Q.Hold) := .rfl
/-- Least element `⊥` of `OmegaNotNot.{u}`. -/
instance instOrderBotOmegaNotNot.{u} : OrderBot OmegaNotNot.{u} where
  bot := ⟨⊥, ⟨fun nnp ↦ PEmpty.elim (nnp fun x ↦ False.elim x.down.down)⟩⟩; bot_le _ := False.elim
@[simp] theorem OmegaNotNot.not_hold_bot.{u} : ¬ (⊥ : OmegaNotNot.{u}).Hold := id
/-- Greatest element `⊤` of `OmegaNotNot.{u}`. -/
instance instOrderTopOmegaNotNot.{u} : OrderTop OmegaNotNot.{u} where
  top := ⟨⊤, ⟨fun _ ↦ ULift.up ⟨trivial⟩⟩⟩; le_top _ _ := trivial
@[simp] theorem OmegaNotNot.hold_top.{u} : (⊤ : OmegaNotNot.{u}).Hold := trivial
/-- `⊥` and `⊤` are distinct in `OmegaNotNot.{u}`. -/
theorem OmegaNotNot.bot_ne_top.{u} : (⊥ : OmegaNotNot.{u}) ≠ ⊤ :=
  fun h ↦ OmegaNotNot.not_hold_bot (h ▸ OmegaNotNot.hold_top.{u})
/-- `OmegaNotNot.{u}` has at least two distinct elements `⊥` and `⊤`. -/
instance instNontrivialOmegaNotNot.{u} : Nontrivial OmegaNotNot.{u} :=
  ⟨⟨⊥, ⊤, OmegaNotNot.bot_ne_top⟩⟩
/-- Excluded middle in universe `u` as a subsingleton type `∀ P : Omega.{u}, DecidableType P.El`. -/
def ExcludedMiddleType.{u} : Type (u + 1) := ∀ P : Omega.{u}, DecidableType P.El
/-- `ExcludedMiddleType.{u}` is a subsingleton. -/
instance instSubsingletonExcludedMiddleType.{u} : Subsingleton ExcludedMiddleType.{u} :=
  subsingleton_pi
/-- Propositional form of excluded middle for arbitrary subsingleton types in `Type u`. -/
def ExcludedMiddlePropIn.{u} : Prop := ∀ P : Type u, Subsingleton P → Nonempty (DecidableType P)
/-- Weak excluded middle in universe `u` as `∀ P : Omega.{u}, WeaklyDecidableType P.El`. -/
def WeakExcludedMiddleType.{u} : Type (u + 1) := ∀ P : Omega.{u}, WeaklyDecidableType P.El
/-- `WeakExcludedMiddleType.{u}` is a subsingleton. -/
instance instSubsingletonWeakExcludedMiddleType.{u} : Subsingleton WeakExcludedMiddleType.{u} :=
  subsingleton_pi
/-- Type-level statement `(ii)` that every `P : Omega.{u}` equals `⊥` or `⊤`. -/
def OmegaEqBotOrTop.{u} : Type (u + 1) := ∀ P : Omega.{u}, PLift (P = ⊥) ⊕ PLift (P = ⊤)
/-- `OmegaEqBotOrTop.{u}` is a subsingleton. -/
instance instSubsingletonOmegaEqBotOrTop.{u} : Subsingleton OmegaEqBotOrTop.{u} :=
  ⟨fun f g ↦ funext fun P ↦ match f P, g P with
    | Sum.inl ⟨_⟩, Sum.inl ⟨_⟩ | Sum.inr ⟨_⟩, Sum.inr ⟨_⟩ => rfl
    | Sum.inl ⟨p₁⟩, Sum.inr ⟨p₂⟩ => False.elim (Omega.bot_ne_top (p₁.symm.trans p₂))
    | Sum.inr ⟨p₁⟩, Sum.inl ⟨p₂⟩ => False.elim (Omega.bot_ne_top (p₂.symm.trans p₁))⟩
/-- Canonical inclusion `TwoType.{v} → Omega.{u}` sending `0 ↦ ⊥` and `1 ↦ ⊤`. -/
def twoToOmega.{v, u} : TwoType.{v} → Omega.{u} | Sum.inl _ => ⊥ | Sum.inr _ => ⊤
@[simp] theorem twoToOmega_twoZero.{v, u} : twoToOmega.{v, u} twoZero = ⊥ := rfl
@[simp] theorem twoToOmega_twoOne.{v, u} : twoToOmega.{v, u} twoOne = ⊤ := rfl
/-- Constructive equivalence `(i) ≃ (ii)` between `ExcludedMiddleType` and `OmegaEqBotOrTop`. -/
def excludedMiddleTypeEquivEqBotOrTop.{u} : ExcludedMiddleType.{u} ≃ OmegaEqBotOrTop.{u} :=
  ⟨fun em P ↦ match em P with
     | Sum.inl p => Sum.inr ⟨Omega.ext ⟨fun _ ↦ trivial, fun _ ↦ p.down.down⟩⟩
     | Sum.inr np => Sum.inl ⟨Omega.ext ⟨fun hP ↦ PEmpty.elim (np (ULift.up ⟨hP⟩)), False.elim⟩⟩,
   fun h P ↦ match h P with
     | Sum.inl ⟨p⟩ => Sum.inr fun x ↦ False.elim (Omega.not_hold_bot (p ▸ x.down.down))
     | Sum.inr ⟨p⟩ => Sum.inl (ULift.up ⟨p.symm ▸ Omega.hold_top.{u}⟩),
   fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
/-- Constructive equivalence `(i) ≃ (iii)` between `ExcludedMiddleType` and decidable equality. -/
def excludedMiddleTypeEquivDecEqOmega.{u} : ExcludedMiddleType.{u} ≃ HasDecidableEqType Omega.{u} :=
  ⟨fun em P Q ↦
     match excludedMiddleTypeEquivEqBotOrTop em P, excludedMiddleTypeEquivEqBotOrTop em Q with
     | Sum.inl ⟨pP⟩, Sum.inl ⟨pQ⟩ | Sum.inr ⟨pP⟩, Sum.inr ⟨pQ⟩ => Sum.inl ⟨pP.trans pQ.symm⟩
     | Sum.inl ⟨pP⟩, Sum.inr ⟨pQ⟩ =>
         Sum.inr fun ⟨pq⟩ ↦ False.elim (Omega.bot_ne_top (pP.symm.trans (pq.trans pQ)))
     | Sum.inr ⟨pP⟩, Sum.inl ⟨pQ⟩ =>
         Sum.inr fun ⟨pq⟩ ↦ False.elim (Omega.bot_ne_top (pQ.symm.trans (pq.symm.trans pP))),
   fun hdec P ↦ match hdec P ⊤ with
     | Sum.inl ⟨p⟩ => Sum.inl (ULift.up ⟨p.symm ▸ Omega.hold_top.{u}⟩)
     | Sum.inr np => Sum.inr fun x ↦ np ⟨Omega.ext ⟨fun _ ↦ trivial, fun _ ↦ x.down.down⟩⟩,
   fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
/-- Constructive equivalence `TwoType.{v} ≃ Omega.{u}` from `ExcludedMiddleType.{u}`. -/
def twoEquivOmegaOfExcludedMiddle.{v, u} (em : ExcludedMiddleType.{u}) : TwoType.{v} ≃ Omega.{u} :=
  ⟨twoToOmega, fun P ↦ match excludedMiddleTypeEquivEqBotOrTop em P with
     | Sum.inl _ => twoZero | Sum.inr _ => twoOne,
   fun | Sum.inl PUnit.unit => by
         dsimp only [twoToOmega]; rcases excludedMiddleTypeEquivEqBotOrTop em ⊥ with _ | p
         exacts [rfl, False.elim (Omega.bot_ne_top p.down)]
       | Sum.inr PUnit.unit => by
         dsimp only [twoToOmega]; rcases excludedMiddleTypeEquivEqBotOrTop em ⊤ with p | _
         exacts [False.elim (Omega.bot_ne_top p.down.symm), rfl],
   fun P ↦ by dsimp only; rcases excludedMiddleTypeEquivEqBotOrTop em P with p | p <;>
     exact p.down.symm⟩
/-- Constructive equivalence `(i) ≃ (iv)` between `ExcludedMiddleType` and `IsEquivData`. -/
def excludedMiddleTypeEquivTwoToOmega.{v, u} :
    ExcludedMiddleType.{u} ≃ IsEquivData (twoToOmega.{v, u}) :=
  ⟨fun em ↦ (InvertibleData.ofEquiv (twoEquivOmegaOfExcludedMiddle em)).toIsEquivData,
   fun heq ↦ excludedMiddleTypeEquivEqBotOrTop.symm fun P ↦ match (heq P).center with
     | ⟨Sum.inl ⟨⟩, hP⟩ => Sum.inl ⟨hP.symm⟩ | ⟨Sum.inr ⟨⟩, hP⟩ => Sum.inr ⟨hP.symm⟩,
   fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
/-- Subsingleton-universe excluded middle `∀ (P : Type u) [Subsingleton P], DecidableType P`. -/
def EMSubsingletonType.{u} : Type (u + 1) := ∀ (P : Type u) [Subsingleton P], DecidableType P
/-- Subsingleton-universe double-negation elimination `(v)` in `Type u`. -/
def DNESubsingletonType.{u} : Type (u + 1) := ∀ (P : Type u) [Subsingleton P], IsNotNotStable P
/-- Constructive type-level formulation `(vi)` that every nonempty type in `Type u` is inhabited. -/
def InhabitedOfNonemptyType.{u} : Type (u + 1) := ∀ X : Type u, IsNonemptyType X → Trunc X
/-- `EMSubsingletonType.{u}` is a subsingleton. -/
instance instSubsingletonEMSubsingletonType.{u} : Subsingleton EMSubsingletonType.{u} :=
  ⟨fun f g ↦ funext fun P ↦ funext fun hP ↦
    @Subsingleton.elim _ (@instSubsingletonDecidableType P hP) (f P) (g P)⟩
/-- `DNESubsingletonType.{u}` is a subsingleton. -/
instance instSubsingletonDNESubsingletonType.{u} : Subsingleton DNESubsingletonType.{u} :=
  ⟨fun f g ↦ funext fun P ↦ funext fun hP ↦
    @Subsingleton.elim _ (@instSubsingletonIsNotNotStable P hP) (f P) (g P)⟩
/-- `InhabitedOfNonemptyType.{u}` is a subsingleton. -/
instance instSubsingletonInhabitedOfNonemptyType.{u} : Subsingleton InhabitedOfNonemptyType.{u} :=
  subsingleton_pi
/-- Constructive tautology `¬¬(X + ¬X)` for any type `X : Type u`. -/
def isNonemptyType_decidableType.{u} (X : Type u) : IsNonemptyType (DecidableType X) :=
  fun nD ↦ nD (Sum.inr fun x ↦ nD (Sum.inl x))
/-- Constructive equivalence `(i) ≃ (v)` between EM and DNE on subsingletons without choice. -/
def emSubsingletonEquivDNE.{u} : EMSubsingletonType.{u} ≃ DNESubsingletonType.{u} :=
  ⟨fun em P _ ↦ match em P with
     | Sum.inl p => fun _ ↦ p | Sum.inr np => fun nnp ↦ PEmpty.elim (nnp np),
   fun dne P _ ↦ dne (DecidableType P) (isNonemptyType_decidableType P),
   fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
/-- Constructive equivalence `(v) ≃ (vi)` between DNE and inhabitedness of nonempty types. -/
def dneSubsingletonEquivInhabitedOfNonempty.{u} :
    DNESubsingletonType.{u} ≃ InhabitedOfNonemptyType.{u} :=
  ⟨fun dne X nnX ↦ dne (Trunc X) fun nT ↦ nnX fun x ↦ nT (Trunc.mk x),
   fun h P _ nnP ↦ truncRecSubsingleton id (h P nnP),
   fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
/-- Constructive cycle proving mutual equivalence of all six formulations `(i)`–`(vi)` of EM. -/
theorem excludedMiddle_tfae_1_to_6.{u, v} :
    (ExcludedMiddlePropIn.{u} → ∀ P : Omega.{u}, P = ⊥ ∨ P = ⊤) ∧
    ((∀ P : Omega.{u}, P = ⊥ ∨ P = ⊤) → ∀ P Q : Omega.{u}, P = Q ∨ P ≠ Q) ∧
    ((∀ P Q : Omega.{u}, P = Q ∨ P ≠ Q) → IsEquivMap (twoToOmega.{v, u})) ∧
    (IsEquivMap (twoToOmega.{v, u}) → ∀ P : Omega.{u}, P = ⊥ ∨ P = ⊤) ∧
    ((∀ P : Omega.{u}, P = ⊥ ∨ P = ⊤) →
      ∀ P : Type u, Subsingleton P → Nonempty (IsNotNotStable P)) ∧
    ((∀ P : Type u, Subsingleton P → Nonempty (IsNotNotStable P)) →
      ∀ X : Type u, Nonempty (IsNonemptyType X) → Nonempty (Trunc X)) ∧
    ((∀ X : Type u, Nonempty (IsNonemptyType X) → Nonempty (Trunc X)) → ExcludedMiddlePropIn.{u}) :=
  ⟨fun h1 P ↦ match h1 P.El inferInstance with
     | ⟨Sum.inl p⟩ => Or.inr (Omega.ext ⟨fun _ ↦ trivial, fun _ ↦ p.down.down⟩)
     | ⟨Sum.inr np⟩ => Or.inl (Omega.ext ⟨fun hP ↦ PEmpty.elim (np (ULift.up ⟨hP⟩)), False.elim⟩),
   fun h2 P Q ↦ by
     rcases h2 P with rfl | rfl <;> rcases h2 Q with rfl | rfl
     exacts [Or.inl rfl, Or.inr Omega.bot_ne_top, Or.inr Omega.bot_ne_top.symm, Or.inl rfl],
   fun h3 P ↦ ⟨by
     rintro ⟨⟨⟩ | ⟨⟩, hb₁⟩ ⟨⟨⟩ | ⟨⟩, hb₂⟩
     exacts [rfl, False.elim (Omega.bot_ne_top (hb₁.trans hb₂.symm)),
       False.elim (Omega.bot_ne_top (hb₂.trans hb₁.symm)), rfl],
     match h3 P ⊤ with | Or.inl h => ⟨⟨twoOne, h.symm⟩⟩ | Or.inr hne => ⟨⟨twoZero, Omega.ext
       ⟨False.elim, fun hP ↦ False.elim (hne (Omega.ext ⟨fun _ ↦ trivial, fun _ ↦ hP⟩))⟩⟩⟩⟩,
   fun h4 P ↦ by rcases (h4 P).2 with ⟨⟨⟨⟩ | ⟨⟩, hb⟩⟩; exacts [Or.inl hb.symm, Or.inr hb.symm],
   fun h2 P _ ↦ match h2 (Omega.ofSubsingleton P) with
     | Or.inl hb => ⟨fun nnp ↦ PEmpty.elim (nnp fun p ↦
         False.elim (Omega.not_hold_bot (hb ▸ (⟨p⟩ : (Omega.ofSubsingleton P).Hold))))⟩
     | Or.inr ht => let ⟨p⟩ := (Omega.hold_ofSubsingleton P).mp (ht.symm ▸ Omega.hold_top.{u})
         ⟨fun _ ↦ p⟩,
   fun h5 X ⟨nnX⟩ ↦ let ⟨s⟩ := h5 (Trunc X) inferInstance; ⟨s fun nT ↦ nnX fun x ↦ nT (Trunc.mk x)⟩,
   fun h6 P _ ↦ nonempty_trunc_iff.mp (h6 (DecidableType P) ⟨isNonemptyType_decidableType P⟩)⟩
/-- Type-level statement `(ii')` that every `P : OmegaNotNot.{u}` equals `⊥` or `⊤`. -/
def OmegaNotNotEqBotOrTop.{u} : Type (u + 1) := ∀ P : OmegaNotNot.{u}, PLift (P = ⊥) ⊕ PLift (P = ⊤)
/-- `OmegaNotNotEqBotOrTop.{u}` is a subsingleton. -/
instance instSubsingletonOmegaNotNotEqBotOrTop.{u} : Subsingleton OmegaNotNotEqBotOrTop.{u} :=
  ⟨fun f g ↦ funext fun P ↦ match f P, g P with
    | Sum.inl ⟨_⟩, Sum.inl ⟨_⟩ | Sum.inr ⟨_⟩, Sum.inr ⟨_⟩ => rfl
    | Sum.inl ⟨p₁⟩, Sum.inr ⟨p₂⟩ => False.elim (OmegaNotNot.bot_ne_top (p₁.symm.trans p₂))
    | Sum.inr ⟨p₁⟩, Sum.inl ⟨p₂⟩ => False.elim (OmegaNotNot.bot_ne_top (p₂.symm.trans p₁))⟩
/-- Canonical inclusion `TwoType.{v} → OmegaNotNot.{u}` sending `0 ↦ ⊥` and `1 ↦ ⊤`. -/
def twoToOmegaNotNot.{v, u} : TwoType.{v} → OmegaNotNot.{u} | Sum.inl _ => ⊥ | Sum.inr _ => ⊤
@[simp] theorem twoToOmegaNotNot_twoZero.{v, u} : twoToOmegaNotNot.{v, u} twoZero = ⊥ := rfl
@[simp] theorem twoToOmegaNotNot_twoOne.{v, u} : twoToOmegaNotNot.{v, u} twoOne = ⊤ := rfl
/-- Constructive equivalence `(i') ≃ (ii')` for `WeakExcludedMiddleType.{u}` without choice. -/
def weakExcludedMiddleTypeEquivEqBotOrTop.{u} :
    WeakExcludedMiddleType.{u} ≃ OmegaNotNotEqBotOrTop.{u} :=
  ⟨fun wem P ↦ match wem P.1 with
     | Sum.inl nnp => Sum.inr ⟨OmegaNotNot.ext ⟨fun _ ↦ trivial, fun _ ↦ (P.elim nnp).down.down⟩⟩
     | Sum.inr np => Sum.inl ⟨OmegaNotNot.ext
         ⟨fun hP ↦ PEmpty.elim (np (ULift.up ⟨hP⟩)), False.elim⟩⟩,
   fun h P ↦
     let Q : OmegaNotNot.{u} := OmegaNotNot.mkOfNotNot (Omega.ofSubsingleton (IsNonemptyType P.El))
       fun hnn ↦ ⟨fun np ↦ False.elim (hnn fun ⟨nnp⟩ ↦ PEmpty.elim (nnp np))⟩
     match h Q with
     | Sum.inl ⟨hq⟩ => Sum.inr fun p ↦
         False.elim (OmegaNotNot.not_hold_bot (hq ▸ (⟨fun np ↦ np p⟩ : Q.Hold)))
     | Sum.inr ⟨hq⟩ => Sum.inl fun np ↦ False.elim
         (let ⟨nnp⟩ : Q.Hold := hq.symm ▸ OmegaNotNot.hold_top.{u}; PEmpty.elim (nnp np)),
   fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
/-- Constructive equivalence `(i') ≃ (iii')` between WEM and decidable equality on `OmegaNotNot`. -/
def weakExcludedMiddleTypeEquivDecEq.{u} :
    WeakExcludedMiddleType.{u} ≃ HasDecidableEqType OmegaNotNot.{u} :=
  ⟨fun wem P Q ↦
     match weakExcludedMiddleTypeEquivEqBotOrTop wem P,
           weakExcludedMiddleTypeEquivEqBotOrTop wem Q with
     | Sum.inl ⟨pP⟩, Sum.inl ⟨pQ⟩ | Sum.inr ⟨pP⟩, Sum.inr ⟨pQ⟩ => Sum.inl ⟨pP.trans pQ.symm⟩
     | Sum.inl ⟨pP⟩, Sum.inr ⟨pQ⟩ =>
         Sum.inr fun ⟨pq⟩ ↦ False.elim (OmegaNotNot.bot_ne_top (pP.symm.trans (pq.trans pQ)))
     | Sum.inr ⟨pP⟩, Sum.inl ⟨pQ⟩ =>
         Sum.inr fun ⟨pq⟩ ↦ False.elim (OmegaNotNot.bot_ne_top (pQ.symm.trans (pq.symm.trans pP))),
   fun hdec ↦ weakExcludedMiddleTypeEquivEqBotOrTop.symm fun P ↦ match hdec P ⊤ with
     | Sum.inl ⟨p⟩ => Sum.inr ⟨p⟩
     | Sum.inr np => Sum.inl ⟨OmegaNotNot.ext ⟨fun hP ↦ False.elim
         (PEmpty.elim (np ⟨OmegaNotNot.ext ⟨fun _ ↦ trivial, fun _ ↦ hP⟩⟩)), False.elim⟩⟩,
   fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
/-- Constructive equivalence `TwoType.{v} ≃ OmegaNotNot.{u}` from `WeakExcludedMiddleType.{u}`. -/
def twoEquivOmegaNotNotOfWeakExcludedMiddle.{v, u} (wem : WeakExcludedMiddleType.{u}) :
    TwoType.{v} ≃ OmegaNotNot.{u} :=
  ⟨twoToOmegaNotNot, fun P ↦ match weakExcludedMiddleTypeEquivEqBotOrTop wem P with
     | Sum.inl _ => twoZero | Sum.inr _ => twoOne,
   fun | Sum.inl PUnit.unit => by
         dsimp only [twoToOmegaNotNot]
         rcases weakExcludedMiddleTypeEquivEqBotOrTop wem ⊥ with _ | p
         exacts [rfl, False.elim (OmegaNotNot.bot_ne_top p.down)]
       | Sum.inr PUnit.unit => by
         dsimp only [twoToOmegaNotNot]
         rcases weakExcludedMiddleTypeEquivEqBotOrTop wem ⊤ with p | _
         exacts [False.elim (OmegaNotNot.bot_ne_top p.down.symm), rfl],
   fun P ↦ by dsimp only; rcases weakExcludedMiddleTypeEquivEqBotOrTop wem P with p | p <;>
     exact p.down.symm⟩
/-- Constructive equivalence `(i') ≃ (iv')` between WEM and `IsEquivData twoToOmegaNotNot`. -/
def weakExcludedMiddleTypeEquivTwoToOmegaNotNot.{v, u} :
    WeakExcludedMiddleType.{u} ≃ IsEquivData (twoToOmegaNotNot.{v, u}) :=
  ⟨fun wem ↦ (InvertibleData.ofEquiv (twoEquivOmegaNotNotOfWeakExcludedMiddle wem)).toIsEquivData,
   fun heq ↦ weakExcludedMiddleTypeEquivEqBotOrTop.symm fun P ↦ match (heq P).center with
     | ⟨Sum.inl ⟨⟩, hP⟩ => Sum.inl ⟨hP.symm⟩ | ⟨Sum.inr ⟨⟩, hP⟩ => Sum.inr ⟨hP.symm⟩,
   fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
/-- Bishop's limited principle of omniscience (LPO) via `Trunc { n : ℕ // α n = true }`. -/
def LPOType : Type := ∀ α : ℕ → Bool, DecidableType (Trunc { n : ℕ // α n = true })
/-- `LPOType` is a subsingleton. -/
instance instSubsingletonLPOType : Subsingleton LPOType := subsingleton_pi
/-- Propositional form of the limited principle of omniscience. -/
def LPOProp : Prop := ∀ α : ℕ → Bool, Nonempty (DecidableType (Trunc { n : ℕ // α n = true }))
/-- Equivalence between `LPOProp` and decidability of all semidecidable propositions. -/
theorem lpoProp_iff_semidecidable_decidable.{u} :
    LPOProp ↔ ∀ P : Omega.{u}, IsSemidecidable P → Nonempty (DecidableType P.El) :=
  ⟨fun hlpo _ ⟨α, hα⟩ ↦ let ⟨d⟩ := hlpo α; match d with
    | Sum.inl t => let ⟨⟨n, hn⟩⟩ := nonempty_trunc_iff.mp ⟨t⟩; ⟨Sum.inl (ULift.up ⟨hα.mpr ⟨n, hn⟩⟩)⟩
    | Sum.inr nt => ⟨Sum.inr fun x ↦ False.elim
        (let ⟨n, hn⟩ := hα.mp x.down.down; PEmpty.elim (nt (Trunc.mk ⟨n, hn⟩)))⟩,
   fun h α ↦ let ⟨d⟩ := h (Omega.mkProp.{u} (∃ n : ℕ, α n = true)) ⟨α, Iff.rfl⟩; match d with
    | Sum.inl p => let ⟨n, hn⟩ := p.down.down; ⟨Sum.inl (Trunc.mk ⟨n, hn⟩)⟩
    | Sum.inr np => ⟨Sum.inr fun t ↦ False.elim
        (let ⟨⟨n, hn⟩⟩ := nonempty_trunc_iff.mp ⟨t⟩; PEmpty.elim (np (ULift.up ⟨⟨n, hn⟩⟩)))⟩⟩
/-- Propositional form of the axiom of choice across universes `u` and `v`. -/
def AxiomOfChoiceIn.{u, v} : Prop :=
  ∀ (X : Type u) (Y : X → Type v), (∀ x, Nonempty (Trunc (Y x))) → Nonempty (Trunc (∀ x, Y x))
/-- Propositional form of countable choice in universe `v`. -/
def CountableChoiceIn.{v} : Prop :=
  ∀ (Y : ℕ → Type v), (∀ n, Nonempty (Trunc (Y n))) → Nonempty (Trunc (∀ n, Y n))
/-- Propositional specialization of `AxiomOfChoiceIn.{0, v}` to `CountableChoiceIn.{v}`. -/
theorem countableChoiceIn_of_axiomOfChoiceIn.{v} (ac : AxiomOfChoiceIn.{0, v}) :
    CountableChoiceIn.{v} := ac ℕ

/-! ## Univalent universes
Russell `id` fails under UIP; Tarski universes `(U, τ)` (§2.1) include nontrivial `Omega.El`. -/

/-- Canonical map `(a = b) → (τ a ≃ τ b)` defined by path induction (`rfl ↦ Equiv.refl (τ a)`). -/
def tarskiIdToEquiv.{u', u} {U : Type u'} (τ : U → Type u) (a b : U) (p : a = b) : τ a ≃ τ b :=
  p ▸ Equiv.refl (τ a)
@[simp] theorem tarskiIdToEquiv_rfl.{u', u} {U : Type u'} (τ : U → Type u) (a : U) :
    tarskiIdToEquiv τ a a rfl = Equiv.refl (τ a) := rfl
@[simp] theorem tarskiIdToEquiv_apply.{u', u} {U : Type u'} (τ : U → Type u) {a b : U}
    (p : a = b) (x : τ a) : tarskiIdToEquiv τ a b p x = transport τ p x := by cases p; rfl
/-- A Tarski universe `(U, τ)` is univalent if `tarskiIdToEquiv τ a b` is an equivalence. -/
def IsUnivalentTarski.{u', u} {U : Type u'} (τ : U → Type u) : Prop :=
  ∀ a b : U, IsEquivMap (tarskiIdToEquiv τ a b)
/-- Extract `(a = b) ≃ (τ a ≃ τ b)` from `IsUnivalentTarski τ`. -/
noncomputable def equivOfIsUnivalentTarski.{u', u} {U : Type u'} {τ : U → Type u}
    (h : IsUnivalentTarski τ) (a b : U) : (a = b) ≃ (τ a ≃ τ b) := equivOfIsEquivMap (h a b)
/-- The nontrivial Tarski universe `(Omega.{u}, Omega.El)` of subsingletons is univalent. -/
theorem isUnivalentTarski_omega.{u} : IsUnivalentTarski Omega.El.{u} :=
  fun P Q ↦ (InvertibleData.ofEquiv (omegaEqEquivElEquiv P Q)).isEquivMap
/-- Negative benchmark: a constant two-code Tarski family `Bool → Type 0` is not univalent. -/
theorem not_isUnivalentTarski_const_bool : ¬ IsUnivalentTarski (fun _ : Bool ↦ PUnit.{1}) :=
  fun h ↦ let ⟨⟨p, _⟩⟩ := (h false true (Equiv.refl PUnit.{1})).2; Bool.noConfusion p
/-- Negative benchmark: Russell-style `id : Type u → Type u` is not univalent under UIP. -/
theorem not_isUnivalentTarski_id.{u} : ¬ IsUnivalentTarski (id : Type u → Type u) := fun h ↦ by
  let f : TwoType.{u} → TwoType.{u} | .inl u => .inr u | .inr u => .inl u
  let swap : TwoType.{u} ≃ TwoType.{u} :=
    ⟨f, f, fun | .inl ⟨⟩ | .inr ⟨⟩ => rfl, fun | .inl ⟨⟩ | .inr ⟨⟩ => rfl⟩
  obtain ⟨⟨p, hp⟩⟩ := (h TwoType.{u} TwoType.{u} swap).2
  have hp' : Equiv.refl TwoType.{u} = swap := by simpa [Subsingleton.elim p rfl] using hp
  exact twoZero_ne_twoOne (congrArg (fun e : TwoType.{u} ≃ TwoType.{u} ↦ e twoZero) hp')
/-- Tarski univalence implies propositional extensionality for subsingleton codes `a, b : U`. -/
theorem propExt_of_isUnivalentTarski.{u', u} {U : Type u'} {τ : U → Type u}
    (h : IsUnivalentTarski τ) {a b : U} [ha : Subsingleton (τ a)] [hb : Subsingleton (τ b)]
    (f : τ a → τ b) (g : τ b → τ a) : a = b :=
  let ⟨⟨p, _⟩⟩ := (h a b ⟨f, g, fun _ ↦ ha.elim _ _, fun _ ↦ hb.elim _ _⟩).2; p
/-- First-projection equivalence `{ p : B × B // p.1 = p.2 } ≃ B` from the free path space. -/
def freePathFstEquiv.{u} (B : Type u) : { p : B × B // p.1 = p.2 } ≃ B where
  toFun w := w.1.1
  invFun y := ⟨(y, y), rfl⟩
  left_inv := by rintro ⟨⟨_, _⟩, hp⟩; cases hp; rfl
  right_inv _ := rfl
/-- Postcomposition `(A → τ d) → (A → τ b)` along `e : τ d ≃ τ b` is invertible in any univalent
Tarski universe `(U, τ)`, proved by path induction on `d = b` without `funext`. -/
theorem postcomp_invertible_of_isUnivalentTarski.{u', u, w} {U : Type u'} {τ : U → Type u}
    (h : IsUnivalentTarski τ) {d b : U} (e : τ d ≃ τ b) (A : Type w) :
    Nonempty (InvertibleData (fun (k : A → τ d) (x : A) ↦ e.toFun (k x))) := by
  obtain ⟨⟨p, hp⟩⟩ := (h d b e).2; cases hp; cases p; exact ⟨⟨id, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
/-- Diagonal path-space code in `(U, τ)` over `b : U` for domain universe `w`: a code `code : U`
with `τ code ≃ { p : τ b × τ b // p.1 = p.2 }` and strict diagonal/homotopy lift operations. -/
structure TarskiPathSpaceCode.{u', u, w} {U : Type u'} (τ : U → Type u) (b : U) :
    Type (max u' (u + 1) (w + 1)) where
  /-- Code in `U` representing the free path space of `τ b`. -/
  code : U
  /-- Equivalence identifying `τ code` with `{ p : τ b × τ b // p.1 = p.2 }`. -/
  equiv : τ code ≃ { p : τ b × τ b // p.1 = p.2 }
  /-- Diagonal section `τ b → τ code`. -/
  diag : τ b → τ code
  /-- Left endpoint of `diag ∘ f` equals `f`. -/
  fst_diag_comp : ∀ {A : Type w} (f : A → τ b), (fun x ↦ (equiv.toFun (diag (f x))).1.1) = f
  /-- Right endpoint of `diag ∘ f` equals `f`. -/
  snd_diag_comp : ∀ {A : Type w} (f : A → τ b), (fun x ↦ (equiv.toFun (diag (f x))).1.2) = f
  /-- Lift a pointwise homotopy `∀ x, f x = g x` to a path-space map `A → τ code`. -/
  liftHomotopy : ∀ {A : Type w} (f g : A → τ b), (∀ x, f x = g x) →
    { k : A → τ code // (fun x ↦ (equiv.toFun (k x)).1.1) = f ∧
      (fun x ↦ (equiv.toFun (k x)).1.2) = g }
/-- Any code `d : U` decoding to `{ p : τ b × τ b // p.1 = p.2 }` yields `TarskiPathSpaceCode`. -/
def TarskiPathSpaceCode.ofDecodeEq.{u', u, w} {U : Type u'} {τ : U → Type u} {b d : U}
    (hd : τ d = { p : τ b × τ b // p.1 = p.2 }) : TarskiPathSpaceCode.{u', u, w} τ b where
  code := d
  equiv := ⟨cast hd, cast hd.symm,
    fun z ↦ by
      have hL : ∀ (S : Type u) (hS : S = { p : τ b × τ b // p.1 = p.2 }) (x : S),
          cast hS.symm (cast hS x) = x := by rintro _ rfl _; rfl
      exact hL (τ d) hd z,
    fun z ↦ by
      have hR : ∀ (S : Type u) (hS : S = { p : τ b × τ b // p.1 = p.2 })
          (y : { p : τ b × τ b // p.1 = p.2 }), cast hS (cast hS.symm y) = y := by
        rintro _ rfl _; rfl
      exact hR (τ d) hd z⟩
  diag y := cast hd.symm ⟨(y, y), rfl⟩
  fst_diag_comp f := by
    have h0 : ∀ (S : Type u) (hS : S = { p : τ b × τ b // p.1 = p.2 }),
        (fun x ↦ (cast hS (cast hS.symm ⟨(f x, f x), rfl⟩)).1.1) = f := by
      rintro _ rfl; rfl
    exact h0 (τ d) hd
  snd_diag_comp f := by
    have h0 : ∀ (S : Type u) (hS : S = { p : τ b × τ b // p.1 = p.2 }),
        (fun x ↦ (cast hS (cast hS.symm ⟨(f x, f x), rfl⟩)).1.2) = f := by
      rintro _ rfl; rfl
    exact h0 (τ d) hd
  liftHomotopy {A} f g H :=
    ⟨fun x ↦ cast hd.symm ⟨(f x, g x), H x⟩, by
      have h1 : ∀ (S : Type u) (hS : S = { p : τ b × τ b // p.1 = p.2 }),
          (fun x ↦ (cast hS (cast hS.symm ⟨(f x, g x), H x⟩)).1.1) = f := by
        rintro _ rfl; rfl
      exact h1 (τ d) hd, by
      have h2 : ∀ (S : Type u) (hS : S = { p : τ b × τ b // p.1 = p.2 }),
          (fun x ↦ (cast hS (cast hS.symm ⟨(f x, g x), H x⟩)).1.2) = g := by
        rintro _ rfl; rfl
      exact h2 (τ d) hd⟩
/-- Canonical `TarskiPathSpaceCode` on `(Omega.{u}, Omega.El)` for every `P : Omega.{u}`. -/
def omegaPathSpaceCode.{u, w} (P : Omega.{u}) : TarskiPathSpaceCode.{u + 1, u, w} Omega.El P where
  code := P
  equiv := ⟨fun y ↦ ⟨(y, y), rfl⟩, fun w ↦ w.1.1, fun _ ↦ rfl,
    by rintro ⟨⟨_, _⟩, hp⟩; cases hp; rfl⟩
  diag := id
  fst_diag_comp _ := rfl
  snd_diag_comp _ := rfl
  liftHomotopy f _ H := ⟨f, rfl, funext H⟩
/-- Voevodsky's constructive derivation of function extensionality `(∀ x, f x = g x) → f = g`
from `IsUnivalentTarski τ` and `ps : TarskiPathSpaceCode τ b`, proved without `funext`. -/
theorem nonDepFunExt_of_isUnivalentTarski.{u', u, w} {U : Type u'} {τ : U → Type u}
    (h : IsUnivalentTarski τ) {b : U} (ps : TarskiPathSpaceCode.{u', u, w} τ b)
    {A : Type w} (f g : A → τ b) (H : ∀ x : A, f x = g x) : f = g := by
  let e : τ ps.code ≃ τ b :=
    ⟨fun z ↦ (ps.equiv.toFun z).1.1, fun y ↦ ps.equiv.invFun ⟨(y, y), rfl⟩,
     fun z ↦ (congrArg ps.equiv.invFun
       ((freePathFstEquiv (τ b)).left_inv (ps.equiv.toFun z))).trans (ps.equiv.left_inv z),
     fun y ↦ congrArg (fun w ↦ w.1.1) (ps.equiv.right_inv ⟨(y, y), rfl⟩)⟩
  let ⟨inv⟩ := postcomp_invertible_of_isUnivalentTarski h e A
  let ⟨k, hk₁, hk₂⟩ := ps.liftHomotopy f g H
  have hk_eq : k = fun x ↦ ps.diag (f x) :=
    isLeftCancellable_of_invertibleData inv (hk₁.trans (ps.fst_diag_comp f).symm)
  exact (ps.snd_diag_comp f).symm.trans
    ((ap (fun (m : A → τ ps.code) (x : A) ↦ (ps.equiv.toFun (m x)).1.2) hk_eq).symm.trans hk₂)
/-- Sigma-type code in `(U, τ)` over `a : U` and `b : τ a → U`: a code `code : U` decoding to
`Σ x : τ a, τ (b x)` together with section/readback operations. -/
structure TarskiSigmaCode.{u', u} {U : Type u'} (τ : U → Type u) (a : U) (b : τ a → U) :
    Type (max u' (u + 1)) where
  /-- Code in `U` representing `Σ x : τ a, τ (b x)`. -/
  code : U
  /-- Equivalence identifying `τ code` with `Σ x : τ a, τ (b x)`. -/
  equiv : τ code ≃ Σ x : τ a, τ (b x)
  /-- Embed a dependent function into `{ m : τ a → τ code // (fun x ↦ (equiv (m x)).1) = id }`. -/
  mkSec : (∀ x : τ a, τ (b x)) → { m : τ a → τ code // (fun x ↦ (equiv.toFun (m x)).1) = id }
  /-- Pointwise equality of dependent functions yields pointwise equality of section maps. -/
  mkSec_pointwise : ∀ f g : ∀ x : τ a, τ (b x), (∀ x, f x = g x) →
    ∀ x, (mkSec f).1 x = (mkSec g).1 x
  /-- Extract a dependent function from a section map. -/
  readSec : { m : τ a → τ code // (fun x ↦ (equiv.toFun (m x)).1) = id } → ∀ x : τ a, τ (b x)
  /-- `readSec` is left inverse to `mkSec`. -/
  readSec_mkSec : ∀ f : ∀ x : τ a, τ (b x), readSec (mkSec f) = f
/-- Any code `s : U` literally decoding to `Σ x : τ a, τ (b x)` yields `TarskiSigmaCode` without
`funext`. -/
def TarskiSigmaCode.ofDecodeEq.{u', u} {U : Type u'} {τ : U → Type u} {a s : U} {b : τ a → U}
    (hs : τ s = Σ x : τ a, τ (b x)) : TarskiSigmaCode.{u', u} τ a b :=
  let eqv : τ s ≃ Σ x : τ a, τ (b x) :=
    ⟨cast hs, cast hs.symm,
     fun z ↦ by
       have hL : ∀ (S : Type u) (hS : S = Σ x : τ a, τ (b x)) (x : S),
           cast hS.symm (cast hS x) = x := by rintro _ rfl _; rfl
       exact hL (τ s) hs z,
     fun z ↦ by
       have hR : ∀ (S : Type u) (hS : S = Σ x : τ a, τ (b x)) (y : Σ x : τ a, τ (b x)),
           cast hS (cast hS.symm y) = y := by rintro _ rfl _; rfl
       exact hR (τ s) hs z⟩
  let hfst (f : ∀ x : τ a, τ (b x)) :
      (fun x ↦ (eqv.toFun (cast hs.symm ⟨x, f x⟩)).1) = id := by
    have h1 : ∀ (S : Type u) (hS : S = Σ x : τ a, τ (b x)),
        (fun x ↦ (cast hS (cast hS.symm ⟨x, f x⟩)).1) = id := by rintro _ rfl; rfl
    exact h1 (τ s) hs
  { code := s
    equiv := eqv
    mkSec := fun f ↦ ⟨fun x ↦ cast hs.symm ⟨x, f x⟩, hfst f⟩
    mkSec_pointwise := fun f g H x ↦ by
      have h2 : ∀ (S : Type u) (hS : S = Σ x : τ a, τ (b x)),
          cast hS.symm ⟨x, f x⟩ = cast hS.symm ⟨x, g x⟩ := by
        rintro _ rfl; exact ap (Sigma.mk x) (H x)
      exact h2 (τ s) hs
    readSec := fun w x ↦
      transport (fun z ↦ τ (b z)) (congrArg (fun k : τ a → τ a ↦ k x) w.2) (eqv.toFun (w.1 x)).2
    readSec_mkSec := fun f ↦ by
      have h3 : ∀ (S : Type u) (hS : S = Σ x : τ a, τ (b x))
          (h1 : (fun x ↦ (cast hS (cast hS.symm ⟨x, f x⟩)).1) = id),
          (fun x ↦ transport (fun z ↦ τ (b z)) (congrArg (fun k : τ a → τ a ↦ k x) h1)
            (cast hS (cast hS.symm ⟨x, f x⟩)).2) = f := by
        rintro _ rfl h1; cases Subsingleton.elim h1 rfl; rfl
      exact h3 (τ s) hs (hfst f) }
/-- Non-vacuous `TarskiSigmaCode` on `(Omega.{u}, Omega.El)` for `P : Omega.{u}` and
`Q : P.El → Omega.{u}`. -/
noncomputable def omegaSigmaCode.{u} (P : Omega.{u}) (Q : P.El → Omega.{u}) :
    TarskiSigmaCode.{u + 1, u} Omega.El P Q where
  code := Omega.mkProp.{u} (∃ x : P.El, (Q x).Hold)
  equiv :=
    let _ : Subsingleton (Σ x : P.El, (Q x).El) :=
      ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by
        cases Subsingleton.elim x₁ x₂; exact congrArg (Sigma.mk x₁) (Subsingleton.elim y₁ y₂)⟩
    ⟨fun u ↦ ⟨u.down.down.choose, ULift.up ⟨u.down.down.choose_spec⟩⟩,
     fun w ↦ ULift.up ⟨⟨w.1, w.2.down.down⟩⟩,
     fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  mkSec f := ⟨fun x ↦ ULift.up ⟨⟨x, (f x).down.down⟩⟩, funext fun _ ↦ Subsingleton.elim _ _⟩
  mkSec_pointwise _ _ _ _ := Subsingleton.elim _ _
  readSec w x := ULift.up ⟨Subsingleton.elim (w.1 x).down.down.choose x ▸
    (Classical.choose_spec (w.1 x).down.down)⟩
  readSec_mkSec _ := funext fun _ ↦ Subsingleton.elim _ _
/-- Constructive derivation of dependent function extensionality for `f, g : ∀ x : τ a, τ (b x)`
from `IsUnivalentTarski τ`, `sc : TarskiSigmaCode τ a b`, and `ps : TarskiPathSpaceCode τ sc.code`,
proved without `funext`. -/
theorem depFunExt_of_isUnivalentTarski.{u', u} {U : Type u'} {τ : U → Type u}
    (h : IsUnivalentTarski τ) {a : U} {b : τ a → U}
    (sc : TarskiSigmaCode.{u', u} τ a b) (ps : TarskiPathSpaceCode.{u', u, u} τ sc.code)
    (f g : ∀ x : τ a, τ (b x)) (H : ∀ x : τ a, f x = g x) : f = g := by
  have hnd := nonDepFunExt_of_isUnivalentTarski h ps (A := τ a)
  have heq : sc.mkSec f = sc.mkSec g := Subtype.ext (hnd _ _ (sc.mkSec_pointwise f g H))
  exact (sc.readSec_mkSec f).symm.trans ((ap sc.readSec heq).trans (sc.readSec_mkSec g))
/-- Official function extensionality `IsEquivMap (@happly (τ a) (fun x ↦ τ (b x)) f g)` from
dependent homotopy-to-equality extensionality on `(U, τ)`. -/
theorem isEquivMap_happly_of_depFunExt_tarski.{u', u} {U : Type u'} {τ : U → Type u}
    {a : U} {b : τ a → U}
    (hdep : ∀ f g : ∀ x : τ a, τ (b x), (∀ x, f x = g x) → f = g)
    (f g : ∀ x : τ a, τ (b x)) : IsEquivMap (@happly (τ a) (fun x ↦ τ (b x)) f g) :=
  InvertibleData.isEquivMap ⟨hdep f g, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
/-- Official function extensionality `IsEquivMap (@happly (τ a) (fun _ ↦ τ b) f g)` on non-dependent
functions between types in a univalent Tarski universe `(U, τ)` admitting `TarskiPathSpaceCode`. -/
theorem isEquivMap_happly_of_isUnivalentTarski.{u', u} {U : Type u'} {τ : U → Type u}
    (h : IsUnivalentTarski τ) (a : U) {b : U} (ps : TarskiPathSpaceCode.{u', u, u} τ b)
    (f g : τ a → τ b) : IsEquivMap (@happly (τ a) (fun _ ↦ τ b) f g) :=
  isEquivMap_happly_of_depFunExt_tarski (nonDepFunExt_of_isUnivalentTarski h ps) f g
/-- Combined univalence-implies-extensionality theorem in `(U, τ)`: univalence implies both
propositional extensionality in `(U, τ)` and function extensionality for functions between types in
`(U, τ)` admitting `TarskiPathSpaceCode`. -/
theorem propExt_and_funExt_of_isUnivalentTarski.{u', u} {U : Type u'} {τ : U → Type u}
    (h : IsUnivalentTarski τ) (ps : ∀ b : U, TarskiPathSpaceCode.{u', u, u} τ b) :
    (∀ {a b : U} [Subsingleton (τ a)] [Subsingleton (τ b)], (τ a → τ b) → (τ b → τ a) → a = b) ∧
      (∀ (a b : U) (f g : τ a → τ b),
        ((∀ x, f x = g x) → f = g) ∧ IsEquivMap (@happly (τ a) (fun _ ↦ τ b) f g)) :=
  ⟨fun f g ↦ propExt_of_isUnivalentTarski h f g,
   fun a b f g ↦ ⟨nonDepFunExt_of_isUnivalentTarski h (ps b) f g,
     isEquivMap_happly_of_isUnivalentTarski h a (ps b) f g⟩⟩
/-- Non-vacuous instantiation of `propExt_and_funExt_of_isUnivalentTarski` on
`(Omega.{u}, Omega.El)` via `isUnivalentTarski_omega` and `omegaPathSpaceCode`. -/
theorem omega_propExt_and_funExt.{u} :
    (∀ {P Q : Omega.{u}}, (P.El → Q.El) → (Q.El → P.El) → P = Q) ∧
      (∀ (P Q : Omega.{u}) (f g : P.El → Q.El),
        ((∀ x, f x = g x) → f = g) ∧ IsEquivMap (@happly P.El (fun _ ↦ Q.El) f g)) :=
  let ⟨hpe, hfe⟩ := propExt_and_funExt_of_isUnivalentTarski isUnivalentTarski_omega
    fun Q ↦ omegaPathSpaceCode.{u, u} Q
  ⟨fun f g ↦ hpe f g, hfe⟩
/-- Non-vacuous instantiation of `depFunExt_of_isUnivalentTarski` on `(Omega.{u}, Omega.El)`. -/
theorem omega_depFunExt.{u} (P : Omega.{u}) (Q : P.El → Omega.{u})
    (f g : ∀ x : P.El, (Q x).El) (H : ∀ x : P.El, f x = g x) : f = g :=
  depFunExt_of_isUnivalentTarski isUnivalentTarski_omega (omegaSigmaCode P Q)
    (omegaPathSpaceCode _) f g H
/-- A Tarski universe `(U, τ)` is univalent iff `Σ b : U, τ a ≃ τ b` is a singleton for all `a`. -/
theorem isUnivalentTarski_iff_singleton.{u', u} {U : Type u'} {τ : U → Type u} :
    IsUnivalentTarski τ ↔ ∀ a : U, IsSingleton (Σ b : U, τ a ≃ τ b) := by
  refine ⟨fun h a ↦ ⟨fun w₁ w₂ ↦ ?_, ⟨⟨a, Equiv.refl (τ a)⟩⟩⟩, fun hs a b e ↦ ?_⟩
  · have hc : ∀ w : Σ b : U, τ a ≃ τ b, (⟨a, Equiv.refl (τ a)⟩ : Σ b : U, τ a ≃ τ b) = w := by
      rintro ⟨b, e⟩; obtain ⟨⟨p, hp⟩⟩ := (h a b e).2; cases p; exact congrArg (Sigma.mk a) hp
    exact (hc w₁).symm.trans (hc w₂)
  · have hset : IsHSet (Σ b' : U, τ a ≃ τ b') := isHSet_of_isSubsingleton (hs a).1
    obtain ⟨p, hp⟩ := sigmaEqEquiv (Y := fun b' ↦ τ a ≃ τ b') ⟨a, .refl (τ a)⟩ ⟨b, e⟩ ((hs a).1 _ _)
    refine ⟨fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦ Subtype.ext ?_, ⟨⟨p, by cases p; exact hp⟩⟩⟩
    have w₁ : (⟨a, .refl (τ a)⟩ : Σ b', τ a ≃ τ b') = ⟨b, e⟩ :=
      (sigmaEqEquiv _ _).symm ⟨p₁, by cases p₁; exact hp₁⟩
    have w₂ : (⟨a, .refl (τ a)⟩ : Σ b', τ a ≃ τ b') = ⟨b, e⟩ :=
      (sigmaEqEquiv _ _).symm ⟨p₂, by cases p₂; exact hp₂⟩
    exact congrArg PSigma.fst (congrArg (sigmaEqEquiv _ _)
      (congrArg PLift.down ((hset _ _).elim ⟨w₁⟩ ⟨w₂⟩)))
/-- Universe embedding predicate: `τV (f a) ≃ τU a` for every code `a : U`. -/
def IsUniverseEmbedding.{u', v', u, v} {U : Type u'} {V : Type v'}
    (τU : U → Type u) (τV : V → Type v) (f : U → V) : Prop := ∀ a : U, Nonempty (τV (f a) ≃ τU a)
/-- Every universe embedding between univalent Tarski universes is an embedding. -/
theorem isEmbeddingMap_of_isUniverseEmbedding.{u', v', u, v} {U : Type u'} {V : Type v'}
    {τU : U → Type u} {τV : V → Type v} {f : U → V} (hU : IsUnivalentTarski τU)
    (hV : IsUnivalentTarski τV) (hf : IsUniverseEmbedding τU τV f) : IsEmbeddingMap f :=
  isEmbeddingMap_iff_ap_bijective.mpr fun a b ↦
    let e := (equivOfIsUnivalentTarski hU a b).trans
      ((Equiv.equivCongr (Classical.choice (hf a)).symm (Classical.choice (hf b)).symm).trans
        (equivOfIsUnivalentTarski hV (f a) (f b)).symm)
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun q ↦ ⟨e.symm q, Subsingleton.elim _ _⟩⟩
/-- A map `liftMap : U → UV` between univalent Tarski universes decoding to `univLift` embeds. -/
theorem isEmbeddingMap_tarskiLift.{u', uv', u, v} {U : Type u'} {UV : Type uv'}
    {τU : U → Type u} {τUV : UV → Type (max u v)} {liftMap : U → UV} (hU : IsUnivalentTarski τU)
    (hUV : IsUnivalentTarski τUV)
    (hl : ∀ a : U, Nonempty (τUV (liftMap a) ≃ univLift.{u, v} (τU a))) :
    IsEmbeddingMap liftMap :=
  isEmbeddingMap_of_isUniverseEmbedding hU hUV fun a ↦
    let ⟨e⟩ := hl a; ⟨e.trans (univLiftEquiv.{u, v} (τU a)).symm⟩
/-- Universe lift `Omega.{u} → Omega.{max u v}` on subsingleton classifiers. -/
def omegaLift.{u, v} (P : Omega.{u}) : Omega.{max u v} := ⟨P.Hold⟩
@[simp] theorem hold_omegaLift.{u, v} (P : Omega.{u}) : (omegaLift.{u, v} P).Hold ↔ P.Hold := .rfl
/-- Non-vacuous instantiation of `isEmbeddingMap_tarskiLift`: `omegaLift.{u, v}` is an embedding. -/
theorem isEmbeddingMap_omegaLift.{u, v} : IsEmbeddingMap omegaLift.{u, v} :=
  isEmbeddingMap_tarskiLift isUnivalentTarski_omega isUnivalentTarski_omega fun _ ↦
    ⟨⟨fun x ↦ (ULift.up ⟨x.down.down⟩, PUnit.unit), fun y ↦ ULift.up ⟨y.1.down.down⟩,
      fun _ ↦ Subsingleton.elim _ _, fun | (_, PUnit.unit) => rfl⟩⟩

/-! ## Small types, locally small types, small maps, and retracts -/

/-- Data-level `v`-smallness `Σ Y : Type v, Y ≃ X` of a type `X : Type u`. -/
def SmallTypeData.{v, u} (X : Type u) : Type (max (v + 1) u) := Σ Y : Type v, Y ≃ X
/-- Transfer `SmallTypeData.{v, u} X` along an equivalence `X ≃ Z`. -/
def SmallTypeData.ofEquiv.{v, u, w} {X : Type u} {Z : Type w} (s : SmallTypeData.{v, u} X)
    (e : X ≃ Z) : SmallTypeData.{v, w} Z := ⟨s.1, s.2.trans e⟩
@[simp] theorem nonempty_smallTypeData_iff_small.{v, u} {X : Type u} :
    Nonempty (SmallTypeData.{v, u} X) ↔ Small.{v} X :=
  ⟨fun ⟨⟨Y, e⟩⟩ ↦ ⟨⟨Y, ⟨e.symm⟩⟩⟩, fun ⟨⟨Y, ⟨e⟩⟩⟩ ↦ ⟨⟨Y, e.symm⟩⟩⟩
/-- Data-level local `v`-smallness of equality types on `X : Type u`. -/
def LocallySmallData.{v, u} (X : Type u) : Type (max (v + 1) u) :=
  ∀ x y : X, SmallTypeData.{v, 0} (PLift (x = y))
/-- Propositional typeclass asserting that all identity types of `X : Type u` are `v`-small. -/
class IsLocallySmallEq.{v, u} (X : Type u) : Prop where
  /-- Every identity type `PLift (x = y)` in `X` is `v`-small. -/
  small_eq : ∀ x y : X, Small.{v} (PLift (x = y))
@[simp] theorem nonempty_locallySmallData_iff.{v, u} {X : Type u} :
    Nonempty (LocallySmallData.{v, u} X) ↔ IsLocallySmallEq.{v, u} X :=
  ⟨fun ⟨h⟩ ↦ ⟨fun x y ↦ nonempty_smallTypeData_iff_small.mp ⟨h x y⟩⟩,
   fun ⟨h⟩ ↦ ⟨fun x y ↦ Classical.choice (nonempty_smallTypeData_iff_small.mpr (h x y))⟩⟩
/-- Every `v`-small type is locally `v`-small, constructively at the data level. -/
def SmallTypeData.locallySmallData.{v, u} {X : Type u} (s : SmallTypeData.{v, u} X) :
    LocallySmallData.{v, u} X := fun x y ↦ ⟨ULift.{v, 0} (PLift (s.2.symm x = s.2.symm y)),
  ⟨fun u ↦ ⟨s.2.symm.injective u.down.down⟩, fun p ↦ ULift.up ⟨congrArg s.2.symm p.down⟩,
   fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩
/-- Every `Small.{v} X` type satisfies `IsLocallySmallEq.{v, u} X`. -/
instance instIsLocallySmallEqOfSmall.{v, u} (X : Type u) [h : Small.{v} X] :
    IsLocallySmallEq.{v, u} X := nonempty_locallySmallData_iff.mp
  (let ⟨s⟩ := nonempty_smallTypeData_iff_small.mpr h; ⟨s.locallySmallData⟩)
/-- `Omega.{u}` (in `Type (u + 1)`) is locally `u`-small via `(P = Q) ≃ (P.El ≃ Q.El)`. -/
def locallySmallData_omega.{u} : LocallySmallData.{u, u + 1} Omega.{u} :=
  fun P Q ↦ ⟨P.El ≃ Q.El, (omegaEqEquivElEquiv P Q).symm.trans Equiv.plift.symm⟩
/-- `Omega.{u}` satisfies `IsLocallySmallEq.{u, u + 1}`. -/
instance instIsLocallySmallEqOmega.{u} : IsLocallySmallEq.{u, u + 1} Omega.{u} :=
  nonempty_locallySmallData_iff.mp ⟨locallySmallData_omega⟩
/-- Data-level `(V, τV)`-smallness `Σ b : V, τV b ≃ X` relative to a Tarski universe `(V, τV)`. -/
def TarskiSmallData.{v', u, v} {V : Type v'} (τV : V → Type v) (X : Type u) : Type (max v' v u) :=
  Σ b : V, τV b ≃ X
/-- If `(V, τV)` is univalent, `TarskiSmallData τV X` is a subsingleton for every `X : Type u`. -/
theorem subsingleton_tarskiSmall_of_univalent.{v', u, v} {V : Type v'} {τV : V → Type v}
    (hV : IsUnivalentTarski τV) (X : Type u) : Subsingleton (TarskiSmallData τV X) :=
  subsingleton_of_to_subsingleton fun ⟨b₀, e₀⟩ ↦ isSubsingleton_iff.mp
    (isSubsingleton_of_invertibleData
      (f := fun w : TarskiSmallData τV X ↦ (⟨w.1, e₀.trans w.2.symm⟩ : Σ b : V, τV b₀ ≃ τV b))
      ⟨fun w ↦ ⟨w.1, w.2.symm.trans e₀⟩,
       fun ⟨b, _⟩ ↦ congrArg (Sigma.mk b) (Equiv.ext fun _ ↦ by simp),
       fun ⟨b, _⟩ ↦ congrArg (Sigma.mk b) (Equiv.ext fun _ ↦ by simp)⟩
      (isUnivalentTarski_iff_singleton.mp hV b₀).1)
/-- `TarskiSmallData τ (τ a)` is a subsingleton for all `a : U` iff `(U, τ)` is univalent. -/
theorem subsingleton_tarskiSmall_iff_univalent.{u', u} {U : Type u'} {τ : U → Type u} :
    (∀ a : U, Subsingleton (TarskiSmallData τ (τ a))) ↔ IsUnivalentTarski τ :=
  ⟨fun h ↦ isUnivalentTarski_iff_singleton.mpr fun a ↦ ⟨isSubsingleton_of_invertibleData
    (f := fun w : Σ b : U, τ a ≃ τ b ↦ (⟨w.1, w.2.symm⟩ : TarskiSmallData τ (τ a)))
    ⟨fun w ↦ ⟨w.1, w.2.symm⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    (isSubsingleton_iff.mpr (h a)), ⟨⟨a, Equiv.refl (τ a)⟩⟩⟩,
   fun h a ↦ subsingleton_tarskiSmall_of_univalent h (τ a)⟩
/-- Under Lean 4's UIP, no univalent Tarski universe `(V, τV)` can classify all types in
`Type v`. -/
theorem not_isUnivalentTarski_universal.{v', v} {V : Type v'} {τV : V → Type v}
    (hV : IsUnivalentTarski τV) (cls : ∀ Y : Type v, TarskiSmallData τV Y) : False := by
  obtain ⟨b, e⟩ := cls TwoType.{v}
  let boolNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  let swap : TwoType.{v} ≃ TwoType.{v} :=
    twoTypeEquivBool.trans (boolNot.trans twoTypeEquivBool.symm)
  let e' : τV b ≃ τV b := e.trans (swap.trans e.symm)
  obtain ⟨⟨p, hp⟩⟩ := (hV b b e').2
  have hp' : Equiv.refl (τV b) = e' := by simpa [Subsingleton.elim p rfl] using hp
  exact twoZero_ne_twoOne (e.symm.injective (by
    simpa [e', swap, boolNot] using
      congrArg (fun k : τV b ≃ τV b ↦ k (e.symm twoZero)) hp'))
/-- Under Lean 4's UIP, no univalent Tarski universe `(V, τV)` can contain a code for
`OmegaNotNot.{v}` (constructive refutation via `P ↦ ¬ P`). -/
theorem not_tarskiSmall_omegaNotNot_of_isUnivalentTarski.{v', v} {V : Type v'} {τV : V → Type v}
    (hV : IsUnivalentTarski τV) : IsEmpty (TarskiSmallData τV OmegaNotNot.{v}) := ⟨fun ⟨b, e⟩ ↦ by
  let neg (P : OmegaNotNot.{v}) : OmegaNotNot.{v} :=
    OmegaNotNot.mkOfNotNot ⟨¬ P.Hold⟩ fun hnn hP ↦ hnn fun hn ↦ hn hP
  have neg_neg (P : OmegaNotNot.{v}) : neg (neg P) = P :=
    OmegaNotNot.ext ⟨fun hn ↦ (P.elim fun np ↦ False.elim (hn fun h ↦
        PEmpty.elim (np (ULift.up ⟨h⟩)))).down.down,
      fun hP hn ↦ hn hP⟩
  let negEquiv : OmegaNotNot.{v} ≃ OmegaNotNot.{v} := ⟨neg, neg, neg_neg, neg_neg⟩
  let e' : τV b ≃ τV b := e.trans (negEquiv.trans e.symm)
  obtain ⟨⟨p, hp⟩⟩ := (hV b b e').2
  have hp' : Equiv.refl (τV b) = e' := by simpa [Subsingleton.elim p rfl] using hp
  have hbot : e.symm ⊥ = e' (e.symm ⊥) := congrArg (fun k : τV b ≃ τV b ↦ k (e.symm ⊥)) hp'
  have htop : (⊥ : OmegaNotNot.{v}) = neg ⊥ :=
    e.symm.injective (by simpa [e', negEquiv] using hbot)
  exact OmegaNotNot.not_hold_bot (htop ▸ fun h : (⊥ : OmegaNotNot.{v}).Hold ↦
    OmegaNotNot.not_hold_bot h)⟩
/-- Propositional extensionality makes `{ Q : Omega.{v} // Nonempty (Q.El ≃ P) }` a subsingleton. -/
instance instSubsingletonOmegaSmallSubtype.{v, u} (P : Type u) :
    Subsingleton { Q : Omega.{v} // Nonempty (Q.El ≃ P) } :=
  ⟨fun w₁ w₂ ↦ let ⟨e₁⟩ := w₁.2; let ⟨e₂⟩ := w₂.2; Subtype.ext (Omega.ext
    ⟨fun h₁ ↦ (e₂.symm (e₁ (ULift.up ⟨h₁⟩))).down.down,
     fun h₂ ↦ (e₁.symm (e₂ (ULift.up ⟨h₂⟩))).down.down⟩)⟩
/-- Data-level `v`-smallness of all fibers of a map `f : X → Y`. -/
def IsSmallMapData.{v, u₁, u₂} {X : Type u₁} {Y : Type u₂} (f : X → Y) : Type (max (v + 1) u₁ u₂) :=
  ∀ y : Y, SmallTypeData.{v, u₁} (Fiber f y)
/-- Propositional `v`-smallness of a map `f : X → Y`: every fiber `Fiber f y` is `v`-small. -/
def IsSmallMap.{v, u₁, u₂} {X : Type u₁} {Y : Type u₂} (f : X → Y) : Prop :=
  ∀ y : Y, Small.{v} (Fiber f y)
/-- A type `X` is `v`-small if and only if the unique map `X → PUnit.{1}` is `v`-small. -/
theorem small_iff_isSmallMap_to_punit.{v, u} {X : Type u} :
    Small.{v} X ↔ IsSmallMap.{v} (fun _ : X ↦ PUnit.unit) :=
  ⟨fun h ⟨⟩ ↦ let ⟨s⟩ := nonempty_smallTypeData_iff_small.mpr h
     nonempty_smallTypeData_iff_small.mp
       ⟨s.ofEquiv ⟨fun x ↦ ⟨x, rfl⟩, (·.1), fun _ ↦ rfl, fun ⟨_, rfl⟩ ↦ rfl⟩⟩,
   fun hf ↦ let ⟨s⟩ := nonempty_smallTypeData_iff_small.mpr (hf PUnit.unit)
     nonempty_smallTypeData_iff_small.mp
       ⟨s.ofEquiv ⟨(·.1), fun x ↦ ⟨x, rfl⟩, fun ⟨_, rfl⟩ ↦ rfl, fun _ ↦ rfl⟩⟩⟩
private def isSmallMapData_of_smallTypeData.{v, u₁, u₂} {X : Type u₁} {Y : Type u₂} (f : X → Y)
    (sX : SmallTypeData.{v, u₁} X) (sY : SmallTypeData.{v, u₂} Y) : IsSmallMapData.{v} f :=
  fun y ↦ ⟨{ x' : sX.1 // sY.2.symm (f (sX.2 x')) = sY.2.symm y },
    ⟨fun ⟨x', hx'⟩ ↦ ⟨sX.2 x', sY.2.symm.injective hx'⟩, fun ⟨x, hx⟩ ↦ ⟨sX.2.symm x, by simp [hx]⟩,
     fun ⟨_, _⟩ ↦ Subtype.ext (sX.2.symm_apply_apply _),
     fun ⟨_, _⟩ ↦ Subtype.ext (sX.2.apply_symm_apply _)⟩⟩
/-- If `Y` is `v`-small, then `f : X → Y` is `v`-small if and only if `X` is `v`-small. -/
theorem isSmallMap_iff_small_domain.{v, u₁, u₂} {X : Type u₁} {Y : Type u₂} (f : X → Y)
    [hY : Small.{v} Y] : IsSmallMap.{v} f ↔ Small.{v} X := by
  obtain ⟨sY⟩ := nonempty_smallTypeData_iff_small.mpr hY
  refine ⟨fun hf ↦ nonempty_smallTypeData_iff_small.mp ?_, fun hX y ↦ ?_⟩
  · let hf' : IsSmallMapData.{v} f :=
      fun y ↦ Classical.choice (nonempty_smallTypeData_iff_small.mpr (hf y))
    exact ⟨⟨Σ y' : sY.1, (hf' (sY.2 y')).1,
      (Equiv.sigmaCongr sY.2 fun y' ↦ (hf' (sY.2 y')).2).trans
        ⟨fun w ↦ w.2.1, fun x ↦ ⟨f x, ⟨x, rfl⟩⟩, fun | ⟨_, ⟨_, rfl⟩⟩ => rfl, fun _ ↦ rfl⟩⟩⟩
  · obtain ⟨sX⟩ := nonempty_smallTypeData_iff_small.mpr hX
    exact nonempty_smallTypeData_iff_small.mp ⟨isSmallMapData_of_smallTypeData f sX sY y⟩
/-- Shulman's sequential splitting type `{ σ : ℕ → Y' // ∀ n, f' (σ (n + 1)) = σ n }`. -/
def ShulmanChain.{v, u₁, u₂} {X : Type u₁} {Y : Type u₂} {Y' : Type v}
    (sr : SectionRetract X Y) (eY : Y' ≃ Y) : Type v :=
  { σ : ℕ → Y' // ∀ n : ℕ, eY.symm (sr.sec (sr.ret (eY (σ (n + 1))))) = σ n }
/-- Constructive equivalence `ShulmanChain sr eY ≃ X` without `Classical.choice`. -/
def shulmanChainEquiv.{v, u₁, u₂} {X : Type u₁} {Y : Type u₂} {Y' : Type v}
    (sr : SectionRetract X Y) (eY : Y' ≃ Y) : ShulmanChain sr eY ≃ X :=
  ⟨fun c ↦ sr.ret (eY (c.1 0)), fun x ↦ ⟨fun _ ↦ eY.symm (sr.sec x), fun _ ↦ by simp⟩,
   fun ⟨σ, hσ⟩ ↦ by
     let f' : Y' → Y' := fun y' ↦ eY.symm (sr.sec (sr.ret (eY y')))
     have hf' : ∀ y' : Y', f' (f' y') = f' y' := fun y' ↦ by simp [f']
     have hstep : ∀ n : ℕ, σ (n + 1) = σ n := fun n ↦ (hσ (n + 1)).symm.trans
       (((hf' (σ (n + 2))).symm.trans (congrArg f' (hσ (n + 1)))).trans (hσ n))
     have hconst : ∀ n : ℕ, σ n = σ 0 := Nat.rec rfl fun n ih ↦ (hstep n).trans ih
     have hf0 : f' (σ 0) = σ 0 := by rw [← hσ 0, hf']
     exact Subtype.ext (funext fun n ↦ hf0.trans (hconst n).symm),
   fun x ↦ by simp⟩
/-- Constructive retract smallness theorem with zero `Classical.choice`. -/
def smallTypeData_of_retract.{v, u₁, u₂} {X : Type u₁} {Y : Type u₂}
    (sr : SectionRetract X Y) (sY : SmallTypeData.{v, u₂} Y) : SmallTypeData.{v, u₁} X :=
  ⟨ShulmanChain sr sY.2, shulmanChainEquiv sr sY.2⟩
/-- Any retract `X` of a `v`-small type `Y` is `v`-small. -/
theorem small_of_retract.{v, u₁, u₂} {X : Type u₁} {Y : Type u₂} (sr : SectionRetract X Y)
    [hY : Small.{v} Y] : Small.{v} X :=
  let ⟨sY⟩ := nonempty_smallTypeData_iff_small.mpr hY
  nonempty_smallTypeData_iff_small.mp ⟨smallTypeData_of_retract sr sY⟩
/-- Every section into a `v`-small type `Y` is a `v`-small map (`IsSmallMap.{v}`). -/
theorem isSmallMap_sec_of_small.{v, u₁, u₂} {X : Type u₁} {Y : Type u₂} (sr : SectionRetract X Y)
    [Small.{v} Y] : IsSmallMap.{v} sr.sec :=
  have : Small.{v} X := small_of_retract sr; (isSmallMap_iff_small_domain sr.sec).mpr this

/-! ## Impredicativity: resizing axioms -/

/-- Data-level propositional resizing from universe `u` to universe `v`. -/
structure PropositionalResizingData.{u, v} where
  /-- Resize any subsingleton `P : Type u` to a `v`-small carrier `Y : Type v` with `Y ≃ P`. -/
  resize : ∀ (P : Type u) [Subsingleton P], SmallTypeData.{v, u} P
/-- Function coercion applying `PropositionalResizingData.{u, v}` directly to `P : Type u`. -/
instance instCoeFunPropositionalResizingData.{u, v} : CoeFun PropositionalResizingData.{u, v}
    (fun _ ↦ ∀ (P : Type u) [Subsingleton P], SmallTypeData.{v, u} P) := ⟨(·.resize)⟩
/-- Propositional resizing from `u` to `v`: every subsingleton in `Type u` is `v`-small. -/
def PropositionalResizing.{u, v} : Prop := ∀ (P : Type u), Subsingleton P → Small.{v} P
/-- Data-level `Ω`-resizing asserting that `Omega.{u}` is `v`-small. -/
structure OmegaResizingData.{u, v} where
  /-- Smallness witness `Σ Y : Type v, Y ≃ Omega.{u}`. -/
  smallData : SmallTypeData.{v, u + 1} Omega.{u}
/-- Propositional `Ω`-resizing asserting `Small.{v} Omega.{u}`. -/
def OmegaResizing.{u, v} : Prop := Small.{v} Omega.{u}
/-- Data-level `Ω_¬¬`-resizing asserting that `OmegaNotNot.{u}` is `v`-small. -/
structure OmegaNotNotResizingData.{u, v} where
  /-- Smallness witness `Σ Y : Type v, Y ≃ OmegaNotNot.{u}`. -/
  smallData : SmallTypeData.{v, u + 1} OmegaNotNot.{u}
/-- Propositional `Ω_¬¬`-resizing asserting `Small.{v} OmegaNotNot.{u}`. -/
def OmegaNotNotResizing.{u, v} : Prop := Small.{v} OmegaNotNot.{u}
/-- Constructive resizing of `P.El` to `Type v` from `OmegaResizingData` via `φ P = φ ⊤`. -/
def smallTypeData_el_of_omegaResizingData.{u, v} (h : OmegaResizingData.{u, v}) (P : Omega.{u}) :
    SmallTypeData.{v, u} P.El :=
  ⟨ULift.{v, 0} (PLift (h.smallData.2.symm P = h.smallData.2.symm ⊤)),
   ⟨fun u ↦ ULift.up ⟨(h.smallData.2.symm.injective u.down.down).symm ▸ Omega.hold_top.{u}⟩,
    fun x ↦ ULift.up ⟨congrArg h.smallData.2.symm
      (Omega.ext ⟨fun _ ↦ trivial, fun _ ↦ x.down.down⟩)⟩,
    fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩
/-- `OmegaResizing.{u, v}` implies `PropositionalResizing.{u, v}`. -/
theorem propositionalResizing_of_omegaResizing.{u, v} (h : OmegaResizing.{u, v}) :
    PropositionalResizing.{u, v} := fun P _ ↦ by
  obtain ⟨s⟩ := nonempty_smallTypeData_iff_small.mpr h
  exact nonempty_smallTypeData_iff_small.mp
    ⟨(smallTypeData_el_of_omegaResizingData ⟨s⟩ (Omega.ofSubsingleton P)).ofEquiv
      ⟨fun u ↦ Classical.choice u.down.down, fun p ↦ .up ⟨⟨p⟩⟩,
       fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩
/-- Explicit constructive equivalence `Omega.{v} ≃ Omega.{u}` from mutual propositional resizing. -/
def omegaEquivOfPropositionalResizingData.{u, v} (ruv : PropositionalResizingData.{u, v})
    (rvu : PropositionalResizingData.{v, u}) : Omega.{v} ≃ Omega.{u} :=
  ⟨fun Q ↦ .ofSubsingleton (rvu Q.El).1, fun P ↦ .ofSubsingleton (ruv P.El).1,
   fun Q ↦ Omega.ext ((ruv _).2.nonempty_congr.trans
     (nonempty_el_iff.trans ((rvu Q.El).2.nonempty_congr.trans nonempty_el_iff))),
   fun P ↦ Omega.ext ((rvu _).2.nonempty_congr.trans
     (nonempty_el_iff.trans ((ruv P.El).2.nonempty_congr.trans nonempty_el_iff)))⟩
/-- Mutual propositional resizing between `u` and `v` constructively yields `OmegaResizingData`. -/
def omegaResizingData_of_propositionalResizingData.{u, v} (ruv : PropositionalResizingData.{u, v})
    (rvu : PropositionalResizingData.{v, u}) : OmegaResizingData.{u, v + 1} :=
  ⟨⟨Omega.{v}, omegaEquivOfPropositionalResizingData ruv rvu⟩⟩
/-- Mutual `PropositionalResizing` between `u` and `v` implies `OmegaResizing.{u, v + 1}`. -/
theorem omegaResizing_of_propositionalResizing.{u, v} (huv : PropositionalResizing.{u, v})
    (hvu : PropositionalResizing.{v, u}) : OmegaResizing.{u, v + 1} :=
  nonempty_smallTypeData_iff_small.mp ⟨(omegaResizingData_of_propositionalResizingData
    ⟨fun P hP ↦ Classical.choice (nonempty_smallTypeData_iff_small.mpr (huv P hP))⟩
    ⟨fun Q hQ ↦ Classical.choice (nonempty_smallTypeData_iff_small.mpr (hvu Q hQ))⟩).smallData⟩
/-- Constructive implication `ExcludedMiddleType.{u} → OmegaResizingData.{u, 0}` without choice. -/
def omegaResizingData_of_excludedMiddle.{u} (em : ExcludedMiddleType.{u}) :
    OmegaResizingData.{u, 0} := ⟨⟨TwoType.{0}, twoEquivOmegaOfExcludedMiddle.{0, u} em⟩⟩
/-- Propositional form: `ExcludedMiddlePropIn.{u}` implies `OmegaResizing.{u, 0}`. -/
theorem omegaResizing_of_excludedMiddle.{u} (h : ExcludedMiddlePropIn.{u}) : OmegaResizing.{u, 0} :=
  nonempty_smallTypeData_iff_small.mp ⟨(omegaResizingData_of_excludedMiddle
    fun P ↦ Classical.choice (h P.El inferInstance)).smallData⟩
/-- Constructive implication `WeakExcludedMiddleType.{u} → OmegaNotNotResizingData.{u, 0}`. -/
def omegaNotNotResizingData_of_weakExcludedMiddle.{u} (wem : WeakExcludedMiddleType.{u}) :
    OmegaNotNotResizingData.{u, 0} := ⟨⟨TwoType.{0}, twoEquivOmegaNotNotOfWeakExcludedMiddle wem⟩⟩
/-- `Nonempty WeakExcludedMiddleType.{u}` implies `OmegaNotNotResizing.{u, 0}`. -/
theorem omegaNotNotResizing_of_weakExcludedMiddle.{u} :
    Nonempty WeakExcludedMiddleType.{u} → OmegaNotNotResizing.{u, 0} := fun ⟨w⟩ ↦
  nonempty_smallTypeData_iff_small.mp ⟨(omegaNotNotResizingData_of_weakExcludedMiddle w).smallData⟩
end Papers.arxiv_2301_12405
