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

public import Mathlib.Data.Part
public import Papers.arxiv_2301_12405.BasicDcpo
public import Papers.arxiv_2301_12405.LogicAndResizing

/-!
# Basic Domain Theory: Escardó–Knapp Lifting Monad and Free Pointed Dcpos

Chapter 3, Section 3.4 (`mainmatter/basic-domain-theory.tex`, lines 600–1193) of Tom de Jong,
*Domain Theory in Constructive and Predicative Univalent Foundations* (`arXiv:2301.12405v8`),
formalized under standard Lean axioms.

## Source correspondence

- §3.2 & §3.4 (`flat-gives-LPO`) → `DiscretePoset.free_vdcpo`, `FlatPointed`,
  `flatSearchChain`, `lpoType_of_omegaCompleteData_flatNat`, `lpoProp_of_isVdcpo_flatNat`
- §3.4 (`def:lifting-bot`, `lifting-is-plus-one-iff-em`, `lifting-equality`) →
  `Lifting`, `Lifting.eta`, `Lifting.bot`, `Lifting.equivPart`,
  `Lifting.forallIsEquivDataSumElimEquivEM`, `Lifting.ext_iff`, `Lifting.eq_iff_biimpl_comm`
- §3.4 (`lifting-is-monad`, `eta-ext`, `ext-eta`, `comp-ext`, `def:lifting-functor`) →
  `Lifting.kleisliExt`, `Lifting.kleisliExt_eta`,
  `Lifting.kleisliExt_apply_eta`, `Lifting.kleisliExt_comp`, `Lifting.map`
- §3.4 (`lifting-order`, `lifting-is-pointed-dcpo`, `lifting-extension-is-continuous`,
  `lifting-element-as-sup`, `lifting-is-free`, `lifting-is-free2`) →
  `Lifting.le_iff_exists_map`, `Lifting.isLocallySmallOrder`, `Lifting.kleisliExtScottHom`,
  `Lifting.eq_subsingletonSup_eta`, `Lifting.free_pointed_vdcpo`, `IsSubsingletonComplete`,
  `Lifting.free_subsingletonComplete`
- §3.4 (`lifting-order-alt`, `lifting-is-pointed-dcpo-alt`, `lifting-is-free3`) →
  `LiftingPoset`, `LiftingPoset.etaScottHom`, `LiftingPoset.free_pointed_vdcpo`

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2301_12405

/-! ## Discretely ordered sets as free `v`-dcpos -/

/-- Type wrapper equipping `X : Type u` with the discrete partial order `x ≤ y ↔ x = y`. -/
@[ext] structure DiscretePoset.{u} (X : Type u) : Type u where
  /-- Underlying element of `X`. -/
  val : X
/-- Discrete partial order on `DiscretePoset X`, where `x ≤ y` holds precisely when `x = y`. -/
instance instPartialOrderDiscretePoset.{u} {X : Type u} : PartialOrder (DiscretePoset X) where
  le x y := x = y; le_refl _ := rfl; le_trans _ _ _ := Eq.trans; le_antisymm _ _ h _ := h
@[simp] theorem DiscretePoset.le_iff.{u} {X : Type u} {x y : DiscretePoset X} : x ≤ y ↔ x = y :=
  Iff.rfl
/-- Every semidirected family in a discretely ordered type is weakly constant. -/
theorem DiscretePoset.isConstantMap_of_isSemidirected.{v, u} {I : Type v} {X : Type u}
    {α : I → DiscretePoset X} (hα : IsSemidirected α) : IsConstantMap α :=
  fun i j ↦ let ⟨_, hik, hjk⟩ := hα i j; hik.trans hjk.symm
/-- Every discretely ordered type `DiscretePoset X` is a `v`-dcpo for any universe `v`. -/
instance instIsVdcpoDiscretePoset.{v, u} {X : Type u} : IsVdcpo.{v, u} (DiscretePoset X) where
  exists_sup_of_directed α hα :=
    let ⟨i₀⟩ := hα.nonempty; let hc := DiscretePoset.isConstantMap_of_isSemidirected hα.semidirected
    ⟨α i₀, ⟨fun i ↦ hc i i₀, fun _ hy ↦ hy i₀⟩⟩
/-- Any function out of `DiscretePoset X` into a poset `D` is `v`-Scott continuous. -/
theorem DiscretePoset.isVdcpoContinuous.{v, u, u'} {X : Type u} {D : Type u'} [PartialOrder D]
    (f : DiscretePoset X → D) : IsVdcpoContinuous.{v} f := fun α hα ↦ by
  obtain ⟨i₀⟩ := hα.nonempty; have hc := DiscretePoset.isConstantMap_of_isSemidirected hα.2
  rw [IsSupFamily.dirSup_eq hα ⟨fun i ↦ hc i i₀, fun _ hy ↦ hy i₀⟩]
  exact ⟨fun i ↦ by simp only [Function.comp_apply, hc i i₀]; exact le_rfl, fun _ hy ↦ hy i₀⟩
/-- Universal property of `DiscretePoset X` as the free `v`-dcpo on a set `X`. -/
theorem DiscretePoset.free_vdcpo.{v, u, u'} {X : Type u} {D : Type u'} [PartialOrder D]
    [IsVdcpo.{v} D] (f : X → D) :
    ∃! fBar : VScottHom.{v} (DiscretePoset X) D, ∀ x : X, fBar ⟨x⟩ = f x :=
  ⟨⟨fun w ↦ f w.val, DiscretePoset.isVdcpoContinuous _⟩, fun _ ↦ rfl,
   fun _ hg ↦ VScottHom.ext fun ⟨x⟩ ↦ hg x⟩

/-! ## Flat pointed sets and reduction of `ω`-completeness of `ℕ_⊥` to LPO -/

/-- Flat pointed type `X_⊥` adjoining a least element `bot` to a discretely ordered set `X`. -/
inductive FlatPointed.{u} (X : Type u) : Type u
  /-- The adjoined least element `⊥`. -/
  | bot : FlatPointed X
  /-- Inclusion of a total element `x : X`. -/
  | eta (x : X) : FlatPointed X
namespace FlatPointed
universe u
variable {X : Type u}
/-- Canonical equivalence between `FlatPointed X` and `X ⊕ PUnit`. -/
def equivSumPUnit (X : Type u) : FlatPointed X ≃ X ⊕ PUnit.{1} :=
  ⟨fun | .bot => .inr .unit | .eta x => .inl x, fun | .inl x => .eta x | .inr _ => .bot,
   fun | .bot | .eta _ => rfl, fun | .inl _ | .inr .unit => rfl⟩
/-- Flat partial order on `FlatPointed X`: `x ≤ y` iff `x = .bot` or `x = y`. -/
instance instPartialOrder : PartialOrder (FlatPointed X) where
  le x y := x = .bot ∨ x = y; le_refl _ := Or.inr rfl
  le_trans _ _ _ | Or.inl rfl, _ => Or.inl rfl | Or.inr rfl, h => h
  le_antisymm _ _ | Or.inl rfl, Or.inl hy | Or.inl rfl, Or.inr hy => hy.symm | Or.inr hx, _ => hx
/-- Least element `⊥ = .bot` on `FlatPointed X`. -/
instance instOrderBot : OrderBot (FlatPointed X) where bot := .bot; bot_le _ := Or.inl rfl
theorem bot_eq : (.bot : FlatPointed X) = ⊥ := rfl
@[simp] theorem bot_eq_ctor : (⊥ : FlatPointed X) = .bot := rfl
theorem le_iff {x y : FlatPointed X} : x ≤ y ↔ x = ⊥ ∨ x = y := Iff.rfl
theorem eta_ne_bot (x : X) : FlatPointed.eta x ≠ ⊥ := by rintro ⟨⟩
theorem bot_ne_eta (x : X) : (⊥ : FlatPointed X) ≠ FlatPointed.eta x := by rintro ⟨⟩
theorem eta_injective : Function.Injective (@FlatPointed.eta X) := fun _ _ h ↦ by cases h; rfl
theorem eta_inj {x y : X} : FlatPointed.eta x = FlatPointed.eta y ↔ x = y :=
  ⟨fun h ↦ eta_injective h, congrArg _⟩
@[simp] theorem eta_le_iff {x : X} {y : FlatPointed X} :
    FlatPointed.eta x ≤ y ↔ y = FlatPointed.eta x :=
  ⟨fun | Or.inl h => (eta_ne_bot x h).elim | Or.inr h => h.symm, fun h ↦ Or.inr h.symm⟩
end FlatPointed
/-- Monotone search chain `ℕ → FlatPointed ℕ` returning the least `k ≤ n` with `α k = true`. -/
def flatSearchChain (α : ℕ → Bool) : ℕ → FlatPointed ℕ
  | 0 => if α 0 then .eta 0 else ⊥
  | n + 1 => match flatSearchChain α n with
    | .eta k => .eta k | .bot => if α (n + 1) then .eta (n + 1) else ⊥
/-- The search chain `flatSearchChain α` is monotone in `FlatPointed ℕ`. -/
theorem flatSearchChain_monotone (α : ℕ → Bool) : Monotone (flatSearchChain α) :=
  monotone_nat_of_le_succ fun n ↦ by
    dsimp only [flatSearchChain]; cases flatSearchChain α n <;> [exact bot_le; exact le_rfl]
private theorem flatSearchChain_spec (α : ℕ → Bool) : ∀ n : ℕ,
    (∀ k, flatSearchChain α n = .eta k → α k = true) ∧ (flatSearchChain α n = ⊥ → α n = false)
  | 0 => by dsimp only [flatSearchChain]; split_ifs with h0; exacts
      [⟨fun _ h ↦ FlatPointed.eta_injective h ▸ h0, by simp⟩,
       ⟨by simp, fun _ ↦ Bool.eq_false_iff.mpr h0⟩]
  | n + 1 => by
    obtain ⟨h₁, _⟩ := flatSearchChain_spec α n; dsimp only [flatSearchChain]
    cases hn : flatSearchChain α n with
    | eta k => exact ⟨fun _ hm ↦ FlatPointed.eta_injective hm ▸ h₁ k hn, by simp⟩
    | bot => split_ifs with hn1; exacts
        [⟨fun _ h ↦ FlatPointed.eta_injective h ▸ hn1, by simp⟩,
         ⟨by simp, fun _ ↦ Bool.eq_false_iff.mpr hn1⟩]
/-- Constructive derivation of `LPOType` from specified suprema of `ℕ`-chains in `FlatPointed ℕ`. -/
def lpoType_of_omegaCompleteData_flatNat
    (hω : ∀ c : ℕ → FlatPointed ℕ, Monotone c → { s : FlatPointed ℕ // IsSupFamily c s }) :
    LPOType := fun α ↦
  match hω (flatSearchChain α) (flatSearchChain_monotone α) with
  | ⟨.eta k, hs⟩ => match hk : α k with
    | true => .inl (Trunc.mk ⟨k, hk⟩)
    | false => (FlatPointed.eta_ne_bot k <| le_bot_iff.mp <| hs.2 ⊥ fun n ↦ by
      cases hn : flatSearchChain α n with
      | bot => exact le_rfl
      | eta m =>
        have hmk := FlatPointed.eta_injective (FlatPointed.eta_le_iff.mp (hn ▸ hs.1 n))
        exact Bool.noConfusion ((hmk.symm ▸ (flatSearchChain_spec α n).1 m hn).symm.trans hk)).elim
  | ⟨.bot, hs⟩ => .inr <| truncRecSubsingleton fun ⟨n, hn⟩ ↦ False.elim <| by
    cases hc : flatSearchChain α n with
    | bot => exact Bool.noConfusion (((flatSearchChain_spec α n).2 hc).symm.trans hn)
    | eta m => exact FlatPointed.eta_ne_bot m (le_bot_iff.mp (hc ▸ hs.1 n))
/-- Constructive derivation of `LPOType` from `Type 0`-dcpo data on `FlatPointed ℕ`. -/
def lpoType_of_vdcpoData_flatNat (hd : VdcpoData.{0, 0} (FlatPointed ℕ)) : LPOType :=
  lpoType_of_omegaCompleteData_flatNat fun c hc ↦
    let ⟨s, hs⟩ := hd (liftNatChain.{0} c) (isDirectedFamily_liftNatChain hc)
    ⟨s, ⟨fun n ↦ hs.1 (n, .unit), fun y hy ↦ hs.2 y fun ⟨n, _⟩ ↦ hy n⟩⟩
/-- If `FlatPointed ℕ` is `ω`-complete, then Bishop's limited principle of omniscience holds. -/
theorem lpoProp_of_omegaComplete_flatNat
    (hω : ∀ c : ℕ → FlatPointed ℕ, Monotone c → ∃ s : FlatPointed ℕ, IsSupFamily c s) : LPOProp :=
  fun α ↦ ⟨lpoType_of_omegaCompleteData_flatNat
    (fun c hc ↦ Classical.indefiniteDescription _ (hω c hc)) α⟩
/-- If `FlatPointed ℕ` is a `Type 0`-dcpo, then Bishop's limited principle of omniscience holds. -/
theorem lpoProp_of_isVdcpo_flatNat (h : IsVdcpo.{0, 0} (FlatPointed ℕ)) : LPOProp :=
  lpoProp_of_omegaComplete_flatNat fun c hc ↦ @exists_sup_nat_chain.{0} (FlatPointed ℕ) _ h c hc

/-! ## Escardó–Knapp lifting monad, pointed `v`-dcpo structure, and free universal properties -/

/-- The Escardó–Knapp lifting `Σ P : Omega.{v}, (P.El → X)` of partial elements of `X : Type u`. -/
def Lifting.{v, u} (X : Type u) : Type (max (v + 1) u) := Σ P : Omega.{v}, (P.El → X)
theorem Lifting_def.{v, u} (X : Type u) : Lifting.{v, u} X = (Σ P : Omega.{v}, P.El → X) := rfl
namespace Lifting
/-- Canonical inhabitant of `(⊤ : Omega.{v}).El` in `Type v`. -/
def topEl.{v} : (⊤ : Omega.{v}).El := ULift.up ⟨Omega.hold_top.{v}⟩
section Core
universe v u
variable {X : Type u}
/-- Unit `η_X : X → Lifting.{v, u} X` embedding a total element `x` as `⟨⊤, fun _ ↦ x⟩`. -/
def eta (x : X) : Lifting.{v, u} X := ⟨⊤, fun _ ↦ x⟩
/-- Undefined partial element `⟨⊥, _⟩ : Lifting.{v, u} X`. -/
def bot : Lifting.{v, u} X := ⟨⊥, fun h ↦ h.down.down.elim⟩
/-- First projection `Lifting.{v, u} X → Omega.{v}` extracting the definedness proposition. -/
def isDefined (l : Lifting.{v, u} X) : Omega.{v} := l.1
/-- Second projection extracting the partial value map `l.isDefined.El → X`. -/
def liftValue (l : Lifting.{v, u} X) : l.isDefined.El → X := l.2
@[simp] theorem isDefined_mk (P : Omega.{v}) (φ : P.El → X) :
    isDefined (⟨P, φ⟩ : Lifting.{v, u} X) = P := rfl
@[simp] theorem liftValue_mk (P : Omega.{v}) (φ : P.El → X) :
    liftValue (⟨P, φ⟩ : Lifting.{v, u} X) = φ := rfl
@[simp] theorem mk_isDefined_liftValue (l : Lifting.{v, u} X) :
    (⟨l.isDefined, l.liftValue⟩ : Lifting.{v, u} X) = l := rfl
@[simp] theorem isDefined_eta (x : X) : (Lifting.eta.{v, u} x).isDefined = ⊤ := rfl
@[simp] theorem liftValue_eta (x : X) (p : (Lifting.eta.{v, u} x).isDefined.El) :
    (Lifting.eta.{v, u} x).liftValue p = x := rfl
theorem hold_isDefined_eta (x : X) : (Lifting.eta.{v, u} x).isDefined.Hold := Omega.hold_top
theorem liftValue_eq_of_eq {l m : Lifting.{v, u} X} (h : l = m) (p : l.isDefined.El)
    (q : m.isDefined.El) : l.liftValue p = m.liftValue q := by
  cases h; exact congrArg _ (Subsingleton.elim p q)
/-- Extensionality for partial elements in `Lifting.{v, u} X`. -/
theorem ext {l m : Lifting.{v, u} X} (h₁ : l.isDefined.Hold ↔ m.isDefined.Hold)
    (h₂ : ∀ (p : l.isDefined.El) (q : m.isDefined.El), l.liftValue p = m.liftValue q) : l = m := by
  obtain ⟨P, φ⟩ := l; obtain ⟨Q, ψ⟩ := m; cases (Omega.ext h₁ : P = Q)
  exact congrArg (Sigma.mk P) (funext fun p ↦ h₂ p p)
/-- Characterization of equality in `Lifting.{v, u} X` via an equivalence of definedness types. -/
theorem ext_iff {l m : Lifting.{v, u} X} :
    l = m ↔ ∃ h : l.isDefined.El ≃ m.isDefined.El, ∀ p, l.liftValue p = m.liftValue (h p) :=
  ⟨fun h ↦ by cases h; exact ⟨Equiv.refl _, fun _ ↦ rfl⟩, fun ⟨e, he⟩ ↦
    ext (elEquiv_iff.mp ⟨e⟩) fun p q ↦ (he p).trans (congrArg _ (Subsingleton.elim (e p) q))⟩
/-- Logical-equivalence and commuting-triangle characterization of equality in `Lifting`. -/
theorem eq_iff_biimpl_comm {l m : Lifting.{v, u} X} :
    l = m ↔ ∃ e : (l.isDefined.El → m.isDefined.El) × (m.isDefined.El → l.isDefined.El),
      ∀ q : m.isDefined.El, l.liftValue (e.2 q) = m.liftValue q :=
  ⟨fun h ↦ by cases h; exact ⟨(id, id), fun _ ↦ rfl⟩,
   fun ⟨⟨e₁, e₂⟩, hc⟩ ↦ ext ⟨fun h ↦ (e₁ ⟨⟨h⟩⟩).down.down, fun h ↦ (e₂ ⟨⟨h⟩⟩).down.down⟩
     fun p q ↦ (congrArg l.liftValue (Subsingleton.elim p (e₂ q))).trans (hc q)⟩
/-- Any definedness witness `p : l.isDefined.El` identifies `l` with `eta (l.liftValue p)`. -/
theorem eq_eta_of_el (l : Lifting.{v, u} X) (p : l.isDefined.El) :
    l = Lifting.eta (l.liftValue p) :=
  ext ⟨fun _ ↦ Omega.hold_top, fun _ ↦ p.down.down⟩ fun q _ ↦ congrArg _ (Subsingleton.elim q p)
/-- The unit `Lifting.eta` is injective. -/
theorem eta_injective : Function.Injective (@Lifting.eta.{v, u} X) :=
  fun _ _ h ↦ liftValue_eq_of_eq h topEl.{v} topEl.{v}
@[simp] theorem eta_inj {x y : X} : Lifting.eta.{v, u} x = Lifting.eta.{v, u} y ↔ x = y :=
  ⟨fun h ↦ eta_injective h, congrArg _⟩
end Core
end Lifting
/-- Partial order on `Lifting.{v, u} X` given by `l ≤ m ↔ (l.isDefined.El → l = m)`. -/
instance instPartialOrderLifting.{v, u} {X : Type u} : PartialOrder (Lifting.{v, u} X) where
  le l m := l.isDefined.El → l = m; le_refl _ _ := rfl
  le_trans _ _ _ hlm hmn p := (hlm p).trans (hmn (hlm p ▸ p))
  le_antisymm _ _ hlm hml := Lifting.ext
    ⟨fun hP ↦ hlm ⟨⟨hP⟩⟩ ▸ hP, fun hQ ↦ (hml ⟨⟨hQ⟩⟩).symm ▸ hQ⟩
    fun p q ↦ Lifting.liftValue_eq_of_eq (hlm p) p q
/-- Least element `⊥ = Lifting.bot` on `Lifting.{v, u} X`. -/
instance instOrderBotLifting.{v, u} {X : Type u} : OrderBot (Lifting.{v, u} X) where
  bot := Lifting.bot; bot_le _ p := p.down.down.elim
namespace Lifting
section PartEMAndSup
universe v u
variable {X : Type u}
@[simp] theorem bot_eq : (Lifting.bot.{v, u} : Lifting.{v, u} X) = ⊥ := rfl
@[simp] theorem isDefined_bot : (⊥ : Lifting.{v, u} X).isDefined = ⊥ := rfl
theorem not_hold_isDefined_bot : ¬ (⊥ : Lifting.{v, u} X).isDefined.Hold :=
  Omega.not_hold_bot
@[simp] theorem eta_ne_bot (x : X) : Lifting.eta.{v, u} x ≠ ⊥ :=
  fun h ↦ Omega.bot_ne_top (congrArg isDefined h).symm
@[simp] theorem bot_ne_eta (x : X) : (⊥ : Lifting.{v, u} X) ≠ eta.{v, u} x := (eta_ne_bot x).symm
theorem eq_bot_iff {l : Lifting.{v, u} X} : l = ⊥ ↔ ¬ l.isDefined.Hold :=
  ⟨fun h ↦ h ▸ Omega.not_hold_bot,
   fun hn ↦ ext ⟨fun h ↦ (hn h).elim, False.elim⟩ fun p _ ↦ (hn p.down.down).elim⟩
/-- Constructive equivalence between `Lifting.{v, u} X` and `ULift.{v + 1, u} (Part X)`. -/
def equivPart (X : Type u) : Lifting.{v, u} X ≃ ULift.{v + 1, u} (Part X) :=
  ⟨fun l ↦ ULift.up ⟨l.isDefined.Hold, fun h ↦ l.liftValue ⟨⟨h⟩⟩⟩,
   fun o ↦ ⟨Omega.mkProp o.down.Dom, fun p ↦ o.down.get p.down.down⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem dom_equivPart (X : Type u) (l : Lifting.{v, u} X) :
    (equivPart.{v, u} X l).down.Dom ↔ l.isDefined.Hold := Iff.rfl
@[simp] theorem get_equivPart (X : Type u) (l : Lifting.{v, u} X) (h : l.isDefined.Hold) :
    (equivPart.{v, u} X l).down.get h = l.liftValue ⟨⟨h⟩⟩ := rfl
@[simp] theorem equivPart_eta (X : Type u) (x : X) :
    equivPart.{v, u} X (Lifting.eta x) = ULift.up (Part.some x) := rfl
@[simp] theorem equivPart_bot (X : Type u) : equivPart.{v, u} X ⊥ = ULift.up Part.none := rfl
@[simp] theorem equivPart_symm_some (X : Type u) (x : X) :
    (equivPart.{v, u} X).symm (ULift.up (Part.some x)) = Lifting.eta x := rfl
@[simp] theorem equivPart_symm_none (X : Type u) :
    (equivPart.{v, u} X).symm (ULift.up Part.none) = ⊥ :=
  ext ⟨False.elim, False.elim⟩ fun p _ ↦ p.down.down.elim
/-- Canonical coproduct comparison map `[η, const_⊥] : X ⊕ PUnit → Lifting.{v, u} X`. -/
def fromSumPUnit.{w} (X : Type u) : X ⊕ PUnit.{w + 1} → Lifting.{v, u} X := Sum.elim eta fun _ ↦ ⊥
/-- Constructive equivalence `(X ⊕ PUnit) ≃ Lifting.{v, u} X` induced by excluded middle in `v`. -/
def sumPUnitEquivOfExcludedMiddle.{w} (em : ExcludedMiddleType.{v}) (X : Type u) :
    (X ⊕ PUnit.{w + 1}) ≃ Lifting.{v, u} X where
  toFun := fromSumPUnit X
  invFun l := match em l.isDefined with | .inl p => .inl (l.liftValue p) | .inr _ => .inr .unit
  left_inv
    | .inl x => by dsimp only [fromSumPUnit, Sum.elim_inl]; cases em (Lifting.eta x).isDefined with
      | inl _ => rfl | inr np => exact PEmpty.elim (np topEl.{v})
    | .inr .unit => by dsimp only [fromSumPUnit, Sum.elim_inr]; cases em (⊥ : Lifting X).isDefined
      with | inl p => exact p.down.down.elim | inr _ => rfl
  right_inv l := by dsimp only; cases em l.isDefined with
    | inl p => exact (eq_eta_of_el l p).symm
    | inr np => exact ext ⟨False.elim, fun h ↦ PEmpty.elim (np ⟨⟨h⟩⟩)⟩ fun p _ ↦ p.down.down.elim
/-- Constructive equivalence between `Lifting.{v, u} PUnit` and `Omega.{v}`. -/
def punitEquivOmega : Lifting.{v, u} PUnit.{u + 1} ≃ Omega.{v} :=
  ⟨isDefined, fun P ↦ ⟨P, fun _ ↦ PUnit.unit⟩, fun _ ↦ ext Iff.rfl fun _ _ ↦ rfl, fun _ ↦ rfl⟩
/-- Constructive equivalence between `Lifting.{v, u} PEmpty` and `PUnit`. -/
def pemptyEquivPUnit : Lifting.{v, u} PEmpty.{u + 1} ≃ PUnit.{1} :=
  ⟨fun _ ↦ .unit, fun _ ↦ ⊥, fun l ↦ (eq_bot_iff.mpr fun h ↦ (l.liftValue ⟨⟨h⟩⟩).elim).symm,
   fun _ ↦ rfl⟩
/-- Constructive equivalence showing `[η, const_⊥]` is an equivalence iff `ExcludedMiddleType`. -/
def forallIsEquivDataSumElimEquivEM.{w} :
    (∀ X : Type u,
      IsEquivData (Sum.elim (@Lifting.eta.{v, u} X) (fun _ : PUnit.{w + 1} ↦ Lifting.bot))) ≃
      ExcludedMiddleType.{v} :=
  ⟨fun h ↦ excludedMiddleTypeEquivEqBotOrTop.symm fun P ↦
     match (h PUnit.{u + 1} ⟨P, fun _ ↦ PUnit.unit⟩).center with
     | ⟨.inl .unit, hP⟩ => .inr ⟨(congrArg isDefined hP).symm⟩
     | ⟨.inr .unit, hP⟩ => .inl ⟨(congrArg isDefined hP).symm⟩,
   fun em X ↦ (InvertibleData.ofEquiv (sumPUnitEquivOfExcludedMiddle em X)).toIsEquivData,
   fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
/-- Propositional form: `[η, const_⊥]` is bijective for all `X` iff excluded middle holds in `v`. -/
theorem forall_bijective_sumElim_iff_em.{w} :
    (∀ X : Type u, Function.Bijective
      (Sum.elim (@Lifting.eta.{v, u} X) (fun _ : PUnit.{w + 1} ↦ Lifting.bot))) ↔
      ExcludedMiddlePropIn.{v} := by
  refine ⟨fun hbij ↦ excludedMiddle_tfae_1_to_6.{v, 0}.2.2.2.2.2.2
    (excludedMiddle_tfae_1_to_6.{v, 0}.2.2.2.2.2.1
      (excludedMiddle_tfae_1_to_6.{v, 0}.2.2.2.2.1 fun P ↦ ?_)), fun hem X ↦
    (sumPUnitEquivOfExcludedMiddle (fun P ↦ Classical.choice (hem P.El inferInstance)) X).bijective⟩
  obtain ⟨⟨⟩ | ⟨⟩, hs⟩ := (hbij PUnit.{u + 1}).2 ⟨P, fun _ ↦ PUnit.unit⟩
  exacts [Or.inr (congrArg isDefined hs).symm, Or.inl (congrArg isDefined hs).symm]
theorem le_iff {l m : Lifting.{v, u} X} : l ≤ m ↔ (l.isDefined.El → l = m) := Iff.rfl
/-- Equivalence between `l ≤ m` and existence of a definedness map commuting with `liftValue`. -/
theorem le_iff_exists_map {l m : Lifting.{v, u} X} : l ≤ m ↔
    ∃ f : l.isDefined.El → m.isDefined.El, ∀ p, l.liftValue p = m.liftValue (f p) :=
  ⟨fun hlm ↦ ⟨fun p ↦ hlm p ▸ p, fun p ↦ liftValue_eq_of_eq (hlm p) p (hlm p ▸ p)⟩,
   fun ⟨f, hf⟩ p ↦ ext ⟨fun _ ↦ (f p).down.down, fun _ ↦ p.down.down⟩ fun p' q ↦
     (congrArg l.liftValue (Subsingleton.elim p' p)).trans
       ((hf p).trans (congrArg m.liftValue (Subsingleton.elim (f p) q)))⟩
/-- Constructive `Type (max v u)` equivalence for the verbose order on `Lifting`. -/
def leVerboseEquiv (l m : Lifting.{v, u} X) :
    (Σ f : l.isDefined.El → m.isDefined.El,
      ∀ p : l.isDefined.El, PLift (l.liftValue p = m.liftValue (f p))) ≃ PLift (l ≤ m) :=
  have _ : Subsingleton (Σ f : l.isDefined.El → m.isDefined.El,
      ∀ p : l.isDefined.El, PLift (l.liftValue p = m.liftValue (f p))) := subsingleton_sigma
  ⟨fun ⟨f, hf⟩ ↦ ⟨le_iff_exists_map.mpr ⟨f, fun p ↦ (hf p).down⟩⟩,
   fun ⟨hlm⟩ ↦ ⟨fun p ↦ hlm p ▸ p, fun p ↦ ⟨liftValue_eq_of_eq (hlm p) p (hlm p ▸ p)⟩⟩,
   fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
@[simp] theorem eta_le_iff {x : X} {l : Lifting.{v, u} X} :
    Lifting.eta x ≤ l ↔ l = Lifting.eta x := ⟨fun h ↦ (h topEl.{v}).symm, fun h _ ↦ h.symm⟩
theorem isDefined_mono {l m : Lifting.{v, u} X} (h : l ≤ m) : l.isDefined ≤ m.isDefined :=
  fun hP ↦ h ⟨⟨hP⟩⟩ ▸ hP
/-- Order isomorphism `Lifting.{v, u} PUnit ≃o Omega.{v}`. -/
def punitOrderIsoOmega : Lifting.{v, u} PUnit.{u + 1} ≃o Omega.{v} :=
  ⟨punitEquivOmega,
   ⟨fun h p ↦ ext ⟨fun _ ↦ h p.down.down, fun _ ↦ p.down.down⟩ fun _ _ ↦ rfl, isDefined_mono⟩⟩
/-- Total evaluation map `(Σ i : I, (α i).isDefined.El) → X` of an indexed family in `Lifting`. -/
def semidirTotalMap {I : Type v} (α : I → Lifting.{v, u} X)
    (w : Σ i : I, (α i).isDefined.El) : X := (α w.1).liftValue w.2
/-- For any semidirected family `α`, `semidirTotalMap α` is weakly constant. -/
theorem isConstantMap_semidirTotalMap {I : Type v} {α : I → Lifting.{v, u} X}
    (hα : IsSemidirected α) : IsConstantMap (semidirTotalMap α) := fun ⟨i, p⟩ ⟨j, q⟩ ↦
  let ⟨_, hik, hjk⟩ := hα i j; liftValue_eq_of_eq ((hik p).trans (hjk q).symm) p q
/-- Factored value map `Trunc (Σ i : I, (α i).isDefined.El) → X` via `factorThroughTrunc`. -/
def semidirFactorValue {I : Type v} {α : I → Lifting.{v, u} X} (hα : IsSemidirected α) :
    Trunc (Σ i : I, (α i).isDefined.El) → X :=
  factorThroughTrunc (semidirTotalMap α) (isConstantMap_semidirTotalMap hα)
@[simp] theorem semidirFactorValue_mk {I : Type v} {α : I → Lifting.{v, u} X}
    (hα : IsSemidirected α) (i : I) (p : (α i).isDefined.El) :
    semidirFactorValue hα (Trunc.mk ⟨i, p⟩) = (α i).liftValue p :=
  factorThroughTrunc_mk (semidirTotalMap α) (isConstantMap_semidirTotalMap hα) ⟨i, p⟩
private noncomputable def supOfSemidirected {I : Type v} (α : I → Lifting.{v, u} X)
    (hα : IsSemidirected α) : Lifting.{v, u} X :=
  ⟨Omega.mkProp.{v} (∃ i : I, (α i).isDefined.Hold), fun r ↦
    semidirFactorValue hα (Classical.choice (let ⟨i, hi⟩ := r.down.down; ⟨Trunc.mk ⟨i, ⟨⟨hi⟩⟩⟩⟩))⟩
private theorem liftValue_supOfSemidirected {I : Type v} (α : I → Lifting.{v, u} X)
    (hα : IsSemidirected α) (i : I) (p : (α i).isDefined.El)
    (r : (supOfSemidirected α hα).isDefined.El) :
    (supOfSemidirected α hα).liftValue r = (α i).liftValue p :=
  (congrArg (semidirFactorValue hα) (Subsingleton.elim _ (Trunc.mk ⟨i, p⟩))).trans
    (semidirFactorValue_mk hα i p)
private theorem isSupFamily_supOfSemidirected {I : Type v} (α : I → Lifting.{v, u} X)
    (hα : IsSemidirected α) : IsSupFamily α (supOfSemidirected α hα) :=
  ⟨fun j ↦ le_iff_exists_map.mpr
     ⟨fun q ↦ ⟨⟨⟨j, q.down.down⟩⟩⟩, fun q ↦ (liftValue_supOfSemidirected α hα j q _).symm⟩,
   fun _ hy r ↦
     let ⟨i, hi⟩ := r.down.down; let p : (α i).isDefined.El := ⟨⟨hi⟩⟩
     ext ⟨fun _ ↦ hy i p ▸ hi, fun _ ↦ ⟨i, hi⟩⟩ fun r' qy ↦
       (liftValue_supOfSemidirected α hα i p r').trans (liftValue_eq_of_eq (hy i p) p qy)⟩
end PartEMAndSup
section MonadAPI
universe v u₁ u₂ u₃
variable {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
/-- Constructive Kleisli extension `f^# : Lifting.{v, u₁} X → Lifting.{v, u₂} Y` of `f`. -/
def kleisliExt (f : X → Lifting.{v, u₂} Y) (l : Lifting.{v, u₁} X) : Lifting.{v, u₂} Y :=
  ⟨Omega.mkProp.{v} (∃ p : l.isDefined.El, (f (l.liftValue p)).isDefined.Hold), fun r ↦
    let p₀ : l.isDefined.El := ⟨⟨match r.down.down with | ⟨p, _⟩ => p.down.down⟩⟩
    (f (l.liftValue p₀)).liftValue
      ⟨⟨match r.down.down with | ⟨p, hq⟩ => Subsingleton.elim p p₀ ▸ hq⟩⟩⟩
/-- Equivalence `(kleisliExt f l).isDefined.El ≃ Σ p : l.isDefined.El, (f (l.liftValue p)).1.El`. -/
def kleisliExtElEquiv (f : X → Lifting.{v, u₂} Y) (l : Lifting.{v, u₁} X) :
    (kleisliExt f l).isDefined.El ≃ Σ p : l.isDefined.El, (f (l.liftValue p)).isDefined.El :=
  have _ : Subsingleton (Σ p : l.isDefined.El, (f (l.liftValue p)).isDefined.El) :=
    subsingleton_sigma
  ⟨fun r ↦ let p₀ : l.isDefined.El := ⟨⟨match r.down.down with | ⟨p, _⟩ => p.down.down⟩⟩
     ⟨p₀, ⟨⟨match r.down.down with | ⟨p, hq⟩ => Subsingleton.elim p p₀ ▸ hq⟩⟩⟩,
   fun ⟨p, q⟩ ↦ ⟨⟨⟨p, q.down.down⟩⟩⟩, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
@[simp] theorem hold_isDefined_kleisliExt (f : X → Lifting.{v, u₂} Y) (l : Lifting.{v, u₁} X) :
    (kleisliExt f l).isDefined.Hold ↔
      ∃ p : l.isDefined.El, (f (l.liftValue p)).isDefined.Hold := Iff.rfl
theorem liftValue_kleisliExt (f : X → Lifting.{v, u₂} Y) (l : Lifting.{v, u₁} X)
    (p : l.isDefined.El) (q : (f (l.liftValue p)).isDefined.El)
    (r : (kleisliExt f l).isDefined.El) :
    (kleisliExt f l).liftValue r = (f (l.liftValue p)).liftValue q := rfl
/-- First Kleisli monad law: `η_X^# = id`. -/
@[simp] theorem kleisliExt_eta (l : Lifting.{v, u₁} X) : kleisliExt Lifting.eta l = l :=
  ext ⟨fun ⟨p, _⟩ ↦ p.down.down, fun h ↦ ⟨⟨⟨h⟩⟩, Omega.hold_top⟩⟩ fun _ _ ↦ rfl
/-- Second Kleisli monad law: `f^# (η_X x) = f x`. -/
@[simp] theorem kleisliExt_apply_eta (f : X → Lifting.{v, u₂} Y) (x : X) :
    kleisliExt f (Lifting.eta x) = f x :=
  ext ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨topEl.{v}, h⟩⟩ fun _ _ ↦ rfl
/-- Third Kleisli monad law: `(g^# ∘ f)^# = g^# ∘ f^#`. -/
theorem kleisliExt_comp (g : Y → Lifting.{v, u₃} Z) (f : X → Lifting.{v, u₂} Y)
    (l : Lifting.{v, u₁} X) : kleisliExt (kleisliExt g ∘ f) l = kleisliExt g (kleisliExt f l) :=
  ext ⟨fun ⟨p, q, hz⟩ ↦ ⟨⟨⟨⟨p, q.down.down⟩⟩⟩, hz⟩,
       fun ⟨r, hz⟩ ↦ let ⟨p, q⟩ := kleisliExtElEquiv f l r; ⟨p, q, hz⟩⟩ fun _ _ ↦ rfl
@[simp] theorem kleisliExt_bot (f : X → Lifting.{v, u₂} Y) : kleisliExt f ⊥ = ⊥ :=
  ext ⟨fun ⟨p, _⟩ ↦ p.down.down.elim, False.elim⟩
    fun r _ ↦ let ⟨p, _⟩ := r.down.down; p.down.down.elim
/-- Functorial action `Lifting.map f (P, φ) := (P, f ∘ φ)` of the lifting monad on `f : X → Y`. -/
def map (f : X → Y) (l : Lifting.{v, u₁} X) : Lifting.{v, u₂} Y := ⟨l.isDefined, f ∘ l.liftValue⟩
/-- Agreement between direct post-composition `Lifting.map f` and `(Lifting.eta ∘ f)^#`. -/
theorem map_eq_kleisliExt (f : X → Y) (l : Lifting.{v, u₁} X) :
    Lifting.map f l = kleisliExt (Lifting.eta ∘ f) l :=
  ext ⟨fun h ↦ ⟨⟨⟨h⟩⟩, Omega.hold_top⟩, fun ⟨p, _⟩ ↦ p.down.down⟩ fun _ _ ↦ rfl
@[simp] theorem isDefined_map (f : X → Y) (l : Lifting.{v, u₁} X) :
    (Lifting.map f l).isDefined = l.isDefined := rfl
@[simp] theorem liftValue_map (f : X → Y) (l : Lifting.{v, u₁} X) (p : l.isDefined.El) :
    (Lifting.map f l).liftValue p = f (l.liftValue p) := rfl
@[simp] theorem map_id (l : Lifting.{v, u₁} X) : Lifting.map id l = l := rfl
theorem map_comp (g : Y → Z) (f : X → Y) (l : Lifting.{v, u₁} X) :
    Lifting.map (g ∘ f) l = Lifting.map g (Lifting.map f l) := rfl
@[simp] theorem map_eta (f : X → Y) (x : X) :
    Lifting.map f (Lifting.eta.{v, u₁} x) = Lifting.eta (f x) := rfl
@[simp] theorem map_bot (f : X → Y) : Lifting.map f (⊥ : Lifting.{v, u₁} X) = ⊥ :=
  ext Iff.rfl fun p _ ↦ p.down.down.elim
end MonadAPI
end Lifting
/-- `Lifting.{v, u} X` is a `v`-dcpo for every type `X : Type u`. -/
instance instIsVdcpoLifting.{v, u} {X : Type u} : IsVdcpo.{v, max (v + 1) u} (Lifting.{v, u} X) :=
  ⟨fun α hα ↦ ⟨Lifting.supOfSemidirected α hα.semidirected,
    Lifting.isSupFamily_supOfSemidirected α hα.semidirected⟩⟩
namespace Lifting
universe v u u₁ u₂ u₃
section DirSupAPI
variable {X : Type u}
@[simp] theorem hold_isDefined_dirSup {I : Type v} (α : I → Lifting.{v, u} X)
    (hα : IsDirectedFamily α) : (dirSup α hα).isDefined.Hold ↔ ∃ i : I, (α i).isDefined.Hold := by
  rw [IsSupFamily.dirSup_eq hα (isSupFamily_supOfSemidirected α hα.semidirected)]; rfl
theorem dirSup_eq_of_isDefined {I : Type v} (α : I → Lifting.{v, u} X) (hα : IsDirectedFamily α)
    {i : I} (hi : (α i).isDefined.Hold) : dirSup α hα = α i := ((le_dirSup α hα i) ⟨⟨hi⟩⟩).symm
@[simp] theorem hold_isDefined_semidirSup {I : Type v} (α : I → Lifting.{v, u} X)
    (hα : IsSemidirected α) : (semidirSup α hα).isDefined.Hold ↔ ∃ i : I, (α i).isDefined.Hold := by
  rw [(semidirSup_eq_iff α hα).mpr (isSupFamily_supOfSemidirected α hα)]; rfl
@[simp] theorem hold_isDefined_subsingletonSup {Q : Type v} [Subsingleton Q]
    (α : Q → Lifting.{v, u} X) :
    (subsingletonSup α).isDefined.Hold ↔ ∃ q : Q, (α q).isDefined.Hold :=
  hold_isDefined_semidirSup α (isSemidirected_of_subsingleton α)
/-- Constructive `Type v` local-smallness witness for `Lifting.{v, v} X` when `X : Type v`. -/
def locallySmallOrderData (X : Type v) : LocallySmallOrderData.{v, v + 1} (Lifting.{v, v} X) :=
  fun l m ↦ ⟨_, leVerboseEquiv l m⟩
/-- Whenever `X : Type v`, `Lifting.{v, v} X` has locally `v`-small order. -/
theorem isLocallySmallOrder (X : Type v) : IsLocallySmallOrder.{v, v + 1} (Lifting.{v, v} X) :=
  (nonempty_locallySmallOrderData_iff (Lifting.{v, v} X)).mp ⟨locallySmallOrderData X⟩
/-- Every `l : Lifting.{v, u} X` is the supremum of `p ↦ Lifting.eta (l.liftValue p)`. -/
theorem isSupFamily_eta_liftValue (l : Lifting.{v, u} X) :
    IsSupFamily (fun p : l.isDefined.El ↦ Lifting.eta (l.liftValue p)) l :=
  ⟨fun p ↦ eta_le_iff.mpr (eq_eta_of_el l p),
   fun _ hy p ↦ (eq_eta_of_el l p).trans (eta_le_iff.mp (hy p)).symm⟩
/-- Every `l : Lifting.{v, u} X` equals `subsingletonSup (fun p ↦ Lifting.eta (l.liftValue p))`. -/
theorem eq_subsingletonSup_eta (l : Lifting.{v, u} X) :
    l = subsingletonSup (fun p : l.isDefined.El ↦ Lifting.eta (l.liftValue p)) :=
  (isSupFamily_eta_liftValue l).unique (isSupFamily_subsingletonSup _)
end DirSupAPI
section KleisliCont
variable {X : Type u₁} {Y : Type u₂}
/-- Monotonicity of `kleisliExt f`. -/
theorem kleisliExt_monotone (f : X → Lifting.{v, u₂} Y) : Monotone (kleisliExt f) :=
  fun l _ hlm r ↦ congrArg (kleisliExt f) (hlm (kleisliExtElEquiv f l r).1)
/-- The Kleisli extension `kleisliExt f` is `v`-Scott continuous for any partial map `f`. -/
theorem isVdcpoContinuous_kleisliExt (f : X → Lifting.{v, u₂} Y) :
    IsVdcpoContinuous.{v} (kleisliExt f) := by
  rw [isVdcpoContinuous_of_monotone_iff.{v} (kleisliExt_monotone f)]; intro I α hα r
  obtain ⟨p, q⟩ := kleisliExtElEquiv f (dirSup α hα) r
  obtain ⟨i, hi⟩ := (hold_isDefined_dirSup α hα).mp p.down.down
  have hsup := dirSup_eq_of_isDefined α hα hi
  have hfi : (kleisliExt f (α i)).isDefined.Hold :=
    hsup ▸ (⟨p, q.down.down⟩ : (kleisliExt f (dirSup α hα)).isDefined.Hold)
  exact (congrArg (kleisliExt f) hsup).trans
    (dirSup_eq_of_isDefined _ (hα.comp_monotone (kleisliExt_monotone f)) hfi).symm
/-- Bundled `VScottHom` for the Kleisli extension `kleisliExt f`. -/
def kleisliExtScottHom (f : X → Lifting.{v, u₂} Y) :
    VScottHom.{v} (Lifting.{v, u₁} X) (Lifting.{v, u₂} Y) :=
  ⟨kleisliExt f, isVdcpoContinuous_kleisliExt f⟩
@[simp] theorem kleisliExtScottHom_apply (f : X → Lifting.{v, u₂} Y) (l : Lifting.{v, u₁} X) :
    kleisliExtScottHom f l = kleisliExt f l := rfl
theorem isStrictMap_kleisliExt (f : X → Lifting.{v, u₂} Y) : IsStrictMap (kleisliExt f) :=
  kleisliExt_bot f
theorem isStrictMap_kleisliExtScottHom (f : X → Lifting.{v, u₂} Y) :
    IsStrictMap (kleisliExtScottHom f) := kleisliExt_bot f
/-- Pointwise monotonicity of `kleisliExt` in its function argument. -/
theorem kleisliExt_mono_fun {f g : X → Lifting.{v, u₂} Y} (hfg : ∀ x : X, f x ≤ g x)
    (l : Lifting.{v, u₁} X) : kleisliExt f l ≤ kleisliExt g l := fun r ↦ by
  obtain ⟨p, q⟩ := kleisliExtElEquiv f l r
  rw [eq_eta_of_el l p, kleisliExt_apply_eta, kleisliExt_apply_eta]; exact hfg (l.liftValue p) q
/-- Scott continuity of `d ↦ kleisliExt (F d) l` when `F` is pointwise Scott continuous. -/
theorem isVdcpoContinuous_kleisliExt_fun {D : Type u₃} [PartialOrder D] [IsVdcpo.{v} D]
    {F : D → X → Lifting.{v, u₂} Y}
    (hF : ∀ x : X, IsVdcpoContinuous.{v} (fun d : D ↦ F d x)) (l : Lifting.{v, u₁} X) :
    IsVdcpoContinuous.{v} (fun d : D ↦ kleisliExt (F d) l) := by
  have hm : Monotone (fun d ↦ kleisliExt (F d) l) :=
    fun _ _ hd ↦ kleisliExt_mono_fun (fun x ↦ (IsVdcpoContinuous.monotone (hF x)) hd) l
  rw [isVdcpoContinuous_of_monotone_iff.{v} hm]; intro I α hα r
  obtain ⟨p, q⟩ := kleisliExtElEquiv (F (dirSup α hα)) l r
  let x₀ := l.liftValue p; have hl : l = Lifting.eta x₀ := eq_eta_of_el l p
  have hdir₀ := hα.comp_monotone (IsVdcpoContinuous.monotone (hF x₀))
  have hfx : dirSup ((fun d ↦ F d x₀) ∘ α) hdir₀ = F (dirSup α hα) x₀ :=
    IsSupFamily.dirSup_eq hdir₀ (hF x₀ α hα)
  obtain ⟨i, hi⟩ := (hold_isDefined_dirSup _ hdir₀).mp (hfx.symm ▸ q.down.down)
  have hi' : (kleisliExt (F (α i)) l).isDefined.Hold := by rw [hl, kleisliExt_apply_eta]; exact hi
  refine (by rw [hl, kleisliExt_apply_eta, ← hfx]; exact dirSup_eq_of_isDefined _ hdir₀ hi :
    kleisliExt (F (dirSup α hα)) l = F (α i) x₀).trans
      ((dirSup_eq_of_isDefined _ (hα.comp_monotone hm) hi').trans ?_).symm
  rw [Function.comp_apply, hl, kleisliExt_apply_eta]
/-- Monotonicity of `Lifting.map f`. -/
theorem map_monotone (f : X → Y) : Monotone (map.{v, u₁, u₂} f) := fun _ _ hlm ↦ by
  rw [map_eq_kleisliExt, map_eq_kleisliExt]; exact kleisliExt_monotone _ hlm
/-- `Lifting.map f` is `v`-Scott continuous for any function `f : X → Y`. -/
theorem isVdcpoContinuous_map (f : X → Y) : IsVdcpoContinuous.{v} (map.{v, u₁, u₂} f) := fun α hα ↦
  by simpa [Function.comp_def, map_eq_kleisliExt] using isVdcpoContinuous_kleisliExt (eta ∘ f) α hα
/-- Bundled `VScottHom` for the functorial action `Lifting.map f`. -/
def mapScottHom (f : X → Y) : VScottHom.{v} (Lifting.{v, u₁} X) (Lifting.{v, u₂} Y) :=
  ⟨map f, isVdcpoContinuous_map f⟩
@[simp] theorem mapScottHom_apply (f : X → Y) (l : Lifting.{v, u₁} X) : mapScottHom f l = map f l :=
  rfl
theorem isStrictMap_map (f : X → Y) : IsStrictMap (map.{v, u₁, u₂} f) := map_bot f
theorem isStrictMap_mapScottHom (f : X → Y) : IsStrictMap (mapScottHom.{v, u₁, u₂} f) := map_bot f
end KleisliCont
section FreePointed
variable {X : Type u} {D : Type u₁} [PartialOrder D] [IsVdcpo.{v} D] [OrderBot D]
/-- Underlying map `(P, φ) ↦ ⋁_{p : P} f (φ p)` of the free strict Scott-continuous extension. -/
noncomputable def freeLiftFun (f : X → D) (l : Lifting.{v, u} X) : D :=
  subsingletonSup (fun p : l.isDefined.El ↦ f (l.liftValue p))
theorem freeLiftFun_monotone (f : X → D) : Monotone (freeLiftFun.{v} f) := fun _ m hlm ↦
  subsingletonSup_le _ fun p ↦ (congrArg f (liftValue_eq_of_eq (hlm p) p (hlm p ▸ p))).le.trans
    (le_subsingletonSup (fun r : m.isDefined.El ↦ f (m.liftValue r)) (hlm p ▸ p))
theorem isVdcpoContinuous_freeLiftFun (f : X → D) : IsVdcpoContinuous.{v} (freeLiftFun.{v} f) := by
  rw [isVdcpoContinuous_of_monotone_iff.{v} (freeLiftFun_monotone f)]; intro I α hα
  refine subsingletonSup_le _ fun p ↦ ?_
  obtain ⟨i, hi⟩ := (hold_isDefined_dirSup α hα).mp p.down.down
  exact ((congrArg f (liftValue_eq_of_eq (dirSup_eq_of_isDefined α hα hi) p ⟨⟨hi⟩⟩)).trans
    (subsingletonSup_eq_of_inh (fun r : (α i).1.El ↦ f ((α i).2 r)) ⟨⟨hi⟩⟩).symm).le.trans
      (le_dirSup (freeLiftFun.{v} f ∘ α) (hα.comp_monotone (freeLiftFun_monotone f)) i)
/-- Canonical strict `VScottHom` extension `Lifting.{v, u} X → D` of `f : X → D`. -/
noncomputable def freeLift (f : X → D) : VScottHom.{v} (Lifting.{v, u} X) D :=
  ⟨freeLiftFun.{v} f, isVdcpoContinuous_freeLiftFun f⟩
@[simp] theorem freeLift_eta (f : X → D) (x : X) : freeLift.{v} f (eta x) = f x :=
  subsingletonSup_eq_of_inh _ topEl.{v}
@[simp] theorem freeLift_bot (f : X → D) : freeLift.{v} f (⊥ : Lifting.{v, u} X) = ⊥ :=
  have : IsEmpty (⊥ : Lifting.{v, u} X).isDefined.El := ⟨fun p ↦ p.down.down⟩
  subsingletonSup_eq_bot_of_isEmpty _
theorem isStrictMap_freeLift (f : X → D) : IsStrictMap (freeLift.{v} f) := freeLift_bot f
theorem freeLift_eq_of_el (f : X → D) (l : Lifting.{v, u} X) (p : l.isDefined.El) :
    freeLift.{v} f l = f (l.liftValue p) := subsingletonSup_eq_of_inh _ p
/-- Universal property of `Lifting.{v, u} X` as the free pointed `v`-dcpo on a set `X`. -/
theorem free_pointed_vdcpo (f : X → D) : ∃! fBar : VScottHom.{v} (Lifting.{v, u} X) D,
    IsStrictMap fBar ∧ ∀ x : X, fBar (Lifting.eta x) = f x :=
  ⟨freeLift.{v} f, ⟨isStrictMap_freeLift f, freeLift_eta f⟩, fun g ⟨hg_s, hg_eta⟩ ↦ VScottHom.ext
    fun l ↦ (congrArg g (eq_subsingletonSup_eta l)).trans ((g.map_subsingletonSup hg_s _).trans
      (congrArg subsingletonSup (funext fun p ↦ hg_eta (l.liftValue p))))⟩
end FreePointed
end Lifting

/-! ## Subsingleton completeness and `Lifting` as the free subsingleton-complete poset -/

/-- A poset `P` is `v`-subsingleton complete if all `Type v`-subsingleton families have suprema. -/
@[univ_out_params u] class IsSubsingletonComplete.{v, u} (P : Type u) [PartialOrder P] : Prop where
  /-- Existence of suprema for all `Type v` subsingleton-indexed families. -/
  exists_sup_of_subsingleton : ∀ {Q : Type v} [Subsingleton Q] (α : Q → P), ∃ x : P, IsSupFamily α x
/-- Every pointed `v`-dcpo is `v`-subsingleton complete. -/
instance instIsSubsingletonCompleteOfPointedVdcpo.{v, u} {D : Type u} [PartialOrder D]
    [IsVdcpo.{v} D] [OrderBot D] : IsSubsingletonComplete.{v, u} D :=
  ⟨fun α ↦ ⟨subsingletonSup α, isSupFamily_subsingletonSup α⟩⟩
section SubsingletonCompleteAPI
universe v u
variable {P : Type u} [PartialOrder P] [IsSubsingletonComplete.{v} P] {Q : Type v} [Subsingleton Q]
/-- Chosen supremum in a `v`-subsingleton-complete poset `P` of a subsingleton-indexed family. -/
noncomputable def subsingletonCompleteSup (α : Q → P) : P :=
  (IsSubsingletonComplete.exists_sup_of_subsingleton α).choose
theorem isSupFamily_subsingletonCompleteSup (α : Q → P) :
    IsSupFamily α (subsingletonCompleteSup α) :=
  (IsSubsingletonComplete.exists_sup_of_subsingleton α).choose_spec
theorem le_subsingletonCompleteSup (α : Q → P) (q : Q) : α q ≤ subsingletonCompleteSup α :=
  (isSupFamily_subsingletonCompleteSup α).1 q
theorem subsingletonCompleteSup_le (α : Q → P) {y : P} (hy : ∀ q : Q, α q ≤ y) :
    subsingletonCompleteSup α ≤ y := (isSupFamily_subsingletonCompleteSup α).2 y hy
theorem subsingletonCompleteSup_eq_of_inh (α : Q → P) (q : Q) : subsingletonCompleteSup α = α q :=
  le_antisymm (subsingletonCompleteSup_le α fun q' ↦ Subsingleton.elim q' q ▸ le_rfl)
    (le_subsingletonCompleteSup α q)
end SubsingletonCompleteAPI
/-- Predicate expressing that `g : P₁ → P₂` preserves suprema of `Type v`-subsingleton families. -/
def PreservesSubsingletonSup.{v, u₁, u₂} {P₁ : Type u₁} {P₂ : Type u₂}
    [PartialOrder P₁] [PartialOrder P₂] (g : P₁ → P₂) : Prop :=
  ∀ {Q : Type v} [Subsingleton Q] (α : Q → P₁) {x : P₁},
    IsSupFamily α x → IsSupFamily (g ∘ α) (g x)
/-- Universal property of `Lifting.{v, u} X` as the free `v`-subsingleton-complete poset on `X`. -/
theorem Lifting.free_subsingletonComplete.{v, u, u'} {X : Type u} {P : Type u'} [PartialOrder P]
    [IsSubsingletonComplete.{v} P] (f : X → P) : ∃! fBar : Lifting.{v, u} X → P,
      Monotone fBar ∧ PreservesSubsingletonSup.{v} fBar ∧ ∀ x : X, fBar (Lifting.eta x) = f x := by
  let fBar : Lifting.{v, u} X → P :=
    fun l ↦ subsingletonCompleteSup (fun p : l.isDefined.El ↦ f (l.liftValue p))
  have hmono : Monotone fBar := fun _ m hlm ↦ subsingletonCompleteSup_le _ fun p ↦
    (congrArg f (Lifting.liftValue_eq_of_eq (hlm p) p (hlm p ▸ p))).le.trans
      (le_subsingletonCompleteSup (fun s : m.isDefined.El ↦ f (m.liftValue s)) (hlm p ▸ p))
  have hpres : PreservesSubsingletonSup.{v} fBar := fun α x hx ↦
    ⟨fun q ↦ hmono (hx.1 q), fun _ hy ↦ subsingletonCompleteSup_le _ fun p ↦ by
      have hx_eq : x = subsingletonSup α := hx.unique (isSupFamily_subsingletonSup α)
      obtain ⟨q, hq⟩ := (Lifting.hold_isDefined_subsingletonSup α).mp (hx_eq ▸ p.down.down)
      let r : (α q).isDefined.El := ⟨⟨hq⟩⟩
      exact (congrArg f (Lifting.liftValue_eq_of_eq (hx.1 q r).symm p r)).le.trans
        ((le_subsingletonCompleteSup (fun s : (α q).isDefined.El ↦ f ((α q).liftValue s)) r).trans
          (hy q))⟩
  refine ⟨fBar, ⟨hmono, hpres, fun _ ↦ subsingletonCompleteSup_eq_of_inh _ Lifting.topEl.{v}⟩,
    fun g ⟨_, hg_pres, hg_eta⟩ ↦ funext fun l ↦ ?_⟩
  have hgl := hg_pres (fun p : l.isDefined.El ↦ Lifting.eta (l.liftValue p))
    (Lifting.isSupFamily_eta_liftValue l)
  rw [show g ∘ (fun p : l.isDefined.El ↦ Lifting.eta (l.liftValue p)) =
    fun p ↦ f (l.liftValue p) from funext fun p ↦ hg_eta (l.liftValue p)] at hgl
  exact hgl.unique (isSupFamily_subsingletonCompleteSup _)

/-! ## Lifting of a poset and `v`-dcpo freely adjoining a least element -/

/-- Type wrapper on `Lifting.{v, u} D` carrying the poset/dcpo lifting order. -/
@[ext] structure LiftingPoset.{v, u} (D : Type u) : Type (max (v + 1) u) where
  /-- Underlying partial element in `Lifting.{v, u} D`. -/
  val : Lifting.{v, u} D
namespace LiftingPoset
universe v u
variable {D : Type u}
/-- First projection `LiftingPoset.{v, u} D → Omega.{v}`. -/
def isDefined (l : LiftingPoset.{v, u} D) : Omega.{v} := l.val.isDefined
/-- Second projection extracting the value map `l.isDefined.El → D`. -/
def liftValue (l : LiftingPoset.{v, u} D) : l.isDefined.El → D := l.val.liftValue
/-- Inclusion `η_D : D → LiftingPoset.{v, u} D` of a total element. -/
def eta (x : D) : LiftingPoset.{v, u} D := ⟨Lifting.eta x⟩
/-- Adjoined least element `⊥` of `LiftingPoset.{v, u} D`. -/
def bot : LiftingPoset.{v, u} D := ⟨Lifting.bot⟩
@[simp] theorem isDefined_mk (P : Omega.{v}) (φ : P.El → D) :
    (⟨⟨P, φ⟩⟩ : LiftingPoset.{v, u} D).isDefined = P := rfl
@[simp] theorem liftValue_mk (P : Omega.{v}) (φ : P.El → D) :
    (⟨⟨P, φ⟩⟩ : LiftingPoset.{v, u} D).liftValue = φ := rfl
@[simp] theorem isDefined_eta (x : D) : (LiftingPoset.eta.{v, u} x).isDefined = ⊤ := rfl
@[simp] theorem liftValue_eta (x : D) (p : (LiftingPoset.eta.{v, u} x).isDefined.El) :
    (LiftingPoset.eta.{v, u} x).liftValue p = x := rfl
theorem eq_eta_of_el (l : LiftingPoset.{v, u} D) (p : l.isDefined.El) :
    l = LiftingPoset.eta (l.liftValue p) := LiftingPoset.ext (Lifting.eq_eta_of_el l.val p)
theorem eta_injective : Function.Injective (@LiftingPoset.eta.{v, u} D) :=
  fun _ _ h ↦ Lifting.eta_injective (congrArg LiftingPoset.val h)
end LiftingPoset
/-- Partial order on `LiftingPoset.{v, u} D`: `(P, φ) ≤ (Q, ψ) ↔ ∃ f, ∀ p, φ p ≤ ψ (f p)`. -/
instance instPartialOrderLiftingPoset.{v, u} {D : Type u} [PartialOrder D] :
    PartialOrder (LiftingPoset.{v, u} D) where
  le l m := ∃ f : l.isDefined.El → m.isDefined.El, ∀ p, l.liftValue p ≤ m.liftValue (f p)
  le_refl _ := ⟨id, fun _ ↦ le_rfl⟩
  le_trans _ _ _ := fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ ⟨g ∘ f, fun p ↦ (hf p).trans (hg (f p))⟩
  le_antisymm _ _ := fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ LiftingPoset.ext <| Lifting.ext
    ⟨fun hP ↦ (f ⟨⟨hP⟩⟩).down.down, fun hQ ↦ (g ⟨⟨hQ⟩⟩).down.down⟩
    fun p q ↦ le_antisymm ((hf p).trans (Subsingleton.elim (f p) q ▸ le_rfl))
      ((hg q).trans (Subsingleton.elim (g q) p ▸ le_rfl))
/-- Least element `⊥ = LiftingPoset.bot` on `LiftingPoset.{v, u} D`. -/
instance instOrderBotLiftingPoset.{v, u} {D : Type u} [PartialOrder D] :
    OrderBot (LiftingPoset.{v, u} D) where
  bot := LiftingPoset.bot; bot_le _ := ⟨fun p ↦ p.down.down.elim, fun p ↦ p.down.down.elim⟩
namespace LiftingPoset
universe v u
variable {D : Type u} [PartialOrder D]
@[simp] theorem bot_eq : (LiftingPoset.bot.{v, u} : LiftingPoset.{v, u} D) = ⊥ := rfl
@[simp] theorem isDefined_bot : (⊥ : LiftingPoset.{v, u} D).isDefined = ⊥ := rfl
@[simp] theorem eta_ne_bot (x : D) : eta.{v, u} x ≠ ⊥ :=
  fun h ↦ Lifting.eta_ne_bot x (congrArg val h)
theorem le_iff {l m : LiftingPoset.{v, u} D} : l ≤ m ↔
    ∃ f : l.isDefined.El → m.isDefined.El, ∀ p, l.liftValue p ≤ m.liftValue (f p) := Iff.rfl
@[simp] theorem eta_le_eta_iff {x y : D} : eta.{v, u} x ≤ eta.{v, u} y ↔ x ≤ y :=
  ⟨fun ⟨_, hf⟩ ↦ hf Lifting.topEl.{v}, fun hxy ↦ ⟨id, fun _ ↦ hxy⟩⟩
theorem isSupFamily_eta_liftValue (l : LiftingPoset.{v, u} D) :
    IsSupFamily (fun p : l.isDefined.El ↦ LiftingPoset.eta (l.liftValue p)) l :=
  ⟨fun p ↦ (eq_eta_of_el l p).symm.le,
   fun _ hy ↦ ⟨fun p ↦ ⟨⟨let ⟨f, _⟩ := hy p; (f Lifting.topEl.{v}).down.down⟩⟩,
     fun p ↦ let ⟨f, hf⟩ := hy p
       (hf Lifting.topEl.{v}).trans (Subsingleton.elim (f Lifting.topEl.{v}) _ ▸ le_rfl)⟩⟩
/-- Constructive local `v`-smallness transfer from a poset `D` to `LiftingPoset.{v, u} D`. -/
def locallySmallOrderData (hd : LocallySmallOrderData.{v, u} D) :
    LocallySmallOrderData.{v, max (v + 1) u} (LiftingPoset.{v, u} D) := fun l m ↦
  let T : Type v := Σ f : l.isDefined.El → m.isDefined.El,
    ∀ p : l.isDefined.El, (hd (l.liftValue p) (m.liftValue (f p))).1
  have _ : ∀ (f : l.isDefined.El → m.isDefined.El) (p : l.isDefined.El),
      Subsingleton ((hd (l.liftValue p) (m.liftValue (f p))).1) :=
    fun f p ↦ (hd (l.liftValue p) (m.liftValue (f p))).2.subsingleton
  have _ : Subsingleton T := subsingleton_sigma
  ⟨T, ⟨fun ⟨f, hf⟩ ↦ ⟨⟨f, fun p ↦ ((hd _ _).2 (hf p)).down⟩⟩,
    fun ⟨hlm⟩ ↦ let f : l.isDefined.El → m.isDefined.El :=
        fun p ↦ ⟨⟨let ⟨g, _⟩ := hlm; (g p).down.down⟩⟩
      ⟨f, fun p ↦ (hd _ _).2.symm ⟨let ⟨g, hg⟩ := hlm; Subsingleton.elim (g p) (f p) ▸ hg p⟩⟩,
    fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩
/-- If `D` has locally `v`-small order, then so does `LiftingPoset.{v, u} D`. -/
theorem isLocallySmallOrder (hD : IsLocallySmallOrder.{v, u} D) :
    IsLocallySmallOrder.{v, max (v + 1) u} (LiftingPoset.{v, u} D) :=
  (nonempty_locallySmallOrderData_iff (LiftingPoset.{v, u} D)).mp
    ⟨locallySmallOrderData ((nonempty_locallySmallOrderData_iff D).mpr hD).some⟩
/-- Total family `(Σ i : I, (α i).isDefined.El) → D` of an indexed family in `LiftingPoset`. -/
def dirTotalFam {I : Type v} (α : I → LiftingPoset.{v, u} D)
    (w : Σ i : I, (α i).isDefined.El) : D := (α w.1).liftValue w.2
theorem isSemidirected_dirTotalFam {I : Type v} {α : I → LiftingPoset.{v, u} D}
    (hα : IsSemidirected α) : IsSemidirected (dirTotalFam α) := fun ⟨i, p⟩ ⟨j, q⟩ ↦
  let ⟨k, ⟨f, hf⟩, ⟨g, hg⟩⟩ := hα i j
  ⟨⟨k, f p⟩, hf p, (hg q).trans (Subsingleton.elim (g q) (f p) ▸ le_rfl)⟩
theorem isDirectedFamily_dirTotalFam {I : Type v} {α : I → LiftingPoset.{v, u} D}
    (hα : IsSemidirected α) (hex : ∃ i : I, (α i).isDefined.Hold) :
    IsDirectedFamily (dirTotalFam α) :=
  ⟨let ⟨i, hi⟩ := hex; ⟨⟨i, ⟨⟨hi⟩⟩⟩⟩, isSemidirected_dirTotalFam hα⟩
private noncomputable def supOfSemidirected [IsVdcpo.{v} D] {I : Type v}
    (α : I → LiftingPoset.{v, u} D) (hα : IsSemidirected α) : LiftingPoset.{v, u} D :=
  ⟨⟨Omega.mkProp.{v} (∃ i : I, (α i).isDefined.Hold),
    fun r ↦ dirSup (dirTotalFam α) (isDirectedFamily_dirTotalFam hα r.down.down)⟩⟩
private theorem isSupFamily_supOfSemidirected [IsVdcpo.{v} D] {I : Type v}
    (α : I → LiftingPoset.{v, u} D) (hα : IsSemidirected α) :
    IsSupFamily α (supOfSemidirected α hα) :=
  ⟨fun i ↦ ⟨fun p ↦ ⟨⟨⟨i, p.down.down⟩⟩⟩,
     fun p ↦ le_dirSup (dirTotalFam α) (isDirectedFamily_dirTotalFam hα ⟨i, p.down.down⟩) ⟨i, p⟩⟩,
   fun y hy ↦
     let g : (supOfSemidirected α hα).isDefined.El → y.isDefined.El :=
       fun r ↦ ⟨⟨let ⟨i, hi⟩ := r.down.down; let ⟨f, _⟩ := hy i; (f ⟨⟨hi⟩⟩).down.down⟩⟩
     ⟨g, fun r ↦ dirSup_le (dirTotalFam α) (isDirectedFamily_dirTotalFam hα r.down.down)
       fun ⟨i, p⟩ ↦ let ⟨f, hf⟩ := hy i; (hf p).trans (Subsingleton.elim (f p) (g r) ▸ le_rfl)⟩⟩
end LiftingPoset
/-- For any `v`-dcpo `D`, `LiftingPoset.{v, u} D` is a `v`-dcpo. -/
instance instIsVdcpoLiftingPoset.{v, u} {D : Type u} [PartialOrder D] [IsVdcpo.{v} D] :
    IsVdcpo.{v, max (v + 1) u} (LiftingPoset.{v, u} D) :=
  ⟨fun α hα ↦ ⟨LiftingPoset.supOfSemidirected α hα.semidirected,
    LiftingPoset.isSupFamily_supOfSemidirected α hα.semidirected⟩⟩
namespace LiftingPoset
universe v u u'
section DcpoAPI
variable {D : Type u} [PartialOrder D] [IsVdcpo.{v} D]
@[simp] theorem hold_isDefined_dirSup {I : Type v} (α : I → LiftingPoset.{v, u} D)
    (hα : IsDirectedFamily α) : (dirSup α hα).isDefined.Hold ↔ ∃ i : I, (α i).isDefined.Hold := by
  rw [IsSupFamily.dirSup_eq hα (isSupFamily_supOfSemidirected α hα.semidirected)]; rfl
theorem liftValue_dirSup {I : Type v} (α : I → LiftingPoset.{v, u} D) (hα : IsDirectedFamily α)
    (r : (dirSup α hα).isDefined.El) : (dirSup α hα).liftValue r = dirSup (dirTotalFam α)
      (isDirectedFamily_dirTotalFam hα.2 ((hold_isDefined_dirSup α hα).mp r.down.down)) :=
  Lifting.liftValue_eq_of_eq (congrArg val
    (IsSupFamily.dirSup_eq hα (isSupFamily_supOfSemidirected α hα.2))) r
    ⟨⟨(hold_isDefined_dirSup α hα).mp r.down.down⟩⟩
/-- The unit `LiftingPoset.eta : D → LiftingPoset.{v, u} D` is `v`-Scott continuous. -/
theorem isVdcpoContinuous_eta : IsVdcpoContinuous.{v} (@LiftingPoset.eta.{v, u} D) := fun α hα ↦
  ⟨fun i ↦ eta_le_eta_iff.mpr (le_dirSup α hα i), fun y hy ↦
    let ⟨i₀⟩ := hα.nonempty; let ⟨f₀, _⟩ := hy i₀; let q₀ : y.isDefined.El := f₀ Lifting.topEl.{v}
    ⟨fun _ ↦ q₀, fun _ ↦ dirSup_le α hα fun i ↦ let ⟨f, hf⟩ := hy i
      (hf Lifting.topEl.{v}).trans (Subsingleton.elim (f Lifting.topEl.{v}) q₀ ▸ le_rfl)⟩⟩
/-- Bundled `VScottHom` inclusion `η_D : D → LiftingPoset.{v, u} D`. -/
def etaScottHom : VScottHom.{v} D (LiftingPoset.{v, u} D) := ⟨eta, isVdcpoContinuous_eta⟩
@[simp] theorem etaScottHom_apply (x : D) : etaScottHom.{v, u} x = LiftingPoset.eta x := rfl
theorem eq_subsingletonSup_eta (l : LiftingPoset.{v, u} D) :
    l = subsingletonSup (fun p : l.isDefined.El ↦ LiftingPoset.eta (l.liftValue p)) :=
  (isSupFamily_eta_liftValue l).unique (isSupFamily_subsingletonSup _)
variable {E : Type u'} [PartialOrder E] [IsVdcpo.{v} E] [OrderBot E]
/-- Underlying map of the free strict Scott-continuous extension `LiftingPoset.{v, u} D → E`. -/
noncomputable def freeLiftFun (f : VScottHom.{v} D E) (l : LiftingPoset.{v, u} D) : E :=
  subsingletonSup (fun p : l.isDefined.El ↦ f (l.liftValue p))
theorem freeLiftFun_monotone (f : VScottHom.{v} D E) : Monotone (freeLiftFun f) :=
  fun _ m ⟨g, hg⟩ ↦ subsingletonSup_le _ fun p ↦ (f.monotone (hg p)).trans
    (le_subsingletonSup (fun q : m.isDefined.El ↦ f (m.liftValue q)) (g p))
theorem isVdcpoContinuous_freeLiftFun (f : VScottHom.{v} D E) :
    IsVdcpoContinuous.{v} (freeLiftFun f) := by
  rw [isVdcpoContinuous_of_monotone_iff.{v} (freeLiftFun_monotone f)]; intro I α hα
  refine subsingletonSup_le _ fun r ↦ ?_; rw [liftValue_dirSup α hα r, f.map_dirSup]
  refine dirSup_le _ _ fun ⟨i, p⟩ ↦ ?_
  have hval : (f ∘ dirTotalFam α) ⟨i, p⟩ = freeLiftFun f (α i) :=
    (subsingletonSup_eq_of_inh (fun q : (α i).isDefined.El ↦ f ((α i).liftValue q)) p).symm
  exact hval.le.trans (le_dirSup (freeLiftFun f ∘ α) (hα.comp_monotone (freeLiftFun_monotone f)) i)
/-- Canonical strict `VScottHom` extension `LiftingPoset.{v, u} D → E` of `f`. -/
noncomputable def freeLift (f : VScottHom.{v} D E) : VScottHom.{v} (LiftingPoset.{v, u} D) E :=
  ⟨freeLiftFun f, isVdcpoContinuous_freeLiftFun f⟩
@[simp] theorem freeLift_eta (f : VScottHom.{v} D E) (x : D) : freeLift f (eta x) = f x :=
  subsingletonSup_eq_of_inh _ Lifting.topEl.{v}
@[simp] theorem freeLift_bot (f : VScottHom.{v} D E) : freeLift f ⊥ = ⊥ :=
  have : IsEmpty (⊥ : LiftingPoset.{v, u} D).isDefined.El := ⟨fun p ↦ p.down.down⟩
  subsingletonSup_eq_bot_of_isEmpty _
theorem isStrictMap_freeLift (f : VScottHom.{v} D E) : IsStrictMap (freeLift f) := freeLift_bot f
@[simp] theorem freeLift_comp_etaScottHom (f : VScottHom.{v} D E) :
    (freeLift f).comp etaScottHom = f := VScottHom.ext (freeLift_eta f)
/-- Universal property of `LiftingPoset.{v, u} D` as the free pointed `v`-dcpo on a `v`-dcpo `D`. -/
theorem free_pointed_vdcpo (f : VScottHom.{v} D E) : ∃! fBar : VScottHom.{v} (LiftingPoset D) E,
    IsStrictMap fBar ∧ fBar.comp etaScottHom = f :=
  ⟨freeLift f, ⟨isStrictMap_freeLift f, freeLift_comp_etaScottHom f⟩, fun g ⟨hg_s, hg_comp⟩ ↦
    VScottHom.ext fun l ↦ (congrArg g (eq_subsingletonSup_eta l)).trans
      ((g.map_subsingletonSup hg_s _).trans
        (congrArg subsingletonSup (funext fun p ↦ congrArg (· (l.liftValue p)) hg_comp)))⟩
end DcpoAPI
/-- Canonical `VdcpoIso` between `LiftingPoset.{v, u} (DiscretePoset X)` and `Lifting.{v, u} X`. -/
def discreteVdcpoIso (X : Type u) :
    VdcpoIso.{v} (LiftingPoset.{v, u} (DiscretePoset X)) (Lifting.{v, u} X) :=
  VdcpoIso.ofOrderIso ⟨⟨fun l ↦ Lifting.map DiscretePoset.val l.val,
    fun m ↦ ⟨Lifting.map DiscretePoset.mk m⟩, fun ⟨⟨_, _⟩⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, fun {_ _} ↦ by
    rw [Lifting.le_iff_exists_map, LiftingPoset.le_iff]
    exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun p ↦ DiscretePoset.ext (hf p)⟩,
           fun ⟨f, hf⟩ ↦ ⟨f, fun p ↦ congrArg DiscretePoset.val (hf p)⟩⟩⟩
end LiftingPoset
end Papers.arxiv_2301_12405
