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

public import Mathlib.SetTheory.Ordinal.Basic
public import Papers.arxiv_2301_12405.ContinuousDcpo
public import Papers.arxiv_2301_12405.PredicativityPosets
public import Papers.arxiv_2301_12405.QuotientsAndWTypes

/-!
# Small Suprema of Small Ordinals, Covered Subsets, and Families vs. Subsets

Chapter 6, Sections 6.3.2 and 6.4 (`mainmatter/predicativity-in-order-theory.tex`, lines 994–1450)
of Tom de Jong, *Domain Theory in Constructive and Predicative Univalent Foundations*
(`arXiv:2301.12405v1`), plus the `IsVCompact` positivity bridges (Section 6.1) and ordinal
counterexamples (Section 6.3), formalized under standard Lean axioms. Source discrepancies: None.
-/

@[expose] public section
namespace Papers.arxiv_2301_12405

/-! ## Compactness bridges for `StrictlyBelow` and `IsPositiveElement` -/
/-- If `x ≤ y`, `x ≠ y`, and `y` is `v`-compact in a `v`-dcpo `D`, then `StrictlyBelow.{v} x y`. -/
theorem strictlyBelow_of_isVCompact.{v, u} {D : Type u} [PartialOrder D] [IsVdcpo.{v} D]
    {x y : D} (hxy : x ≤ y) (hne : x ≠ y) (hy : IsVCompact.{v} y) : StrictlyBelow.{v} x y :=
  strictlyBelow_of_le_ne_compact hxy hne fun α hα ↦ vWayBelow_iff.mp (isVCompact_iff.mp hy) α hα
/-- A `v`-compact element `x` of a pointed `v`-dcpo `D` is positive if and only if `x ≠ ⊥`. -/
theorem isPositiveElement_iff_ne_bot_of_isVCompact.{v, u} {D : Type u} [PartialOrder D]
    [IsVdcpo.{v} D] [OrderBot D] {x : D} (hx : IsVCompact.{v} x) :
    IsPositiveElement.{v} x ↔ x ≠ ⊥ :=
  isPositiveElement_of_compact_iff_ne_bot fun α hα ↦ vWayBelow_iff.mp (isVCompact_iff.mp hx) α hα
/-! ## Constructive well-ordered types, initial segments, and simulations -/
/-- Constructive ordinal in `Type u`: carrier with transitive, well-founded, extensional `<`. -/
structure WellOrderedType.{u} : Type (u + 1) where
  /-- Underlying carrier type of the constructive ordinal. -/
  carrier : Type u
  /-- Strict order relation instance on `carrier`. -/
  [instLT : LT carrier]
  /-- Transitivity of `<` on `carrier`. -/
  lt_trans : ∀ ⦃x y z : carrier⦄, x < y → y < z → x < z
  /-- Inductive well-foundedness of `<` on `carrier`. -/
  lt_wf : WellFounded (· < · : carrier → carrier → Prop)
  /-- Extensionality of `<`: elements with the same strict predecessors are equal. -/
  lt_ext : ∀ ⦃x y : carrier⦄, (∀ z : carrier, z < x ↔ z < y) → x = y
attribute [instance] WellOrderedType.instLT
instance instCoeSortWellOrderedType.{u} : CoeSort WellOrderedType.{u} (Type u) := ⟨(·.carrier)⟩
section WellOrderedBasic
universe u w z
variable {α : WellOrderedType.{u}} {β : WellOrderedType.{w}} {γ : WellOrderedType.{z}}
theorem WellOrderedType.lt_irrefl (α : WellOrderedType.{u}) (x : α) : ¬ x < x :=
  (WellFounded.irrefl α.lt_wf).irrefl x
theorem WellOrderedType.isHSet (α : WellOrderedType.{u}) : IsHSet α := fun _ _ ↦ ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
/-- Pull back a `WellOrderedType` structure along an equivalence `e : Y ≃ α`. -/
def WellOrderedType.ofEquiv {Y : Type w} (α : WellOrderedType.{u}) (e : Y ≃ α) :
    WellOrderedType.{w} :=
  { carrier := Y, instLT := ⟨fun y₁ y₂ ↦ e y₁ < e y₂⟩, lt_wf := InvImage.wf e α.lt_wf
    lt_trans := fun _ _ _ h₁ h₂ ↦ α.lt_trans h₁ h₂
    lt_ext := fun _ _ h ↦ e.injective (α.lt_ext fun z ↦ by simpa using h (e.symm z)) }
/-- Initial segment `α ↓ x := { y : α // y < x }` of a constructive ordinal `α` at `x : α`. -/
def WellOrderedType.initSeg (α : WellOrderedType.{u}) (x : α) : WellOrderedType.{u} :=
  { carrier := { y : α // y < x }, instLT := ⟨fun y₁ y₂ ↦ y₁.1 < y₂.1⟩
    lt_trans := fun _ _ _ h₁ h₂ ↦ α.lt_trans h₁ h₂, lt_wf := InvImage.wf Subtype.val α.lt_wf
    lt_ext := fun y₁ y₂ h ↦ Subtype.ext <| α.lt_ext fun z ↦
      ⟨fun h₁ ↦ (h ⟨z, α.lt_trans h₁ y₁.2⟩).mp h₁, fun h₂ ↦ (h ⟨z, α.lt_trans h₂ y₂.2⟩).mpr h₂⟩ }
@[simp] theorem WellOrderedType.initSeg_lt_iff (α : WellOrderedType.{u}) {x : α}
    (y₁ y₂ : α.initSeg x) : y₁ < y₂ ↔ y₁.1 < y₂.1 := Iff.rfl
/-- Simulation between constructive ordinals: strictly monotone map with downward-closed image. -/
structure OrdinalSimulation (α : WellOrderedType.{u}) (β : WellOrderedType.{w}) :
    Type (max u w) where
  /-- Underlying map `α → β` of the simulation. -/
  toFun : α → β
  /-- Strict monotonicity: `x < y → toFun x < toFun y`. -/
  strictMono' : ∀ ⦃x y : α⦄, x < y → toFun x < toFun y
  /-- Initial-segment condition: every `y < toFun x` is `toFun x'` for some `x' < x`. -/
  initial' : ∀ ⦃x : α⦄ ⦃y : β⦄, y < toFun x → ∃ x' : α, x' < x ∧ toFun x' = y
instance instCoeFunOrdinalSimulation : CoeFun (OrdinalSimulation α β) (fun _ ↦ α → β) := ⟨(·.toFun)⟩
@[ext] theorem OrdinalSimulation.ext {f g : OrdinalSimulation α β} (h : ∀ x : α, f x = g x) :
    f = g := by have heq := funext h; cases f; cases g; cases heq; rfl
/-- Identity simulation on `α`. -/
def OrdinalSimulation.id (α : WellOrderedType.{u}) : OrdinalSimulation α α :=
  ⟨_root_.id, fun _ _ h ↦ h, fun _ y hy ↦ ⟨y, hy, rfl⟩⟩
/-- Composition of simulations `α → β` and `β → γ`. -/
def OrdinalSimulation.comp (g : OrdinalSimulation β γ) (f : OrdinalSimulation α β) :
    OrdinalSimulation α γ := ⟨fun x ↦ g (f x), fun _ _ h ↦ g.strictMono' (f.strictMono' h),
  fun _ _ hz ↦ let ⟨_, hy, hgy⟩ := g.initial' hz; let ⟨x', hx', hfx'⟩ := f.initial' hy
    ⟨x', hx', (congrArg g hfx').trans hgy⟩⟩
/-- Canonical simulation `α ↓ x → α` given by `Subtype.val`. -/
def WellOrderedType.initSegSim (α : WellOrderedType.{u}) (x : α) :
    OrdinalSimulation (α.initSeg x) α :=
  ⟨Subtype.val, fun _ _ h ↦ h, fun y z hz ↦ ⟨⟨z, α.lt_trans hz y.2⟩, hz, rfl⟩⟩
instance instSubsingletonOrdinalSimulation : Subsingleton (OrdinalSimulation α β) where
  allEq f g := OrdinalSimulation.ext fun x ↦ α.lt_wf.induction (C := fun a ↦ f a = g a) x fun _ ih ↦
    β.lt_ext fun _ ↦ ⟨fun hb ↦ let ⟨a', ha', hfa'⟩ := f.initial' hb
      ((ih a' ha').symm.trans hfa') ▸ g.strictMono' ha', fun hb ↦
      let ⟨a', ha', hga'⟩ := g.initial' hb; ((ih a' ha').trans hga') ▸ f.strictMono' ha'⟩
/-- Every simulation between constructive ordinals is injective without assuming linearity. -/
theorem OrdinalSimulation.injective (f : OrdinalSimulation α β) : Function.Injective f :=
  fun x₁ ↦ α.lt_wf.induction (C := fun a ↦ ∀ x₂ : α, f a = f x₂ → a = x₂) x₁ fun _ ih _ hfx ↦
    α.lt_ext fun z ↦ ⟨fun hza ↦ let ⟨z', hz', hfz'⟩ := f.initial' (hfx ▸ f.strictMono' hza)
      (ih z hza z' hfz'.symm).symm ▸ hz', fun hzx ↦
      let ⟨z', hz', hfz'⟩ := f.initial' (hfx.symm ▸ f.strictMono' hzx); ih z' hz' z hfz' ▸ hz'⟩
@[simp] theorem OrdinalSimulation.map_lt_iff (f : OrdinalSimulation α β) {x y : α} :
    f x < f y ↔ x < y :=
  ⟨fun h ↦ let ⟨_, hx', hfx'⟩ := f.initial' h; f.injective hfx' ▸ hx', fun h ↦ f.strictMono' h⟩
/-- Order isomorphism between constructive ordinals `α` and `β`. -/
abbrev OrdinalIso (α : WellOrderedType.{u}) (β : WellOrderedType.{w}) : Type (max u w) :=
  (@LT.lt α _) ≃r (@LT.lt β _)
/-- Convert an `OrdinalIso α β` into an `OrdinalSimulation α β`. -/
def OrdinalIso.toSimulation (e : OrdinalIso α β) : OrdinalSimulation α β :=
  ⟨e, fun _ _ h ↦ e.map_rel_iff.mpr h, fun _ y hy ↦
    ⟨e.symm y, e.map_rel_iff.mp (by simpa using hy), e.apply_symm_apply y⟩⟩
/-- Canonical `OrdinalIso` associated to `WellOrderedType.ofEquiv α e`. -/
def WellOrderedType.ofEquivIso {Y : Type w} (α : WellOrderedType.{u}) (e : Y ≃ α) :
    OrdinalIso (α.ofEquiv e) α := ⟨e, Iff.rfl⟩
theorem subsingleton_ordinalIso (α : WellOrderedType.{u}) (β : WellOrderedType.{w}) :
    Subsingleton (OrdinalIso α β) := ⟨fun e₁ e₂ ↦ RelIso.ext fun x ↦ congrArg (fun f :
  OrdinalSimulation α β ↦ f x) (Subsingleton.elim e₁.toSimulation e₂.toSimulation)⟩
/-- Restrict a simulation `f : OrdinalSimulation α β` to an isomorphism `α ↓ x ≃r β ↓ f x`. -/
noncomputable def OrdinalSimulation.restrictInitSeg (f : OrdinalSimulation α β) (x : α) :
    OrdinalIso (α.initSeg x) (β.initSeg (f x)) := ⟨⟨fun a ↦ ⟨f a.1, f.strictMono' a.2⟩,
  fun b ↦ let w := Classical.indefiniteDescription _ (f.initial' b.2); ⟨w.1, w.2.1⟩,
  fun a ↦ Subtype.ext <| f.injective
    (Classical.indefiniteDescription _ (f.initial' (f.strictMono' a.2))).2.2,
  fun b ↦ Subtype.ext (Classical.indefiniteDescription _ (f.initial' b.2)).2.2⟩, f.map_lt_iff⟩
/-- Iterated initial segment `(α ↓ x) ↓ y` is canonically isomorphic to `α ↓ y.1`. -/
def WellOrderedType.initSegInitSegIso (α : WellOrderedType.{u}) (x : α) (y : α.initSeg x) :
    OrdinalIso ((α.initSeg x).initSeg y) (α.initSeg y.1) :=
  ⟨⟨fun z ↦ ⟨z.1.1, z.2⟩, fun w ↦ ⟨⟨w.1, α.lt_trans w.2 y.2⟩, w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, .rfl⟩
/-- Uniqueness of bounding elements: `α ≃r β ↓ y₁` and `α ≃r β ↓ y₂` imply `y₁ = y₂`. -/
theorem WellOrderedType.initSeg_iso_inj {y₁ y₂ : β} (e₁ : OrdinalIso α (β.initSeg y₁))
    (e₂ : OrdinalIso α (β.initSeg y₂)) : y₁ = y₂ := by
  let g : OrdinalIso (β.initSeg y₁) (β.initSeg y₂) := e₁.symm.trans e₂
  have h1 (z : β) (hz : z < y₁) : (g ⟨z, hz⟩).1 = z := congrArg (fun s : OrdinalSimulation
    (β.initSeg y₁) β ↦ s ⟨z, hz⟩) (Subsingleton.elim ((β.initSegSim y₂).comp g.toSimulation)
      (β.initSegSim y₁))
  have h2 (z : β) (hz : z < y₂) : (g.symm ⟨z, hz⟩).1 = z := congrArg (fun s : OrdinalSimulation
    (β.initSeg y₂) β ↦ s ⟨z, hz⟩) (Subsingleton.elim ((β.initSegSim y₁).comp
      (OrdinalIso.toSimulation g.symm)) (β.initSegSim y₂))
  exact β.lt_ext fun z ↦ ⟨fun hz ↦ h1 z hz ▸ (g ⟨z, hz⟩).2, fun hz ↦ h2 z hz ▸ (g.symm ⟨z, hz⟩).2⟩
/-- Data-level strict inequality `α ≺ β` between constructive ordinals (`Σ y : β, α ≃r β ↓ y`). -/
def WellOrderedLtData (α : WellOrderedType.{u}) (β : WellOrderedType.{w}) : Type (max u w) :=
  Σ y : β, OrdinalIso α (β.initSeg y)
instance instSubsingletonWellOrderedLtData : Subsingleton (WellOrderedLtData α β) where
  allEq := fun ⟨y₁, e₁⟩ ⟨_, e₂⟩ ↦ by
    cases WellOrderedType.initSeg_iso_inj e₁ e₂
    exact congrArg (Sigma.mk y₁) ((subsingleton_ordinalIso α (β.initSeg y₁)).elim e₁ e₂)
/-- Propositional strict inequality `α ≺ β` between constructive ordinals. -/
def WellOrderedLt (α : WellOrderedType.{u}) (β : WellOrderedType.{w}) : Prop :=
  Nonempty (WellOrderedLtData α β)
/-- Transport `WellOrderedLtData` across `OrdinalIso` on both sides. -/
def WellOrderedLtData.congrIso.{u₁, u₂, w₁, w₂} {α₁ : WellOrderedType.{u₁}}
    {α₂ : WellOrderedType.{u₂}} {β₁ : WellOrderedType.{w₁}} {β₂ : WellOrderedType.{w₂}}
    (eα : OrdinalIso α₁ α₂) (eβ : OrdinalIso β₁ β₂) (h : WellOrderedLtData α₁ β₁) :
    WellOrderedLtData α₂ β₂ := ⟨eβ h.1, eα.symm.trans (h.2.trans
  ⟨⟨fun y ↦ ⟨eβ y.1, eβ.map_rel_iff.mpr y.2⟩, fun z ↦ ⟨eβ.symm z.1, eβ.map_rel_iff.mp
    (by simpa using z.2)⟩, fun y ↦ Subtype.ext (eβ.symm_apply_apply y.1),
    fun z ↦ Subtype.ext (eβ.apply_symm_apply z.1)⟩, eβ.map_rel_iff⟩)⟩
/-- Constructive initial-segment order characterization: `x < y ↔ α ↓ x ≺ α ↓ y`. -/
theorem initseg_order {x y : α} : x < y ↔ WellOrderedLt (α.initSeg x) (α.initSeg y) :=
  ⟨fun hxy ↦ ⟨⟨⟨x, hxy⟩, (α.initSegInitSegIso y ⟨x, hxy⟩).symm⟩⟩, fun ⟨⟨z, e⟩⟩ ↦
    WellOrderedType.initSeg_iso_inj (RelIso.refl _) (e.trans (α.initSegInitSegIso y z)) ▸ z.2⟩
/-- Classical initial-segment order characterization on `Ordinal.typein`. -/
theorem ordinal_initseg_order {X : Type u} [LinearOrder X] [WellFoundedLT X] (x y : X) :
    x < y ↔ Ordinal.typein (· < · : X → X → Prop) x < Ordinal.typein (· < · : X → X → Prop) y :=
  (Ordinal.typein_lt_typein (· < ·)).symm
/-- Constructive equivalence between simulations `α → β` and initial-segment preservation. -/
noncomputable def ordinalSimulationEquivForallLt (α : WellOrderedType.{u})
    (β : WellOrderedType.{w}) : OrdinalSimulation α β ≃
      (∀ γ : WellOrderedType.{max u w}, WellOrderedLtData γ α → WellOrderedLtData γ β) :=
  ⟨fun f _ hγ ↦ ⟨f hγ.1, hγ.2.trans (f.restrictInitSeg hγ.1)⟩, fun H ↦
    let liftIso (x : α) := (α.initSeg x).ofEquivIso Equiv.ulift.{w, u}
    let w (x : α) := H ((α.initSeg x).ofEquiv Equiv.ulift.{w, u}) ⟨x, liftIso x⟩
    let hex (x : α) := (liftIso x).symm.trans (w x).2
    ⟨fun x ↦ (w x).1, fun x₁ x₂ h ↦ let ⟨d⟩ := initseg_order.mp h
      initseg_order.mpr ⟨d.congrIso (hex x₁) (hex x₂)⟩, fun x b hb ↦ by
      let a' : α.initSeg x := (hex x).symm ⟨b, hb⟩
      have hba' : ((hex x) a').1 = b := congrArg Subtype.val ((hex x).apply_symm_apply ⟨b, hb⟩)
      have hcast : OrdinalIso (β.initSeg ((hex x) a').1) (β.initSeg b) := hba' ▸ RelIso.refl _
      have hiso := (α.initSegInitSegIso x a').symm.trans
        ((((OrdinalIso.toSimulation (hex x)).restrictInitSeg a').trans
          (β.initSegInitSegIso (w x).1 ((hex x) a'))).trans hcast)
      exact ⟨a'.1, a'.2, WellOrderedType.initSeg_iso_inj (hex a'.1) hiso⟩⟩,
   fun _ ↦ Subsingleton.elim _ _,
   fun _ ↦ funext fun _ ↦ funext fun _ ↦ instSubsingletonWellOrderedLtData.elim _ _⟩
end WellOrderedBasic
/-! ## Classical bridge to `Ordinal.{v}` and the large ordinal `OrdV.{v}` -/
section OrdVAndOrdinalBridge
universe v
instance instIsWellOrderWellOrderedType (α : WellOrderedType.{v}) : IsWellOrder α (· < ·) where
  wf := α.lt_wf
  trichotomous x y := by
    refine α.lt_wf.induction (C := fun a ↦ ∀ b : α, ¬ a < b → ¬ b < a → a = b) x (fun a iha b ↦
      α.lt_wf.induction (C := fun c ↦ ¬ a < c → ¬ c < a → a = c) b fun c ihc hnac hnca ↦
        α.lt_ext fun z ↦ ⟨fun hza ↦ ?_, fun hzc ↦ ?_⟩) y
    · by_contra hzc; exact hnca (iha z hza c hzc (fun hcz ↦ hnca (α.lt_trans hcz hza)) ▸ hza)
    · by_contra hza; exact hnac (ihc z hzc (fun haz ↦ hnac (α.lt_trans haz hzc)) hza ▸ hzc)
/-- Map a constructive ordinal `α : WellOrderedType.{v}` to Mathlib's `Ordinal.{v}`. -/
noncomputable def WellOrderedType.toOrdinal (α : WellOrderedType.{v}) : Ordinal.{v} :=
  Ordinal.type (α := α) (· < ·)
/-- Construct a `WellOrderedType.{v}` from `o : Ordinal.{v}` via `o.ToType`. -/
noncomputable def WellOrderedType.ofOrdinal (o : Ordinal.{v}) : WellOrderedType.{v} :=
  { carrier := o.ToType, lt_trans := fun _ _ _ ↦ _root_.lt_trans
    lt_wf := (inferInstance : IsWellOrder o.ToType (· < ·)).wf
    lt_ext := fun x y h ↦ le_antisymm (le_of_not_gt fun hyx ↦ _root_.lt_irrefl y ((h y).mp hyx))
      (le_of_not_gt fun hxy ↦ _root_.lt_irrefl x ((h x).mpr hxy)) }
@[simp] theorem WellOrderedType.toOrdinal_ofOrdinal (o : Ordinal.{v}) :
    (WellOrderedType.ofOrdinal o).toOrdinal = o := Ordinal.type_toType o
@[simp] theorem WellOrderedType.toOrdinal_initSeg (α : WellOrderedType.{v}) (x : α) :
    (α.initSeg x).toOrdinal = Ordinal.typein (α := α) (· < ·) x := rfl
theorem WellOrderedType.toOrdinal_eq_iff {α β : WellOrderedType.{v}} :
    α.toOrdinal = β.toOrdinal ↔ Nonempty (OrdinalIso α β) := Ordinal.type_eq
/-- Equivalence between `OrdinalSimulation α β` and Mathlib's `InitialSeg`. -/
def ordinalSimulationEquivInitialSeg (α β : WellOrderedType.{v}) :
    OrdinalSimulation α β ≃ InitialSeg (· < · : α → α → Prop) (· < · : β → β → Prop) :=
  ⟨fun f ↦ ⟨⟨⟨f, f.injective⟩, f.map_lt_iff⟩,
     fun _ _ hb ↦ let ⟨x', _, h⟩ := f.initial' hb; ⟨x', h⟩⟩,
   fun g ↦ ⟨g, fun _ _ h ↦ g.map_rel_iff.mpr h,
     fun _ _ hb ↦ let ⟨x', hfx', hx'⟩ := g.exists_eq_iff_rel.mp hb; ⟨x', hx', hfx'⟩⟩,
   fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
theorem WellOrderedType.toOrdinal_le_iff {α β : WellOrderedType.{v}} :
    α.toOrdinal ≤ β.toOrdinal ↔ Nonempty (OrdinalSimulation α β) :=
  Ordinal.type_le_iff.trans (ordinalSimulationEquivInitialSeg α β).symm.nonempty_congr
theorem WellOrderedType.toOrdinal_lt_iff {α β : WellOrderedType.{v}} :
    α.toOrdinal < β.toOrdinal ↔ WellOrderedLt α β :=
  ⟨fun h ↦ let ⟨y, hy⟩ := Ordinal.typein_surj (α := β) (· < ·) h
     ⟨⟨y, Classical.choice (WellOrderedType.toOrdinal_eq_iff.mp hy.symm)⟩⟩,
   fun ⟨⟨y, e⟩⟩ ↦ by
     rw [WellOrderedType.toOrdinal_eq_iff.mpr ⟨e⟩, WellOrderedType.toOrdinal_initSeg]
     exact Ordinal.typein_lt_type (· < ·) y⟩
/-- Setoid on `WellOrderedType.{v}` identifying order-isomorphic constructive ordinals. -/
def wellOrderedIsoSetoid : Setoid WellOrderedType.{v} := ⟨fun α β ↦ Nonempty (OrdinalIso α β),
  ⟨fun _ ↦ ⟨RelIso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩⟩
/-- Isomorphism quotient `Ord_V` of constructive ordinals in `Type v`. -/
def OrdV : Type (v + 1) := Quotient wellOrderedIsoSetoid.{v}
/-- Canonical quotient projection `WellOrderedType.{v} → OrdV.{v}`. -/
def OrdV.mk (α : WellOrderedType.{v}) : OrdV.{v} := Quotient.mk wellOrderedIsoSetoid α
theorem isHSet_ordV : IsHSet OrdV.{v} := fun _ _ ↦ ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
@[simp] theorem OrdV.mk_eq_iff {α β : WellOrderedType.{v}} :
    OrdV.mk α = OrdV.mk β ↔ Nonempty (OrdinalIso α β) := Quotient.eq
instance instIsLocallySmallEqOrdV : IsLocallySmallEq.{v, v + 1} OrdV.{v} where
  small_eq x y := Quotient.inductionOn₂ x y fun α β ↦ let _ := subsingleton_ordinalIso α β
    nonempty_smallTypeData_iff_small.mp ⟨⟨OrdinalIso α β, ⟨fun e ↦ ⟨OrdV.mk_eq_iff.mpr ⟨e⟩⟩,
      fun p ↦ Classical.choice (OrdV.mk_eq_iff.mp p.down), fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ Subsingleton.elim _ _⟩⟩⟩
instance instPartialOrderOrdV : PartialOrder OrdV.{v} where
  le := Quotient.lift₂ (fun α β ↦ Nonempty (OrdinalSimulation α β)) fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦
    propext ⟨fun ⟨f⟩ ↦ ⟨e₂.toSimulation.comp (f.comp (OrdinalIso.toSimulation e₁.symm))⟩,
      fun ⟨g⟩ ↦ ⟨(OrdinalIso.toSimulation e₂.symm).comp (g.comp e₁.toSimulation)⟩⟩
  lt := Quotient.lift₂ (fun α β ↦ WellOrderedLt α β) fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦
    propext ⟨fun ⟨d⟩ ↦ ⟨d.congrIso e₁ e₂⟩, fun ⟨d⟩ ↦ ⟨d.congrIso e₁.symm e₂.symm⟩⟩
  le_refl x := Quotient.inductionOn x fun α ↦ ⟨OrdinalSimulation.id α⟩
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ ⟨f⟩ ⟨g⟩ ↦ ⟨g.comp f⟩
  lt_iff_le_not_ge x y := Quotient.inductionOn₂ x y fun α β ↦ by
    change WellOrderedLt α β ↔ Nonempty (OrdinalSimulation α β) ∧ ¬ Nonempty (OrdinalSimulation β α)
    rw [← WellOrderedType.toOrdinal_lt_iff, ← WellOrderedType.toOrdinal_le_iff,
      ← WellOrderedType.toOrdinal_le_iff, lt_iff_le_not_ge]
  le_antisymm x y := Quotient.inductionOn₂ x y fun α β ⟨f⟩ ⟨g⟩ ↦ OrdV.mk_eq_iff.mpr
    ⟨InitialSeg.antisymm (ordinalSimulationEquivInitialSeg α β f)
      (ordinalSimulationEquivInitialSeg β α g)⟩
@[simp] theorem OrdV.mk_le_iff {α β : WellOrderedType.{v}} :
    OrdV.mk α ≤ OrdV.mk β ↔ Nonempty (OrdinalSimulation α β) := Iff.rfl
@[simp] theorem OrdV.mk_lt_iff {α β : WellOrderedType.{v}} :
    OrdV.mk α < OrdV.mk β ↔ WellOrderedLt α β := Iff.rfl
/-- Canonical order isomorphism `OrdV.{v} ≃o Ordinal.{v}`. -/
noncomputable def ordVOrderIsoOrdinal : OrdV.{v} ≃o Ordinal.{v} :=
  ⟨⟨Quotient.lift WellOrderedType.toOrdinal fun _ _ ↦ WellOrderedType.toOrdinal_eq_iff.mpr,
    fun o ↦ OrdV.mk (WellOrderedType.ofOrdinal o), fun x ↦ Quotient.inductionOn x fun α ↦
      OrdV.mk_eq_iff.mpr (WellOrderedType.toOrdinal_eq_iff.mp
        (WellOrderedType.toOrdinal_ofOrdinal α.toOrdinal)), WellOrderedType.toOrdinal_ofOrdinal⟩,
   fun {x y} ↦ Quotient.inductionOn₂ x y fun _ _ ↦ WellOrderedType.toOrdinal_le_iff⟩
/-- `OrdV.{v}` itself forms a `WellOrderedType.{v + 1}` in the next universe. -/
def ordVAsWellOrderedType : WellOrderedType.{v + 1} :=
  { carrier := OrdV.{v}, lt_trans := fun _ _ _ ↦ _root_.lt_trans
    lt_wf := Subrelation.wf (fun {_ _} h ↦ ordVOrderIsoOrdinal.lt_iff_lt.mpr h)
      (InvImage.wf ordVOrderIsoOrdinal Ordinal.lt_wf)
    lt_ext := fun _ _ h ↦ ordVOrderIsoOrdinal.injective <| le_antisymm
      (le_of_forall_lt fun _ hc ↦ ordVOrderIsoOrdinal.symm_apply_lt.mp
        ((h _).mp (ordVOrderIsoOrdinal.symm_apply_lt.mpr hc)))
      (le_of_forall_lt fun _ hc ↦ ordVOrderIsoOrdinal.symm_apply_lt.mp
        ((h _).mpr (ordVOrderIsoOrdinal.symm_apply_lt.mpr hc))) }
/-- Canonical simulation sending `x : α` to `OrdV.mk (α.initSeg x)` in `OrdV.{v}`. -/
def initSegToOrdV (α : WellOrderedType.{v}) : OrdinalSimulation α ordVAsWellOrderedType.{v} :=
  ⟨fun x ↦ OrdV.mk (α.initSeg x), fun _ _ h ↦ initseg_order.mp h,
   fun x γ ↦ Quotient.inductionOn γ fun _ (hδ : _ < OrdV.mk (α.initSeg x)) ↦
    let ⟨z, e⟩ := Classical.choice (OrdV.mk_lt_iff.mp hδ)
    ⟨z.1, z.2, OrdV.mk_eq_iff.mpr ⟨(e.trans (α.initSegInitSegIso x z)).symm⟩⟩⟩
/-- Burali-Forti theorem: `OrdV.{v}` is not order-isomorphic to any ordinal in `Type v`. -/
theorem not_nonempty_ordinalIso_ordV :
    ¬ ∃ α : WellOrderedType.{v}, Nonempty (OrdinalIso ordVAsWellOrderedType.{v} α) := by
  rintro ⟨α, ⟨e⟩⟩; let x₀ : α := e.toEquiv (OrdV.mk α)
  have hid (x : α) : e.toEquiv (OrdV.mk (α.initSeg x)) = x := congrArg (fun f :
    OrdinalSimulation α α ↦ f x) (Subsingleton.elim (e.toSimulation.comp (initSegToOrdV α)) (.id α))
  have hx₀ : e.toEquiv (OrdV.mk (α.initSeg x₀)) < x₀ :=
    e.map_rel_iff.mpr (OrdV.mk_lt_iff.mpr ⟨⟨x₀, RelIso.refl _⟩⟩)
  rw [hid x₀] at hx₀; exact α.lt_irrefl x₀ hx₀
/-- Simulation `α → β` iff strict-predecessor inclusion on `OrdV` iff `OrdV.mk α ≤ OrdV.mk β`. -/
theorem ord_order_tfae (α β : WellOrderedType.{v}) :
    (Nonempty (OrdinalSimulation α β) ↔ ∀ γ : OrdV.{v}, γ < OrdV.mk α → γ < OrdV.mk β) ∧
    (Nonempty (OrdinalSimulation α β) ↔ OrdV.mk α ≤ OrdV.mk β) :=
  ⟨⟨fun ⟨f⟩ γ ↦ Quotient.inductionOn γ fun δ (hδ : OrdV.mk δ < OrdV.mk α) ↦ OrdV.mk_lt_iff.mpr
      ⟨(ordinalSimulationEquivForallLt α β f) δ (Classical.choice (OrdV.mk_lt_iff.mp hδ))⟩,
    fun h ↦ ⟨(ordinalSimulationEquivForallLt α β).symm fun δ d ↦
      Classical.choice (OrdV.mk_lt_iff.mp (h (OrdV.mk δ) (OrdV.mk_lt_iff.mpr ⟨d⟩)))⟩⟩, Iff.rfl⟩
/-- `Ordinal.{v}` characterization of `OrdinalSimulation α β` via `<` and `≤` on `Ordinal.{v}`. -/
theorem ordinal_ord_order (α β : WellOrderedType.{v}) :
    ((∃ _ : OrdinalSimulation α β, True) ↔ ∀ γ : Ordinal.{v}, γ < α.toOrdinal → γ < β.toOrdinal) ∧
    ((∃ _ : OrdinalSimulation α β, True) ↔ α.toOrdinal ≤ β.toOrdinal) :=
  have h1 : (∃ _ : OrdinalSimulation α β, True) ↔ α.toOrdinal ≤ β.toOrdinal :=
    ⟨fun ⟨f, _⟩ ↦ WellOrderedType.toOrdinal_le_iff.mpr ⟨f⟩, fun h ↦
      let ⟨f⟩ := WellOrderedType.toOrdinal_le_iff.mp h; ⟨f, trivial⟩⟩
  ⟨h1.trans ⟨fun hle _ hγ ↦ hγ.trans_le hle, le_of_forall_lt⟩, h1⟩
end OrdVAndOrdinalBridge
/-! ## Small suprema of small ordinals: set quotients and set replacement -/
section OrdinalSmallSuprema
universe v
theorem AbstractSetQuotient.indProp {X : Type v} {R : OmegaEquivRel.{v, v} X}
    (sq : AbstractSetQuotient.{v, v, v, v + 1} R) (P : sq.carrier → Prop)
    (h : ∀ x : X, P (sq.eta x)) (q : sq.carrier) : P q :=
  let _ (a : sq.carrier) : Subsingleton (ULift.{v + 1, 0} (PLift (P a))) := ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl⟩
  (sq.induction (P := fun a ↦ ULift.{v + 1, 0} (PLift (P a))) (fun x ↦ .up ⟨h x⟩) q).down.down
section QuotSupConstruction
variable {I : Type v} (α : I → WellOrderedType.{v})
/-- `Omega.{v}` equivalence relation `(i, x) ≈ (j, y) := (α i ↓ x ≃r α j ↓ y)` on `Σ i : I, α i`. -/
def ordSupEquivRel : OmegaEquivRel.{v, v} (Σ i : I, α i) :=
  ⟨fun p q ↦ Omega.ofSubsingleton (OrdinalIso ((α p.1).initSeg p.2) ((α q.1).initSeg q.2)),
   fun _ ↦ ⟨RelIso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩
variable (sq : AbstractSetQuotient.{v, v, v, v + 1} (ordSupEquivRel α))
/-- Canonical descent of `(i, x) ↦ OrdV.mk (α i ↓ x)` to `sq.carrier → OrdV.{v}`. -/
def quotSupToOrdV : sq.carrier → OrdV.{v} :=
  sq.desc isHSet_ordV (fun p ↦ OrdV.mk ((α p.1).initSeg p.2)) fun _ _ h ↦ OrdV.mk_eq_iff.mpr h
@[simp] theorem quotSupToOrdV_eta (i : I) (x : α i) :
    quotSupToOrdV α sq (sq.eta ⟨i, x⟩) = OrdV.mk ((α i).initSeg x) := sq.desc_eta isHSet_ordV _ _ _
theorem quotSupToOrdV_injective : Function.Injective (quotSupToOrdV α sq) := fun q₁ q₂ ↦
  sq.indProp (fun a ↦ quotSupToOrdV α sq a = quotSupToOrdV α sq q₂ → a = q₂) (fun p₁ ↦
    sq.indProp (fun b ↦ quotSupToOrdV α sq (sq.eta p₁) = quotSupToOrdV α sq b → sq.eta p₁ = b)
      (fun p₂ heq ↦ sq.respects <| OrdV.mk_eq_iff.mp <| (quotSupToOrdV_eta α sq p₁.1
        p₁.2).symm.trans (heq.trans (quotSupToOrdV_eta α sq p₂.1 p₂.2))) q₂) q₁
theorem quotSupToOrdV_downward {q : sq.carrier} {γ : OrdV.{v}} :
    γ < quotSupToOrdV α sq q → ∃ r : sq.carrier, quotSupToOrdV α sq r = γ :=
  sq.indProp (fun a ↦ γ < quotSupToOrdV α sq a → ∃ r, quotSupToOrdV α sq r = γ) (fun ⟨i, x⟩ hx ↦
    let ⟨x', _, hx'⟩ := (initSegToOrdV (α i)).initial' ((quotSupToOrdV_eta α sq i x) ▸ hx)
    ⟨sq.eta ⟨i, x'⟩, (quotSupToOrdV_eta α sq i x').trans hx'⟩) q
/-- Constructive quotient supremum `WellOrderedType.{v}` from an `AbstractSetQuotient`. -/
def quotSupWellOrder : WellOrderedType.{v} :=
  { carrier := sq.carrier, instLT := ⟨fun q₁ q₂ ↦ quotSupToOrdV α sq q₁ < quotSupToOrdV α sq q₂⟩
    lt_trans := fun _ _ _ ↦ _root_.lt_trans (α := OrdV.{v})
    lt_wf := InvImage.wf (quotSupToOrdV α sq) ordVAsWellOrderedType.lt_wf
    lt_ext := fun q₁ q₂ h ↦ quotSupToOrdV_injective α sq <| ordVAsWellOrderedType.lt_ext fun _ ↦
      ⟨fun h₁ ↦ let ⟨r, hr⟩ := quotSupToOrdV_downward α sq h₁
        hr ▸ (h r).mp (hr.symm ▸ h₁ : quotSupToOrdV α sq r < quotSupToOrdV α sq q₁),
       fun h₂ ↦ let ⟨r, hr⟩ := quotSupToOrdV_downward α sq h₂
        hr ▸ (h r).mpr (hr.symm ▸ h₂ : quotSupToOrdV α sq r < quotSupToOrdV α sq q₂)⟩ }
/-- Canonical simulation `α i → quotSupWellOrder α sq` sending `x` to `sq.eta ⟨i, x⟩`. -/
def quotSupInclusion (i : I) : OrdinalSimulation (α i) (quotSupWellOrder α sq) :=
  ⟨fun x ↦ sq.eta ⟨i, x⟩, fun x y h ↦ by
     change quotSupToOrdV α sq (sq.eta ⟨i, x⟩) < quotSupToOrdV α sq (sq.eta ⟨i, y⟩)
     rw [quotSupToOrdV_eta, quotSupToOrdV_eta]; exact initseg_order.mp h, fun x q hq ↦ by
     change quotSupToOrdV α sq q < quotSupToOrdV α sq (sq.eta ⟨i, x⟩) at hq
     rw [quotSupToOrdV_eta] at hq; obtain ⟨x', hx', hfx'⟩ := (initSegToOrdV (α i)).initial' hq
     exact ⟨x', hx', quotSupToOrdV_injective α sq ((quotSupToOrdV_eta α sq i x').trans hfx')⟩⟩
/-- Universal simulation `quotSupWellOrder α sq → β` induced by simulations `α i → β`. -/
noncomputable def quotSupUniversal {β : WellOrderedType.{v}}
    (f : ∀ i : I, OrdinalSimulation (α i) β) : OrdinalSimulation (quotSupWellOrder α sq) β :=
  have hβ : IsHSet (ULift.{v + 1, v} β) :=
    isHSet_of_invertibleData (InvertibleData.ofEquiv Equiv.ulift) β.isHSet
  have hr : RespectsEquivRel (ordSupEquivRel α) (fun p : Σ i, α i ↦ ULift.up (f p.1 p.2)) :=
    fun ⟨i, x⟩ ⟨j, y⟩ ⟨e⟩ ↦ congrArg ULift.up <| WellOrderedType.initSeg_iso_inj
      ((f i).restrictInitSeg x) (e.trans ((f j).restrictInitSeg y))
  let fHat (q : sq.carrier) : β := (sq.desc hβ _ hr q).down
  have heta (i : I) (x : α i) : fHat (sq.eta ⟨i, x⟩) = f i x :=
    congrArg ULift.down (sq.desc_eta hβ _ hr ⟨i, x⟩)
  have hcomm (q : sq.carrier) : OrdV.mk (β.initSeg (fHat q)) = quotSupToOrdV α sq q :=
    sq.indProp (fun a ↦ OrdV.mk (β.initSeg (fHat a)) = quotSupToOrdV α sq a) (fun ⟨i, x⟩ ↦ by
      rw [heta, quotSupToOrdV_eta]; exact OrdV.mk_eq_iff.mpr ⟨((f i).restrictInitSeg x).symm⟩) q
  ⟨fHat, fun q₁ q₂ h ↦ initseg_order.mpr <| OrdV.mk_lt_iff.mp (by rw [hcomm q₁, hcomm q₂]; exact h),
   fun q b ↦ sq.indProp (fun a ↦ b < fHat a → ∃ q' : quotSupWellOrder α sq, q' < a ∧ fHat q' = b)
     (fun ⟨i, x⟩ hbx ↦ let ⟨y, hy, hfy⟩ := (f i).initial' ((heta i x) ▸ hbx)
       ⟨sq.eta ⟨i, y⟩, (quotSupInclusion α sq i).strictMono' hy, (heta i y).trans hfy⟩) q⟩
/-- `OrdV.mk (quotSupWellOrder α sq)` is the least upper bound of `i ↦ OrdV.mk (α i)` in `OrdV`. -/
theorem isSupFamily_quotSupWellOrder :
    IsSupFamily (fun i ↦ OrdV.mk (α i)) (OrdV.mk (quotSupWellOrder α sq)) :=
  ⟨fun i ↦ OrdV.mk_le_iff.mpr ⟨quotSupInclusion α sq i⟩, fun y hy ↦ Quotient.inductionOn y
    (fun β (hβ : ∀ i : I, OrdV.mk (α i) ≤ OrdV.mk β) ↦ OrdV.mk_le_iff.mpr
      ⟨quotSupUniversal α sq fun i ↦ Classical.choice (OrdV.mk_le_iff.mp (hβ i))⟩) hy⟩
end QuotSupConstruction
private theorem transfer_ordV_sup {I : Type v} {F : I → Ordinal.{v}} {s : OrdV.{v}}
    (hs : IsSupFamily (fun i ↦ ordVOrderIsoOrdinal.symm (F i)) s) :
    IsSupFamily F (ordVOrderIsoOrdinal s) :=
  ⟨fun i ↦ by simpa using ordVOrderIsoOrdinal.monotone (hs.1 i), fun _ hy ↦
    ordVOrderIsoOrdinal.le_symm_apply.mp (hs.2 _ fun i ↦ ordVOrderIsoOrdinal.symm.monotone (hy i))⟩
/-- Small ordinal suprema in `OrdV.{v}` from `HasSmallSetQuotients.{v, v, v + 1}`. -/
theorem ordV_hasSup_of_hasSmallSetQuotients (hsq : HasSmallSetQuotients.{v, v, v + 1})
    {I : Type v} (F : I → OrdV.{v}) : ∃ s : OrdV.{v}, IsSupFamily F s := by
  let α (i : I) : WellOrderedType.{v} := Classical.choose (Quotient.exists_rep (F i))
  have hα (i : I) : OrdV.mk (α i) = F i := Classical.choose_spec (Quotient.exists_rep (F i))
  obtain ⟨sq⟩ := hsq (Σ i : I, α i) (ordSupEquivRel α)
  exact ⟨OrdV.mk (quotSupWellOrder α sq), funext hα ▸ isSupFamily_quotSupWellOrder α sq⟩
/-- Small ordinal suprema in `Ordinal.{v}` from `HasSmallSetQuotients.{v, v, v + 1}`. -/
theorem ordinal_hasSup_of_hasSmallSetQuotients (hsq : HasSmallSetQuotients.{v, v, v + 1})
    {I : Type v} (F : I → Ordinal.{v}) : ∃ s : Ordinal.{v}, IsSupFamily F s :=
  let ⟨s, hs⟩ := ordV_hasSup_of_hasSmallSetQuotients hsq (ordVOrderIsoOrdinal.symm ∘ F)
  ⟨ordVOrderIsoOrdinal s, transfer_ordV_sup hs⟩
section ImageSupConstruction
variable {I : Type v} (α : I → WellOrderedType.{v})
/-- Initial-segment map `(Σ i : I, α i) → OrdV.{v}` sending `⟨i, x⟩` to `OrdV.mk (α i ↓ x)`. -/
def ordInitSegMap (p : Σ i : I, α i) : OrdV.{v} := OrdV.mk ((α p.1).initSeg p.2)
/-- `MapImage (ordInitSegMap α)` is equivalent to `{ γ : OrdV.{v} | ∃ i, γ < OrdV.mk (α i) }`. -/
noncomputable def ordInitSegImageEquiv :
    MapImage (ordInitSegMap α) ≃ Σ γ : OrdV.{v}, Trunc (Σ i : I, PLift (γ < OrdV.mk (α i))) :=
  ⟨fun w ↦ ⟨w.1, truncRecSubsingleton (fun ⟨⟨i, x⟩, hx⟩ ↦
      Trunc.mk ⟨i, ⟨hx ▸ OrdV.mk_lt_iff.mpr ⟨⟨x, RelIso.refl _⟩⟩⟩⟩) w.2⟩, fun w ↦ ⟨w.1,
    truncRecSubsingleton (fun ⟨i, ⟨hγ⟩⟩ ↦
      have hδ : OrdV.mk _ = w.1 := Classical.choose_spec (Quotient.exists_rep w.1)
      let ⟨x, e⟩ := Classical.choice (OrdV.mk_lt_iff.mp (hδ.symm ▸ hγ))
      Trunc.mk ⟨⟨i, x⟩, (OrdV.mk_eq_iff.mpr ⟨e⟩).symm.trans hδ⟩) w.2⟩,
   fun _ ↦ sigma_eq_iff_fst_eq.mpr rfl, fun _ ↦ sigma_eq_iff_fst_eq.mpr rfl⟩
/-- Constructive well-order structure on `MapImage (ordInitSegMap α)` induced from `OrdV.{v}`. -/
def imageSupWellOrder : WellOrderedType.{v + 1} :=
  { carrier := MapImage (ordInitSegMap α), instLT := ⟨fun w₁ w₂ ↦ w₁.1 < w₂.1⟩
    lt_trans := fun _ _ _ ↦ _root_.lt_trans (α := OrdV.{v})
    lt_wf := InvImage.wf Sigma.fst ordVAsWellOrderedType.lt_wf
    lt_ext := fun w₁ w₂ h ↦ sigma_eq_iff_fst_eq.mpr <| ordVAsWellOrderedType.lt_ext fun δ ↦
      ⟨fun h₁ ↦ (h ⟨δ, Classical.choice <| Trunc.ind (β := fun _ ↦ Nonempty (Trunc _))
         (fun ⟨⟨i, _⟩, hx⟩ ↦ let ⟨x', _, hx'⟩ := (initSegToOrdV (α i)).initial' (hx.symm ▸ h₁)
           ⟨Trunc.mk ⟨⟨i, x'⟩, hx'⟩⟩) w₁.2⟩).mp h₁,
       fun h₂ ↦ (h ⟨δ, Classical.choice <| Trunc.ind (β := fun _ ↦ Nonempty (Trunc _))
         (fun ⟨⟨i, _⟩, hx⟩ ↦ let ⟨x', _, hx'⟩ := (initSegToOrdV (α i)).initial' (hx.symm ▸ h₂)
           ⟨Trunc.mk ⟨⟨i, x'⟩, hx'⟩⟩) w₂.2⟩).mpr h₂⟩ }
/-- Canonical simulation `α i → imageSupWellOrder α` via `corestriction (ordInitSegMap α)`. -/
def imageSupInclusion (i : I) : OrdinalSimulation (α i) (imageSupWellOrder α) :=
  ⟨fun x ↦ corestriction (ordInitSegMap α) ⟨i, x⟩, fun _ _ h ↦ initseg_order.mp h,
   fun _ _ hw ↦ let ⟨x', hx', hfx'⟩ := (initSegToOrdV (α i)).initial' hw
     ⟨x', hx', sigma_eq_iff_fst_eq.mpr hfx'⟩⟩
/-- Universal simulation `imageSupWellOrder α → β` constructed via `factorThroughTrunc`. -/
noncomputable def imageSupUniversal {β : WellOrderedType.{v}}
    (f : ∀ i : I, OrdinalSimulation (α i) β) : OrdinalSimulation (imageSupWellOrder α) β := by
  let fibFn (γ : OrdV.{v}) (u : Fiber (ordInitSegMap α) γ) : β := f u.1.1 u.1.2
  have hconst (γ : OrdV.{v}) : IsConstantMap (fibFn γ) := fun ⟨⟨i, x⟩, hx⟩ ⟨⟨j, y⟩, hy⟩ ↦
    WellOrderedType.initSeg_iso_inj ((f i).restrictInitSeg x)
      ((Classical.choice (OrdV.mk_eq_iff.mp (hx.trans hy.symm))).trans ((f j).restrictInitSeg y))
  let g (w : MapImage (ordInitSegMap α)) : β := factorThroughTrunc (fibFn w.1) (hconst w.1) w.2
  have hg_cor (i : I) (x : α i) : g (corestriction (ordInitSegMap α) ⟨i, x⟩) = f i x := rfl
  have hcomm (w : MapImage (ordInitSegMap α)) : OrdV.mk (β.initSeg (g w)) = w.1 :=
    (truncRecSubsingleton (Q := PLift (OrdV.mk (β.initSeg (g w)) = w.1)) (fun ⟨⟨i, x⟩, hx⟩ ↦ ⟨by
      have hw : w = corestriction (ordInitSegMap α) ⟨i, x⟩ := sigma_eq_iff_fst_eq.mpr hx.symm
      rw [hw, hg_cor]; exact OrdV.mk_eq_iff.mpr ⟨((f i).restrictInitSeg x).symm⟩⟩) w.2).down
  refine ⟨g, fun w₁ w₂ h ↦ initseg_order.mpr <| OrdV.mk_lt_iff.mp
    (by rw [hcomm w₁, hcomm w₂]; exact h), fun w b hb ↦ (truncRecSubsingleton
      (Q := PLift (b < g w → ∃ w' : MapImage (ordInitSegMap α), w'.1 < w.1 ∧ g w' = b))
      (fun ⟨⟨i, x⟩, hx⟩ ↦ ⟨fun hbw ↦ by
        have hw : w = corestriction (ordInitSegMap α) ⟨i, x⟩ := sigma_eq_iff_fst_eq.mpr hx.symm
        obtain ⟨y, hy, hfy⟩ := (f i).initial' (((congrArg g hw).trans (hg_cor i x)) ▸ hbw)
        exact ⟨corestriction (ordInitSegMap α) ⟨i, y⟩, hx ▸ initseg_order.mp hy,
          (hg_cor i y).trans hfy⟩⟩) w.2).down hb⟩
end ImageSupConstruction
/-- Small ordinal suprema in `OrdV.{v}` from `SetReplacementPrinciple.{v, v, v, v + 1}`. -/
theorem ordV_hasSup_of_setReplacement (hsr : SetReplacementPrinciple.{v, v, v, v + 1})
    {I : Type v} (F : I → OrdV.{v}) : ∃ s : OrdV.{v}, IsSupFamily F s := by
  let α (i : I) : WellOrderedType.{v} := Classical.choose (Quotient.exists_rep (F i))
  have hα (i : I) : OrdV.mk (α i) = F i := Classical.choose_spec (Quotient.exists_rep (F i))
  obtain ⟨_, eS⟩ := nonempty_smallTypeData_iff_small.mpr <|
    hsr (Σ i : I, α i) OrdV.{v} isHSet_ordV (ordInitSegMap α) ⟨_, ⟨Equiv.refl _⟩⟩
  let supWO : WellOrderedType.{v} := (imageSupWellOrder α).ofEquiv eS
  have eIso : OrdinalIso supWO (imageSupWellOrder α) := (imageSupWellOrder α).ofEquivIso eS
  have hsup : IsSupFamily (fun i ↦ OrdV.mk (α i)) (OrdV.mk supWO) :=
    ⟨fun i ↦ OrdV.mk_le_iff.mpr ⟨(OrdinalIso.toSimulation eIso.symm).comp (imageSupInclusion α i)⟩,
     fun y hy ↦ Quotient.inductionOn y (fun β (hβ : ∀ i : I, OrdV.mk (α i) ≤ OrdV.mk β) ↦
       OrdV.mk_le_iff.mpr ⟨(imageSupUniversal α fun i ↦
         Classical.choice (OrdV.mk_le_iff.mp (hβ i))).comp eIso.toSimulation⟩) hy⟩
  exact ⟨OrdV.mk supWO, by simpa only [funext hα] using hsup⟩
/-- Small ordinal suprema in `Ordinal.{v}` from `SetReplacementPrinciple.{v, v, v, v + 1}`. -/
theorem ordinal_hasSup_of_setReplacement (hsr : SetReplacementPrinciple.{v, v, v, v + 1})
    {I : Type v} (F : I → Ordinal.{v}) : ∃ s : Ordinal.{v}, IsSupFamily F s :=
  let ⟨s, hs⟩ := ordV_hasSup_of_setReplacement hsr (ordVOrderIsoOrdinal.symm ∘ F)
  ⟨ordVOrderIsoOrdinal s, transfer_ordV_sup hs⟩
instance instIsVSupLatticeOrdV : IsVSupLattice.{v, v + 1} OrdV.{v} :=
  ⟨ordV_hasSup_of_setReplacement setReplacementPrinciple_holds⟩
instance instIsVSupLatticeOrdinal : IsVSupLattice.{v, v + 1} Ordinal.{v} :=
  ⟨ordinal_hasSup_of_setReplacement setReplacementPrinciple_holds⟩
instance instIsVdcpoOrdinal : IsVdcpo.{v, v + 1} Ordinal.{v} := IsVSupLattice.toIsVdcpo Ordinal.{v}
theorem ordinal_bddAbove_range {I : Type v} (F : I → Ordinal.{v}) : BddAbove (Set.range F) :=
  (isSupFamily_iff_isLUB_range.mp (isSupFamily_vSup F)).bddAbove
/-- `vSup F` on `Ordinal.{v}` coincides with `⨆ i, F i` (including when `I` is empty). -/
theorem ordinal_vSup_eq_iSup {I : Type v} (F : I → Ordinal.{v}) : vSup F = ⨆ i, F i := by
  by_cases hI : Nonempty I
  · exact (isSupFamily_iff_isLUB_range.mp (isSupFamily_vSup F)).ciSup_eq.symm
  · have := not_nonempty_iff.mp hI; rw [ciSup_of_empty]
    exact le_antisymm (vSup_le F isEmptyElim) bot_le
theorem isSupFamily_ordinal_iSup {I : Type v} (F : I → Ordinal.{v}) : IsSupFamily F (⨆ i, F i) :=
  ordinal_vSup_eq_iSup F ▸ isSupFamily_vSup F
instance instIsLocallySmallEqOrdinal : IsLocallySmallEq.{v, v + 1} Ordinal.{v} :=
  ⟨fun a b ↦ ⟨ULift.{v, 0} (PLift (a = b)), ⟨Equiv.ulift.symm⟩⟩⟩
theorem isLocallySmallOrder_ordinal : IsLocallySmallOrder.{v, v + 1} Ordinal.{v} := fun a b ↦
  ⟨⟨ULift.{v, 0} (PLift (a ≤ b)), ⟨Equiv.ulift.symm⟩⟩⟩
/-- `OrdV.{v}` has no maximal element (`∀ x, ∃ y, x < y`). -/
theorem ordV_no_maximal (x : OrdV.{v}) : ∃ y : OrdV.{v}, x < y :=
  ⟨ordVOrderIsoOrdinal.symm (Order.succ (ordVOrderIsoOrdinal x)),
   ordVOrderIsoOrdinal.lt_symm_apply.mpr (Order.lt_succ _)⟩
/-- `Ordinal.{v}` has no maximal element (`∀ α, ∃ β, α < β`), witnessed by `Order.succ α`. -/
theorem ordinal_no_maximal (o : Ordinal.{v}) : ∃ b : Ordinal.{v}, o < b := ⟨_, Order.lt_succ o⟩
theorem ordinal_not_isMax (o : Ordinal.{v}) : ¬ IsMax o := fun h ↦
  (Order.lt_succ o).not_ge (h (Order.le_succ o))
/-- The locally `v`-small `v`-sup-lattice `Ordinal.{v}` does not have all `v`-infima. -/
theorem not_hasAllVInfima_ordinal : ¬ HasAllVInfima.{v, v + 1} Ordinal.{v} := fun h ↦
  let ⟨g, hg⟩ := h PEmpty.{v + 1} PEmpty.elim
  ordinal_not_isMax g fun _ _ ↦ hg.2 (by rintro _ ⟨x, _⟩; exact PEmpty.elim x)
/-- Monotone successor endomap `Order.succ : Ordinal.{v} →o Ordinal.{v}`. -/
noncomputable def ordinalSuccHom : Ordinal.{v} →o Ordinal.{v} :=
  ⟨Order.succ, fun _ _ h ↦ Order.succ_le_succ h⟩
/-- The monotone successor map `ordinalSuccHom` on `Ordinal.{v}` has no fixed point. -/
theorem ordinal_succ_no_fixedPoint (o : Ordinal.{v}) : ordinalSuccHom o ≠ o := (Order.lt_succ o).ne'
/-- The monotone identity map on `Ordinal.{v}` has no greatest fixed point. -/
theorem ordinal_id_no_greatest_fixedPoint :
    ¬ ∃ x : Ordinal.{v}, IsGreatest { y : Ordinal.{v} | OrderHom.id y = y } x :=
  fun ⟨x, _, hmax⟩ ↦ (Order.lt_succ x).not_ge (hmax rfl)
/-- Refutation of large Tarski's Theorem (`¬ HasGreatestFixedPointsVSup.{v, v + 1}`) via
`Ordinal.{v}`. -/
theorem not_tarski_succ_univ : ¬ HasGreatestFixedPointsVSup.{v, v + 1} := fun hT ↦
  ordinal_id_no_greatest_fixedPoint (hT Ordinal.{v} isLocallySmallOrder_ordinal OrderHom.id)
/-- `InflMonoEndo Ordinal.{v}` has no greatest element (large Pataraia's Lemma fails). -/
theorem not_pataraia_lemma_ordinal :
    ¬ ∃ γ : InflMonoEndo Ordinal.{v}, ∀ g : InflMonoEndo Ordinal.{v}, g ≤ γ := fun ⟨γ, hγ⟩ ↦
  (Order.lt_succ (γ.1 0)).not_ge
    (hγ ⟨ordinalSuccHom.comp γ.1, fun x ↦ (γ.2 x).trans (Order.le_succ _)⟩ 0)
/-- Refutation of large Pataraia's Fixed Point Theorem
(`¬ HasLeastFixedPointsPointedVdcpo.{v, v + 1}`). -/
theorem not_pataraia_succ_univ : ¬ HasLeastFixedPointsPointedVdcpo.{v, v + 1} := fun hP ↦
  let ⟨x, hx, _⟩ := hP Ordinal.{v} ordinalSuccHom; ordinal_succ_no_fixedPoint x hx
end OrdinalSmallSuprema
/-! ## Families and subsets -/
/-- `s : X` is the supremum of `S : Powerset.{t, u} X` via `SubsetTotalSpace S → X`. -/
def IsSupSubset.{t, u} {X : Type u} [Preorder X] (S : Powerset.{t, u} X) (s : X) : Prop :=
  IsSupFamily (fun w : SubsetTotalSpace S ↦ w.1) s
theorem isSupSubset_iff_isLUB.{t, u} {X : Type u} [Preorder X] {S : Powerset.{t, u} X} {s : X} :
    IsSupSubset S s ↔ IsLUB { x : X | (S x).Hold } s := by
  have hr : Set.range (fun w : SubsetTotalSpace S ↦ w.1) = { x : X | (S x).Hold } :=
    Set.ext fun x ↦ ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2.down.down, fun hx ↦ ⟨⟨x, ULift.up ⟨hx⟩⟩, rfl⟩⟩
  exact isSupFamily_iff_isLUB_range.trans (by rw [hr])
/-- Completeness of a poset `X` with respect to all `t`-valued subsets `S : Powerset.{t, u} X`. -/
def HasAllSubsetSups.{t, u} (X : Type u) [PartialOrder X] : Prop :=
  ∀ S : Powerset.{t, u} X, ∃ s : X, IsSupSubset S s
theorem isSupSubset_top_iff_forall_le.{t, u} {X : Type u} [Preorder X] {s : X} :
    IsSupSubset (⊤ : Powerset.{t, u} X) s ↔ ∀ x : X, x ≤ s :=
  ⟨fun hs x ↦ hs.1 ⟨x, ULift.up ⟨Omega.hold_top.{t}⟩⟩,
   fun h ↦ ⟨fun w ↦ h w.1, fun _ hy ↦ hy ⟨s, ULift.up ⟨Omega.hold_top.{t}⟩⟩⟩⟩
/-- Completeness of `Lifting.{v, u} P_U` for all `t`-valued subsets implies `Small.{v} P_U`. -/
theorem all_T_subsets_resizing.{t, v, u} {P_U : Type u} [Subsingleton P_U]
    (h : HasAllSubsetSups.{t} (Lifting.{v, u} P_U)) : Small.{v} P_U :=
  let ⟨s, hs⟩ := h ⊤; maximal_iff_resize.mp ⟨s, fun l _ ↦ isSupSubset_top_iff_forall_le.mp hs l⟩
/-! ## `v`-small and `v`-covered subsets and resizing / replacement criteria -/
/-- A `t`-valued subset `S` of `X` is `v`-small if `SubsetTotalSpace S` is `v`-small. -/
def IsVSmallSubset.{v, t, u} {X : Type u} (S : Powerset.{t, u} X) : Prop :=
  Small.{v} (SubsetTotalSpace S)
/-- Bundled `v`-small `t`-valued subset of `X` equipped with `SmallTypeData`. -/
structure VSmallSubsetData.{v, t, u} (X : Type u) : Type (max u (t + 1) (v + 1)) where
  /-- Underlying `t`-valued subset `S : Powerset.{t, u} X`. -/
  subset : Powerset.{t, u} X
  /-- Specified `v`-smallness witness for `SubsetTotalSpace subset`. -/
  smallData : SmallTypeData.{v, max u t} (SubsetTotalSpace subset)
/-- A `t`-valued subset `S` is `v`-covered if there is a surjection `I ↠ SubsetTotalSpace S`. -/
def IsVCoveredSubset.{v, t, u} {X : Type u} (S : Powerset.{t, u} X) : Prop :=
  ∃ (I : Type v) (e : I → SubsetTotalSpace S), IsSurjection e
/-- Bundled `v`-covered `t`-valued subset of `X` with index type `idx` and surjection `cover`. -/
structure VCoveredSubsetData.{v, t, u} (X : Type u) : Type (max u (t + 1) (v + 1)) where
  /-- Underlying `t`-valued subset `S : Powerset.{t, u} X`. -/
  subset : Powerset.{t, u} X
  /-- Covering index type `I : Type v`. -/
  idx : Type v
  /-- Covering surjection `idx ↠ SubsetTotalSpace subset`. -/
  cover : SurjectionType idx (SubsetTotalSpace subset)
theorem IsVSmallSubset.isVCoveredSubset.{v, t, u} {X : Type u} {S : Powerset.{t, u} X}
    (hS : IsVSmallSubset.{v} S) : IsVCoveredSubset.{v} S :=
  let ⟨I, e⟩ := hS; ⟨I, e.some.symm, isSurjection_iff_surjective.mpr e.some.symm.surjective⟩
private def coveredResizingSubset.{u} (P : Omega.{u}) : Powerset.{u, u + 1} Omega.{u} :=
  fun Q ↦ Omega.ofSubsingleton (TruncOr (Q.El ≃ P.El) (Q.El ≃ (⊤ : Omega.{u}).El))
private theorem hold_coveredResizingSubset.{u} (P Q : Omega.{u}) :
    (coveredResizingSubset P Q).Hold ↔ Q = P ∨ Q = ⊤ := nonempty_truncOr_iff.trans <| or_congr
  ((omegaEqEquivElEquiv Q P).nonempty_congr.symm.trans nonempty_prop)
  ((omegaEqEquivElEquiv Q ⊤).nonempty_congr.symm.trans nonempty_prop)
private def coveredResizingCover.{v, u} (P : Omega.{u}) :
    TwoType.{v} → SubsetTotalSpace (coveredResizingSubset P)
  | .inl _ => ⟨P, ULift.up ⟨⟨Trunc.mk (.inl (.refl P.El))⟩⟩⟩
  | .inr _ => ⟨⊤, ULift.up ⟨⟨Trunc.mk (.inr (.refl _))⟩⟩⟩
private theorem hold_iff_subsingleton_coveredResizingSubset.{u} (P : Omega.{u}) :
    P.Hold ↔ Subsingleton (SubsetTotalSpace (coveredResizingSubset P)) :=
  ⟨fun hP ↦ ⟨fun ⟨Q₁, h₁⟩ ⟨Q₂, h₂⟩ ↦ SubsetTotalSpace.ext <| by
      rcases (hold_coveredResizingSubset P Q₁).mp h₁.down.down with h₁' | h₁' <;>
        rcases (hold_coveredResizingSubset P Q₂).mp h₂.down.down with h₂' | h₂' <;>
        simp [h₁', h₂', Omega.ext ⟨fun _ ↦ Omega.hold_top, fun _ ↦ hP⟩]⟩, fun hsub ↦
    have heq : P = ⊤ := congrArg Sigma.fst
      (hsub.elim (coveredResizingCover.{0, u} P twoZero) (coveredResizingCover.{0, u} P twoOne))
    heq.symm ▸ Omega.hold_top.{u}⟩
/-- If every `v`-covered element of `Powerset.{u} Omega.{u}` is `v`-small, then resizing holds. -/
theorem covered_small_resizing.{u, v}
    (h : ∀ S : Powerset.{u, u + 1} Omega.{u}, IsVCoveredSubset.{v} S → IsVSmallSubset.{v} S) :
    PropositionalResizing.{u, v} := fun P hP ↦ by
  let PΩ : Omega.{u} := Omega.ofSubsingleton P
  have hsurj : IsSurjection (coveredResizingCover.{v, u} PΩ) := isSurjection_iff_surjective.mpr
    fun ⟨Q, hQ⟩ ↦ match (hold_coveredResizingSubset PΩ Q).mp hQ.down.down with
      | .inl h₁ => ⟨twoZero, SubsetTotalSpace.ext h₁.symm⟩
      | .inr h₂ => ⟨twoOne, SubsetTotalSpace.ext h₂.symm⟩
  obtain ⟨Y, eY⟩ := nonempty_smallTypeData_iff_small.mpr (h _ ⟨TwoType.{v}, _, hsurj⟩)
  have hiff : Nonempty (IsSubsingletonData Y) ↔ Nonempty P :=
    ⟨fun ⟨d⟩ ↦ (hold_iff_subsingleton_coveredResizingSubset PΩ).mpr
       ⟨fun w₁ w₂ ↦ eY.symm.injective (d (eY.symm w₁) (eY.symm w₂)).down⟩, fun hp ↦
     ⟨fun a b ↦ ⟨eY.injective (((hold_iff_subsingleton_coveredResizingSubset PΩ).mp hp).elim
       (eY a) (eY b))⟩⟩⟩
  refine nonempty_smallTypeData_iff_small.mp ⟨⟨IsSubsingletonData Y, ?_⟩⟩; by_cases hp : Nonempty P
  · exact ⟨fun _ ↦ Classical.choice hp, fun _ ↦ Classical.choice (hiff.mpr hp),
      fun _ ↦ Subsingleton.elim _ _, fun _ ↦ hP.elim _ _⟩
  · exact ⟨fun d ↦ (hp (hiff.mp ⟨d⟩)).elim, fun p ↦ (hp ⟨p⟩).elim,
      fun d ↦ (hp (hiff.mp ⟨d⟩)).elim, fun p ↦ (hp ⟨p⟩).elim⟩
section CoveredSetReplacement
universe v u w
private def localImageSubset {I : Type v} {X : Type u} (ls : LocallySmallData.{v, u} X)
    (f : I → X) : Powerset.{v, u} X := fun x ↦ Omega.ofSubsingleton (Trunc (Σ i, (ls (f i) x).1))
private noncomputable def mapImageEquivLocalImageSubset {I : Type v} {X : Type u} (hX : IsHSet X)
    (ls : LocallySmallData.{v, u} X) (f : I → X) :
    MapImage f ≃ SubsetTotalSpace (localImageSubset ls f) :=
  have hImg : IsHSet (MapImage f) := isHSet_of_isLeftCancellable
    (isEmbeddingMap_iff_injective.mp (isEmbeddingMap_mapImage_fst f)) hX
  let toS : MapImage f → SubsetTotalSpace (localImageSubset ls f) := fun ⟨x, t⟩ ↦
    ⟨x, ULift.up ⟨⟨truncRecSubsingleton (fun ⟨i, hi⟩ ↦ Trunc.mk ⟨i, (ls (f i) x).2.symm ⟨hi⟩⟩) t⟩⟩⟩
  let ofS : SubsetTotalSpace (localImageSubset ls f) → MapImage f := fun ⟨x, hx⟩ ↦
    ⟨x, Classical.choice <| Trunc.ind (β := fun _ ↦ Nonempty (Trunc (Fiber f x)))
      (fun ⟨i, q⟩ ↦ ⟨Trunc.mk ⟨i, ((ls (f i) x).2 q).down⟩⟩) (Classical.choice hx.down.down)⟩
  ⟨toS, ofS, fun w ↦ let _ : Subsingleton (PLift (ofS (toS w) = w)) := hImg (ofS (toS w)) w
    (truncRecSubsingleton (Q := PLift (ofS (toS w) = w)) (fun _ ↦ ⟨sigma_eq_iff_fst_eq.mpr rfl⟩)
      w.2).down, fun _ ↦ SubsetTotalSpace.ext rfl⟩
/-- On a locally `v`-small set `X`, `v`-covered `→` `v`-small on `Powerset.{v}` iff small images. -/
theorem covered_small_iff_small_mapImage {X : Type u} (hX : IsHSet X) [IsLocallySmallEq.{v, u} X] :
    (∀ S : Powerset.{v, u} X, IsVCoveredSubset.{v} S → IsVSmallSubset.{v} S) ↔
      ∀ (I : Type v) (f : I → X), Small.{v} (MapImage f) := by
  obtain ⟨ls⟩ := nonempty_locallySmallData_iff.mpr (inferInstance : IsLocallySmallEq.{v, u} X)
  refine ⟨fun hcov I f ↦ ?_, fun hrep S ⟨I, e, he⟩ ↦ ?_⟩
  · let eIm := mapImageEquivLocalImageSubset hX ls f
    refine (small_congr eIm.symm).mp (hcov _ ⟨I, fun i ↦ eIm (corestriction f i),
      isSurjection_iff_surjective.mpr fun w ↦ ?_⟩)
    obtain ⟨i, hi⟩ := isSurjection_iff_surjective.mp (isSurjection_corestriction f) (eIm.symm w)
    exact ⟨i, (congrArg eIm hi).trans (eIm.apply_symm_apply w)⟩
  · have hSS' : S = localImageSubset ls fun i ↦ (e i).1 := Powerset.ext fun x ↦
      ⟨fun hx ↦ let ⟨i, hi⟩ := isSurjection_iff_surjective.mp he ⟨x, ULift.up ⟨hx⟩⟩
        ⟨Trunc.mk ⟨i, (ls (e i).1 x).2.symm ⟨congrArg Sigma.fst hi⟩⟩⟩, fun ⟨t⟩ ↦ Trunc.ind
        (β := fun _ ↦ (S x).Hold) (fun ⟨i, q⟩ ↦ ((ls (e i).1 x).2 q).down ▸ (e i).2.down.down) t⟩
    exact hSS' ▸ (small_congr (mapImageEquivLocalImageSubset hX ls _)).mp (hrep I _)
private def mapImageDomEquiv {I₁ : Type*} {I₂ : Type*} {X : Type u} (e : I₁ ≃ I₂) (f : I₂ → X) :
    MapImage (f ∘ e) ≃ MapImage f :=
  ⟨fun ⟨x, t⟩ ↦ ⟨x, truncRecSubsingleton (fun ⟨i, hi⟩ ↦ Trunc.mk ⟨e i, hi⟩) t⟩,
   fun ⟨x, t⟩ ↦ ⟨x, truncRecSubsingleton (fun ⟨j, hj⟩ ↦ Trunc.mk ⟨e.symm j, by simp [hj]⟩) t⟩,
   fun _ ↦ sigma_eq_iff_fst_eq.mpr rfl, fun _ ↦ sigma_eq_iff_fst_eq.mpr rfl⟩
/-- Universe-general set-replacement characterization of `v`-covered `→` `v`-small on sets `X`. -/
theorem covered_small_iff_set_replacement {X : Type u} (hX : IsHSet X) [IsLocallySmallEq.{v, u} X] :
    (∀ S : Powerset.{v, u} X, IsVCoveredSubset.{v} S → IsVSmallSubset.{v} S) ↔
      ∀ (I : Type (max v w)) (f : I → X), Small.{v} I → Small.{v} (MapImage f) :=
  (covered_small_iff_small_mapImage hX).trans
    ⟨fun h _ f hI ↦ let ⟨I₀, eI⟩ := nonempty_smallTypeData_iff_small.mpr hI
       (small_congr (mapImageDomEquiv eI f)).mp (h I₀ (f ∘ eI)),
     fun h I f ↦ (small_congr (mapImageDomEquiv Equiv.ulift f)).mp
       (h (ULift.{w, v} I) (f ∘ Equiv.ulift) ⟨I, ⟨Equiv.ulift⟩⟩)⟩
end CoveredSetReplacement
/-! ## Equivalence between `v`-covered subsets and `v`-indexed families -/
section FamilySubsetEquiv
universe v t u
variable {X : Type u}
theorem vSmallSubset_pair_eq {I : Type v} {S S' : Powerset.{t, u} X} {e : I ≃ SubsetTotalSpace S}
    {e' : I ≃ SubsetTotalSpace S'} (hS : S = S') (he : ∀ i : I, (e i).1 = (e' i).1) :
    (⟨S, ⟨I, e⟩⟩ : VSmallSubsetData.{v, t, u} X) = ⟨S', ⟨I, e'⟩⟩ := by
  cases hS; exact congrArg (fun g : I ≃ SubsetTotalSpace S ↦ (⟨S, ⟨I, g⟩⟩ : VSmallSubsetData X))
    (Equiv.ext fun i ↦ SubsetTotalSpace.ext (he i))
/-- Equivalence between `v`-small `(max u v)`-valued subsets of `X` and `v`-indexed embeddings. -/
noncomputable def vSmallSubsetEquivEmbedding (X : Type u) :
    VSmallSubsetData.{v, max u v, u} X ≃ Σ I : Type v, EmbeddingType I X :=
  ⟨fun w ↦ ⟨w.smallData.1, ⟨fun i ↦ (w.smallData.2 i).1, isEmbeddingMap_iff_injective.mpr
      fun _ _ h ↦ w.smallData.2.injective (SubsetTotalSpace.ext h)⟩⟩, fun w ↦
    let S : Powerset.{max u v, u} X := fun x ↦ Omega.mkProp.{max u v} (Nonempty (Fiber w.2.1 x))
    let pick (x : X) (hx : (S x).El) : Fiber w.2.1 x := Classical.choice hx.down.down
    ⟨S, ⟨w.1, ⟨fun i ↦ ⟨w.2.1 i, ULift.up ⟨⟨⟨i, rfl⟩⟩⟩⟩, fun z ↦ (pick z.1 z.2).1,
      fun i ↦ congrArg Subtype.val ((w.2.2 (w.2.1 i)).elim
        (pick (w.2.1 i) (ULift.up ⟨⟨⟨i, rfl⟩⟩⟩)) ⟨i, rfl⟩),
      fun z ↦ SubsetTotalSpace.ext (pick z.1 z.2).2⟩⟩⟩,
   fun ⟨_, ⟨_, e⟩⟩ ↦ vSmallSubset_pair_eq (Powerset.ext fun x ↦
     ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2.down.down, fun hx ↦ ⟨e.symm ⟨x, ULift.up ⟨hx⟩⟩,
       congrArg Sigma.fst (e.apply_symm_apply ⟨x, ULift.up ⟨hx⟩⟩)⟩⟩) fun _ ↦ rfl,
   fun ⟨I, ⟨_, _⟩⟩ ↦
     congrArg (fun g : EmbeddingType I X ↦ (⟨I, g⟩ : Σ I, EmbeddingType I X)) (Subtype.ext rfl)⟩
theorem vCoveredSubset_pair_eq {I : Type v} {S S' : Powerset.{t, u} X}
    {e : SurjectionType I (SubsetTotalSpace S)} {e' : SurjectionType I (SubsetTotalSpace S')}
    (hS : S = S') (he : ∀ i : I, (e.1 i).1 = (e'.1 i).1) :
    (⟨S, I, e⟩ : VCoveredSubsetData.{v, t, u} X) = ⟨S', I, e'⟩ := by
  cases hS; exact congrArg (fun g ↦ (⟨S, I, g⟩ : VCoveredSubsetData.{v, t, u} X))
    (Subtype.ext (funext fun i ↦ SubsetTotalSpace.ext (he i)))
/-- Constructive equivalence between `v`-covered `(max u v)`-valued subsets and `v`-families. -/
def vCoveredSubsetEquivFamily (X : Type u) :
    VCoveredSubsetData.{v, max u v, u} X ≃ (Σ I : Type v, I → X) :=
  ⟨fun w ↦ ⟨w.idx, fun i ↦ (w.cover.1 i).1⟩, fun f ↦
    let S (x : X) := Omega.ofSubsingleton (Trunc (Σ i : f.1, ULift.{u, 0} (PLift (x = f.2 i))))
    let covFn (i : f.1) : SubsetTotalSpace S := ⟨f.2 i, .up ⟨⟨Trunc.mk ⟨i, .up ⟨rfl⟩⟩⟩⟩⟩
    ⟨S, f.1, ⟨covFn, fun ⟨x, hx⟩ ↦ Trunc.ind (β := fun _ ↦ Nonempty (Trunc (Fiber covFn ⟨x, hx⟩)))
      (fun ⟨i, hi⟩ ↦ ⟨Trunc.mk ⟨i, SubsetTotalSpace.ext hi.down.down.symm⟩⟩)
      (Classical.choice hx.down.down)⟩⟩,
   fun ⟨S, I, e⟩ ↦ vCoveredSubset_pair_eq (Powerset.ext fun x ↦
    ⟨fun ⟨t⟩ ↦ Trunc.ind (β := fun _ ↦ (S x).Hold)
      (fun ⟨i, hi⟩ ↦ hi.down.down ▸ (e.1 i).2.down.down) t, fun hx ↦ Trunc.ind
      (β := fun _ ↦ Nonempty (Trunc (Σ i : I, ULift.{u, 0} (PLift (x = (e.1 i).1)))))
      (fun ⟨i, hi⟩ ↦ ⟨Trunc.mk ⟨i, ULift.up ⟨(congrArg Sigma.fst hi).symm⟩⟩⟩)
      (Classical.choice (e.2 ⟨x, ULift.up ⟨hx⟩⟩))⟩) fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
/-- Completeness of `X` with respect to all `v`-covered `t`-valued subsets. -/
def HasVCoveredSubsetSups (X : Type u) [PartialOrder X] : Prop :=
  ∀ S : Powerset.{t, u} X, IsVCoveredSubset.{v} S → ∃ s : X, IsSupSubset S s
/-- Completeness of `X` with respect to all `v`-small `t`-valued subsets. -/
def HasVSmallSubsetSups (X : Type u) [PartialOrder X] : Prop :=
  ∀ S : Powerset.{t, u} X, IsVSmallSubset.{v} S → ∃ s : X, IsSupSubset S s
theorem isSupSubset_iff_isSupFamily_of_surjection [Preorder X] {S : Powerset.{t, u} X} {I : Type v}
    {e : I → SubsetTotalSpace S} (he : IsSurjection e) {s : X} :
    IsSupSubset S s ↔ IsSupFamily (fun i : I ↦ (e i).1) s := by
  have hub (y : X) : IsUpperBoundFamily (fun w : SubsetTotalSpace S ↦ w.1) y ↔
      IsUpperBoundFamily (fun i : I ↦ (e i).1) y :=
    ⟨fun hy i ↦ hy (e i), fun hy w ↦ Trunc.ind (β := fun _ ↦ w.1 ≤ y)
      (fun ⟨i, hi⟩ ↦ (congrArg Sigma.fst hi) ▸ (hy i : (e i).1 ≤ y)) (Classical.choice (he w))⟩
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨(hub s).mp h₁, fun y hy ↦ h₂ y ((hub y).mpr hy)⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨(hub s).mpr h₁, fun y hy ↦ h₂ y ((hub y).mp hy)⟩⟩
/-- `X : Type u` has suprema for all `v`-covered `(max u v)`-valued subsets iff `IsVSupLattice`. -/
theorem family_subset_sup_equiv (X : Type u) [PartialOrder X] :
    HasVCoveredSubsetSups.{v, max u v, u} X ↔ IsVSupLattice.{v, u} X :=
  ⟨fun h ↦ ⟨fun {I} α ↦ let w := (vCoveredSubsetEquivFamily.{v, u} X).symm ⟨I, α⟩
      let ⟨s, hs⟩ := h w.subset ⟨w.idx, w.cover.1, w.cover.2⟩
      ⟨s, (isSupSubset_iff_isSupFamily_of_surjection w.cover.2).mp hs⟩⟩,
   fun _ _ ⟨_, e, he⟩ ↦ let ⟨s, hs⟩ := IsVSupLattice.exists_sup (fun i ↦ (e i).1)
     ⟨s, (isSupSubset_iff_isSupFamily_of_surjection he).mpr hs⟩⟩
end FamilySubsetEquiv
/-! ## Impredicative comparison -/
section ImpredicativeComparison
universe t w u v
private def resizePowersetOfOmegaResizingZero {X : Type u} (r : OmegaResizingData.{t, 0})
    (S : Powerset.{t, u} X) : Powerset.{w, u} X :=
  fun x ↦ Omega.ofSubsingleton (ULift.{w, 0} (smallTypeData_el_of_omegaResizingData r (S x)).1)
private def subsetTotalSpaceResizeEquiv {X : Type u} (r : OmegaResizingData.{t, 0})
    (S : Powerset.{t, u} X) :
    SubsetTotalSpace (resizePowersetOfOmegaResizingZero.{t, w, u} r S) ≃ SubsetTotalSpace S :=
  Equiv.sigmaCongrRight fun x ↦ let q := smallTypeData_el_of_omegaResizingData r (S x)
    ⟨fun p ↦ ULift.up ⟨let ⟨u₀⟩ := p.down.down; (q.2 u₀.down).down.down⟩,
     fun y ↦ ULift.up ⟨⟨ULift.up (q.2.symm y)⟩⟩,
     fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
theorem isVSmallSubset_of_omegaResizing_zero {X : Type u} (hRes : OmegaResizing.{t, 0})
    (S : Powerset.{t, u} X) : IsVSmallSubset.{u} S :=
  let ⟨sΩ⟩ := nonempty_smallTypeData_iff_small.mpr hRes
  ⟨Σ x : X, ULift.{u, 0} (smallTypeData_el_of_omegaResizingData ⟨sΩ⟩ (S x)).1,
    ⟨Equiv.sigmaCongrRight fun x ↦
      (smallTypeData_el_of_omegaResizingData ⟨sΩ⟩ (S x)).2.symm.trans Equiv.ulift.symm⟩⟩
theorem hasVCoveredSubsetSups_of_omegaResizing_zero {X : Type u} [PartialOrder X]
    (hRes : OmegaResizing.{t, 0}) (hW : HasVCoveredSubsetSups.{v, w, u} X) :
    HasVCoveredSubsetSups.{v, t, u} X := fun S ⟨I, e, he⟩ ↦
  let ⟨sΩ⟩ := nonempty_smallTypeData_iff_small.mpr hRes
  let eqv := subsetTotalSpaceResizeEquiv.{t, w, u} ⟨sΩ⟩ S
  let cov' (i : I) : SubsetTotalSpace (resizePowersetOfOmegaResizingZero.{t, w, u} ⟨sΩ⟩ S) :=
    eqv.symm (e i)
  have he' : IsSurjection cov' := fun z ↦ Trunc.ind (β := fun _ ↦ Nonempty (Trunc (Fiber cov' z)))
    (fun ⟨i, hi⟩ ↦ ⟨Trunc.mk ⟨i, (congrArg eqv.symm hi).trans (eqv.symm_apply_apply z)⟩⟩)
    (Classical.choice (he (eqv z)))
  let ⟨s, hs⟩ := hW (resizePowersetOfOmegaResizingZero.{t, w, u} ⟨sΩ⟩ S) ⟨I, cov', he'⟩
  ⟨s, (isSupSubset_iff_isSupFamily_of_surjection he).mpr
    ((isSupSubset_iff_isSupFamily_of_surjection he').mp hs)⟩
/-- Impredicative equivalence of completeness for all `t`-subsets, `u`-covered `t`-subsets,
`u`-small `t`-subsets, and `u`-indexed families under `OmegaResizing` into `0` (without `em`). -/
theorem impred_comparison_tfae (X : Type u) [PartialOrder X] (hResT : OmegaResizing.{t, 0})
    (hResU : OmegaResizing.{u, 0}) :
    (HasAllSubsetSups.{t, u} X ↔ HasVCoveredSubsetSups.{u, t, u} X) ∧
    (HasVCoveredSubsetSups.{u, t, u} X ↔ HasVSmallSubsetSups.{u, t, u} X) ∧
    (HasVSmallSubsetSups.{u, t, u} X ↔ IsVSupLattice.{u, u} X) :=
  let h23 : HasVCoveredSubsetSups.{u, t, u} X → HasVSmallSubsetSups.{u, t, u} X :=
    fun h S hS ↦ h S hS.isVCoveredSubset
  let h31 : HasVSmallSubsetSups.{u, t, u} X → HasAllSubsetSups.{t, u} X :=
    fun h S ↦ h S (isVSmallSubset_of_omegaResizing_zero hResT S)
  let e23 : HasVCoveredSubsetSups.{u, t, u} X ↔ HasVSmallSubsetSups.{u, t, u} X :=
    ⟨h23, fun h S _ ↦ h31 h S⟩
  ⟨⟨fun h S _ ↦ h S, h31 ∘ h23⟩, e23, e23.symm.trans
    ⟨fun h ↦ (family_subset_sup_equiv.{u, u} X).mp
       (hasVCoveredSubsetSups_of_omegaResizing_zero hResU h), fun h ↦
     hasVCoveredSubsetSups_of_omegaResizing_zero hResT ((family_subset_sup_equiv.{u, u} X).mpr h)⟩⟩
/-- Same-universe specialization (`t = u`) of the impredicative comparison theorem. -/
theorem impred_comparison_same_univ (X : Type u) [PartialOrder X] (hRes : OmegaResizing.{u, 0}) :
    (HasAllSubsetSups.{u, u} X ↔ HasVCoveredSubsetSups.{u, u, u} X) ∧
    (HasVCoveredSubsetSups.{u, u, u} X ↔ HasVSmallSubsetSups.{u, u, u} X) ∧
    (HasVSmallSubsetSups.{u, u, u} X ↔ IsVSupLattice.{u, u} X) := impred_comparison_tfae X hRes hRes
/-- A `(max v u)`-sup-lattice on `X : Type (max v u)` is also a `v`-sup-lattice. -/
theorem isVSupLattice_max_left (X : Type (max v u)) [PartialOrder X]
    [IsVSupLattice.{max v u, max v u} X] : IsVSupLattice.{v, max v u} X :=
  ⟨fun {I} α ↦ let ⟨s, hs⟩ := IsVSupLattice.exists_sup (fun w : ULift.{u, v} I ↦ α w.down)
    ⟨s, ⟨fun i ↦ hs.1 (ULift.up i), fun y hy ↦ hs.2 y fun w ↦ hy w.down⟩⟩⟩
end ImpredicativeComparison
end Papers.arxiv_2301_12405
