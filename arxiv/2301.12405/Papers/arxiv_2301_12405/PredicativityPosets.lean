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

public import Papers.arxiv_2301_12405.LogicAndResizing
public import Papers.arxiv_2301_12405.QuotientsAndWTypes
public import Papers.arxiv_2301_12405.BasicDcpo
public import Papers.arxiv_2301_12405.Lifting

/-!
# Predicativity in Order Theory: Large Posets, Retracts, and Fixed Points

Chapter 6, Sections 6.1–6.2 and 6.3.1 (`mainmatter/predicativity-in-order-theory.tex`, lines 1–993)
of Tom de Jong, *Domain Theory in Constructive and Predicative Univalent Foundations*
(`arXiv:2301.12405v8`), formalized under standard Lean axioms.
Source discrepancies: None.
-/

@[expose] public section
namespace Papers.arxiv_2301_12405

/-! ## `δ_v`-complete posets, `v`-sup-lattices, and `v`-bounded-complete posets -/
section DeltaFamilyAPI
universe v u
/-- Two-valued family `1 + P → X` sending the left summand to `x` and the right summand to `y`. -/
def deltaFamily {X : Type u} (x y : X) (P : Type v) : PUnit.{v + 1} ⊕ P → X :=
  Sum.elim (fun _ ↦ x) (fun _ ↦ y)
@[simp] theorem deltaFamily_inl {X : Type u} (x y : X) (P : Type v) (u₀ : PUnit.{v + 1}) :
    deltaFamily x y P (Sum.inl u₀) = x := rfl
@[simp] theorem deltaFamily_inr {X : Type u} (x y : X) (P : Type v) (p : P) :
    deltaFamily x y P (Sum.inr p) = y := rfl
/-- Whenever `x ≤ y`, the family `deltaFamily x y P` is directed. -/
theorem deltaFamily_isDirectedFamily {X : Type u} [Preorder X] {x y : X} (hxy : x ≤ y)
    (P : Type v) : IsDirectedFamily (deltaFamily x y P) := ⟨⟨.inl PUnit.unit⟩, fun
  | .inl _, .inl _ => ⟨.inl PUnit.unit, le_rfl, le_rfl⟩ | .inl _, .inr p => ⟨.inr p, hxy, le_rfl⟩
  | .inr p, .inl _ => ⟨.inr p, le_rfl, hxy⟩ | .inr p, .inr _ => ⟨.inr p, le_rfl, le_rfl⟩⟩
theorem isSupFamily_deltaFamily_of_inh {X : Type u} [Preorder X] {x y : X} (hxy : x ≤ y)
    {P : Type v} (p : P) : IsSupFamily (deltaFamily x y P) y :=
  ⟨fun | .inl _ => hxy | .inr _ => le_rfl, fun _ hz ↦ hz (.inr p)⟩
theorem isSupFamily_deltaFamily_of_not {X : Type u} [Preorder X] (x y : X) {P : Type v}
    (hnp : P → False) : IsSupFamily (deltaFamily x y P) x :=
  ⟨fun | .inl _ => le_rfl | .inr p => (hnp p).elim, fun _ hz ↦ hz (.inl PUnit.unit)⟩
end DeltaFamilyAPI
/-- Poset `X` is `δ_v`-complete if `deltaFamily x y P` has a supremum for subsingletons `P`. -/
@[univ_out_params u] class IsDeltaComplete.{v, u} (X : Type u) [PartialOrder X] : Prop where
  /-- Existence of suprema for all `deltaFamily x y P` with `x ≤ y` and `Subsingleton P`. -/
  exists_sup_delta {x y : X} : x ≤ y → ∀ (P : Type v) [Subsingleton P],
    ∃ s : X, IsSupFamily (deltaFamily x y P) s
/-- Constructive data-level witness of `δ_v`-completeness of a poset `X`. -/
structure DeltaCompleteData.{v, u} (X : Type u) [PartialOrder X] : Type (max (v + 1) u) where
  /-- Chosen supremum with proof for `deltaFamily x y P` whenever `x ≤ y`. -/
  supDelta {x y : X} : x ≤ y → ∀ (P : Type v) [Subsingleton P],
    { s : X // IsSupFamily (deltaFamily x y P) s }
instance instSubsingletonDeltaCompleteData.{v, u} (X : Type u) [PartialOrder X] :
    Subsingleton (DeltaCompleteData.{v, u} X) := ⟨fun ⟨_⟩ ⟨_⟩ ↦ congrArg DeltaCompleteData.mk <|
  funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _⟩
theorem nonempty_deltaCompleteData_iff.{v, u} {X : Type u} [PartialOrder X] :
    Nonempty (DeltaCompleteData.{v, u} X) ↔ IsDeltaComplete.{v, u} X :=
  ⟨fun ⟨d⟩ ↦ ⟨fun hxy P ↦ ⟨(d.supDelta hxy P).1, (d.supDelta hxy P).2⟩⟩,
   fun ⟨h⟩ ↦ ⟨⟨fun hxy P ↦ Classical.indefiniteDescription _ (h hxy P)⟩⟩⟩
section DeltaSupAPI
universe v u
variable {X : Type u} [PartialOrder X] [IsDeltaComplete.{v} X]
/-- Chosen supremum `⋁ δ_{x,y,P}` in a `δ_v`-complete poset (defaulting to `x` if `¬ (x ≤ y)`). -/
noncomputable def deltaSup (x y : X) (P : Type v) [Subsingleton P] : X := by
  classical exact if h : x ≤ y then (IsDeltaComplete.exists_sup_delta h P).choose else x
theorem isSupFamily_deltaSup {x y : X} (hxy : x ≤ y) (P : Type v) [Subsingleton P] :
    IsSupFamily (deltaFamily x y P) (deltaSup x y P) := by
  classical unfold deltaSup; split
  exacts [(IsDeltaComplete.exists_sup_delta hxy P).choose_spec, absurd hxy ‹_›]
theorem left_le_deltaSup {x y : X} (hxy : x ≤ y) (P : Type v) [Subsingleton P] :
    x ≤ deltaSup x y P := (isSupFamily_deltaSup hxy P).1 (.inl PUnit.unit)
theorem right_le_deltaSup {x y : X} (hxy : x ≤ y) {P : Type v} [Subsingleton P] (p : P) :
    y ≤ deltaSup x y P := (isSupFamily_deltaSup hxy P).1 (.inr p)
theorem deltaSup_le {x y w : X} (hxy : x ≤ y) {P : Type v} [Subsingleton P] (hx : x ≤ w)
    (hy : P → y ≤ w) : deltaSup x y P ≤ w :=
  (isSupFamily_deltaSup hxy P).2 w fun | .inl _ => hx | .inr p => hy p
theorem deltaSup_eq_right_of_inh {x y : X} (hxy : x ≤ y) {P : Type v} [Subsingleton P] (p : P) :
    deltaSup x y P = y := (isSupFamily_deltaSup hxy P).unique (isSupFamily_deltaFamily_of_inh hxy p)
theorem deltaSup_eq_left_of_not {x y : X} (hxy : x ≤ y) {P : Type v} [Subsingleton P]
    (hnp : P → False) : deltaSup x y P = x :=
  (isSupFamily_deltaSup hxy P).unique (isSupFamily_deltaFamily_of_not x y hnp)
theorem deltaSup_mono_left {x y z : X} (hxy : x ≤ y) (hyz : y ≤ z) (P : Type v) [Subsingleton P] :
    deltaSup x z P ≤ deltaSup y z P :=
  deltaSup_le (hxy.trans hyz) (hxy.trans (left_le_deltaSup hyz P)) (right_le_deltaSup hyz)
end DeltaSupAPI
/-- Under `ExcludedMiddleType.{v}`, every poset admits `DeltaCompleteData.{v, u}` without choice. -/
def deltaCompleteData_of_excludedMiddleType.{v, u} {X : Type u} [PartialOrder X]
    (em : ExcludedMiddleType.{v}) : DeltaCompleteData.{v, u} X where
  supDelta {x y} hxy P _ := match em (Omega.ofSubsingleton P) with
    | .inl q => ⟨y, ⟨fun | .inl _ => hxy | .inr _ => le_rfl,
        fun _ hz ↦ let ⟨p⟩ := q.down.down; hz (.inr p)⟩⟩
    | .inr np => ⟨x, isSupFamily_deltaFamily_of_not x y fun p ↦ PEmpty.elim (np ⟨⟨⟨p⟩⟩⟩)⟩
/-- A poset `X` is a `v`-sup-lattice if every `Type v`-indexed family in `X` has a supremum. -/
@[univ_out_params u] class IsVSupLattice.{v, u} (X : Type u) [PartialOrder X] : Prop where
  /-- Existence of suprema for all `Type v`-indexed families in `X`. -/
  exists_sup : ∀ {I : Type v} (α : I → X), ∃ s : X, IsSupFamily α s
section VSupAPI
universe v u
variable {X : Type u} [PartialOrder X] [IsVSupLattice.{v} X] {I : Type v}
/-- Chosen supremum `⋁ α` of an arbitrary `Type v`-indexed family in a `v`-sup-lattice `X`. -/
noncomputable def vSup (α : I → X) : X := (IsVSupLattice.exists_sup α).choose
theorem isSupFamily_vSup (α : I → X) : IsSupFamily α (vSup α) :=
  (IsVSupLattice.exists_sup α).choose_spec
theorem le_vSup (α : I → X) (i : I) : α i ≤ vSup α := (isSupFamily_vSup α).1 i
theorem vSup_le (α : I → X) {y : X} (h : ∀ i, α i ≤ y) : vSup α ≤ y := (isSupFamily_vSup α).2 y h
@[simp] theorem vSup_le_iff (α : I → X) {y : X} : vSup α ≤ y ↔ ∀ i : I, α i ≤ y :=
  ⟨fun h i ↦ (le_vSup α i).trans h, vSup_le α⟩
theorem IsSupFamily.vSup_eq {α : I → X} {x : X} (hx : IsSupFamily α x) : vSup α = x :=
  (isSupFamily_vSup α).unique hx
end VSupAPI
/-- A family `α : I → X` is bounded above if it admits some upper bound in `X`. -/
def IsBoundedFamily.{v, u} {I : Type v} {X : Type u} [Preorder X] (α : I → X) : Prop :=
  ∃ b : X, IsUpperBoundFamily α b
theorem deltaFamily_isBoundedFamily.{v, u} {X : Type u} [Preorder X] {x y : X} (hxy : x ≤ y)
    (P : Type v) : IsBoundedFamily (deltaFamily x y P) :=
  ⟨y, fun | .inl _ => hxy | .inr _ => le_rfl⟩
/-- A poset `X` is `v`-bounded complete if every bounded `Type v`-family has a supremum. -/
@[univ_out_params u] class IsVBoundedComplete.{v, u} (X : Type u) [PartialOrder X] : Prop where
  /-- Existence of suprema for all bounded `Type v`-indexed families in `X`. -/
  exists_sup_of_bounded : ∀ {I : Type v} (α : I → X), IsBoundedFamily α → ∃ s : X, IsSupFamily α s
instance instIsVBoundedCompleteOfIsVSupLattice.{v, u} {X : Type u} [PartialOrder X]
    [IsVSupLattice.{v} X] : IsVBoundedComplete.{v, u} X := ⟨fun α _ ↦ IsVSupLattice.exists_sup α⟩
theorem IsVSupLattice.toIsVdcpo.{v, u} (X : Type u) [PartialOrder X] [IsVSupLattice.{v} X] :
    IsVdcpo.{v, u} X := ⟨fun α _ ↦ IsVSupLattice.exists_sup α⟩
instance instIsDeltaCompleteOfIsVBoundedComplete.{v, u} {X : Type u} [PartialOrder X]
    [IsVBoundedComplete.{v} X] : IsDeltaComplete.{v, u} X :=
  ⟨fun hxy P ↦ IsVBoundedComplete.exists_sup_of_bounded _ (deltaFamily_isBoundedFamily hxy P)⟩
/-- Constructive `DeltaCompleteData` induced by `VdcpoData`. -/
def DeltaCompleteData.ofVdcpoData.{v, u} {X : Type u} [PartialOrder X] (d : VdcpoData.{v, u} X) :
    DeltaCompleteData.{v, u} X :=
  ⟨fun h P ↦ d (deltaFamily _ _ P) (deltaFamily_isDirectedFamily h P)⟩
instance instIsDeltaCompleteOfIsVdcpo.{v, u} {X : Type u} [PartialOrder X] [IsVdcpo.{v} X] :
    IsDeltaComplete.{v, u} X :=
  ⟨fun hxy P ↦ IsVdcpo.exists_sup_of_directed _ (deltaFamily_isDirectedFamily hxy P)⟩
instance instIsVSupLatticeOmega.{v} : IsVSupLattice.{v, v + 1} Omega.{v} :=
  ⟨fun α ↦ ⟨omegaSup α, isSupFamily_omegaSup α⟩⟩
instance instIsVSupLatticePowerset.{v, u} {Y : Type u} :
    IsVSupLattice.{v, max u (v + 1)} (Powerset.{v, u} Y) :=
  ⟨fun α ↦ ⟨powersetSup α, isSupFamily_powersetSup α⟩⟩
/-- Double-negation supremum `¬¬ ∃ i, α i` of a `Type v`-family in `OmegaNotNot.{v}`. -/
def omegaNotNotSup.{v} {I : Type v} (α : I → OmegaNotNot.{v}) : OmegaNotNot.{v} :=
  OmegaNotNot.mkOfNotNot ⟨¬¬ ∃ i : I, (α i).Hold⟩ fun hnn h ↦ hnn fun h' ↦ h' h
theorem isSupFamily_omegaNotNotSup.{v} {I : Type v} (α : I → OmegaNotNot.{v}) :
    IsSupFamily α (omegaNotNotSup α) := ⟨fun i hi hn ↦ hn ⟨i, hi⟩, fun Q hQ hnn ↦
  (Q.elim fun nQ ↦ False.elim (hnn fun ⟨i, hi⟩ ↦ PEmpty.elim (nQ ⟨⟨hQ i hi⟩⟩))).down.down⟩
instance instIsVSupLatticeOmegaNotNot.{v} : IsVSupLattice.{v, v + 1} OmegaNotNot.{v} :=
  ⟨fun α ↦ ⟨omegaNotNotSup α, isSupFamily_omegaNotNotSup α⟩⟩
instance instIsVdcpoOmegaNotNot.{v} : IsVdcpo.{v, v + 1} OmegaNotNot.{v} :=
  IsVSupLattice.toIsVdcpo OmegaNotNot.{v}
/-- Explicit `Type v` local-smallness witness `(P.El → Q.El) ≃ PLift (P ≤ Q)` on `OmegaNotNot`. -/
def locallySmallOrderData_omegaNotNot.{v} : LocallySmallOrderData.{v, v + 1} OmegaNotNot.{v} :=
  fun P Q ↦ ⟨P.El → Q.El, ⟨fun f ↦ ⟨fun hP ↦ (f (ULift.up ⟨hP⟩)).down.down⟩,
    fun h p ↦ ULift.up ⟨h.down p.down.down⟩, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩⟩
theorem isLocallySmallOrder_omegaNotNot.{v} : IsLocallySmallOrder.{v, v + 1} OmegaNotNot.{v} :=
  (nonempty_locallySmallOrderData_iff OmegaNotNot.{v}).mp ⟨locallySmallOrderData_omegaNotNot⟩

/-! ## Nontrivial and positive posets -/
/-- Specified witness that a poset `X` is nontrivial: `botPt ≤ topPt` and `botPt ≠ topPt`. -/
structure NontrivialPosetData.{u} (X : Type u) [PartialOrder X] : Type u where
  /-- Lower distinguished point `x`. -/
  botPt : X
  /-- Upper distinguished point `y`. -/
  topPt : X
  /-- Order inequality `botPt ≤ topPt`. -/
  le_pts : botPt ≤ topPt
  /-- Strict distinctness `botPt ≠ topPt`. -/
  ne_pts : botPt ≠ topPt
/-- Canonical nontriviality witness `(⊥, ⊤)` for `OmegaNotNot.{v}`. -/
def nontrivialPosetData_omegaNotNot.{v} : NontrivialPosetData OmegaNotNot.{v} :=
  ⟨⊥, ⊤, bot_le, OmegaNotNot.bot_ne_top⟩
/-- If `x ≤ y`, `x ≠ y`, `s` is the supremum of `deltaFamily x y P`, and `x = s`, then `¬ P`. -/
def delta_sup_eq_left_not.{v, u} {X : Type u} [PartialOrder X] {x y s : X} (hxy : x ≤ y)
    (hne : x ≠ y) {P : Type v} (hs : IsSupFamily (deltaFamily x y P) s) (hxs : x = s) : TypeNot P :=
  fun p ↦ False.elim (hne (le_antisymm hxy (hxs ▸ hs.1 (.inr p))))
/-- If `x ≤ y`, `x ≠ y`, `s` is the supremum of `deltaFamily x y P`, and `y = s`, then `¬¬ P`. -/
def delta_sup_eq_right_not_not.{v, u} {X : Type u} [PartialOrder X] {x y s : X} (hxy : x ≤ y)
    (hne : x ≠ y) {P : Type v} (hs : IsSupFamily (deltaFamily x y P) s) (hys : y = s) :
    IsNonemptyType P := fun np ↦ False.elim <| hne <| le_antisymm hxy <|
  hys.symm ▸ hs.2 x fun | .inl _ => le_rfl | .inr p => PEmpty.elim (np p)
/-- Propositional wrapper for both clauses `(i)` and `(ii)` on `NontrivialPosetData X`. -/
theorem delta_sup_weak_em.{v, u} {X : Type u} [PartialOrder X] (nt : NontrivialPosetData X)
    {P : Type v} {s : X} (hs : IsSupFamily (deltaFamily nt.botPt nt.topPt P) s) :
    (nt.botPt = s → ¬ Nonempty P) ∧ (nt.topPt = s → ¬¬ Nonempty P) :=
  ⟨fun h ⟨p⟩ ↦ PEmpty.elim (delta_sup_eq_left_not nt.le_pts nt.ne_pts hs h p), fun h hnp ↦
    PEmpty.elim (delta_sup_eq_right_not_not nt.le_pts nt.ne_pts hs h fun p ↦ (hnp ⟨p⟩).elim)⟩
/-- Constructive derivation of `WeakExcludedMiddleType.{v}` from `DeltaCompleteData.{v, 0} Bool`. -/
def weakExcludedMiddleType_of_deltaCompleteData_bool.{v} (d : DeltaCompleteData.{v, 0} Bool) :
    WeakExcludedMiddleType.{v} := fun P ↦ match hs : (d.supDelta (by decide) P.El).1 with
  | false => .inr (delta_sup_eq_left_not (by decide) Bool.false_ne_true (d.supDelta _ _).2 hs.symm)
  | true => .inl (delta_sup_eq_right_not_not (by decide) Bool.false_ne_true
      (d.supDelta _ _).2 hs.symm)
/-- Propositional form: if `Bool` is `δ_v`-complete, then weak excluded middle holds in `v`. -/
theorem nonempty_weakExcludedMiddle_of_isDeltaComplete_bool.{v} (h : IsDeltaComplete.{v, 0} Bool) :
    Nonempty WeakExcludedMiddleType.{v} :=
  ⟨weakExcludedMiddleType_of_deltaCompleteData_bool
    (Classical.choice (nonempty_deltaCompleteData_iff.mpr h))⟩
/-- Constructive `ExcludedMiddleType.{v}` from `R = omegaSup (deltaFamily Q R P) → P` on `Omega`. -/
def excludedMiddleType_of_omega_delta_sup.{v}
    (h : ∀ (Q R : Omega.{v}), Q ≤ R → Q ≠ R → ∀ (P : Type v) [Subsingleton P],
      R = omegaSup (deltaFamily Q R P) → P) : ExcludedMiddleType.{v} := fun P₀ ↦
  emSubsingletonEquivDNE.symm (fun P _ nnP ↦
    let R := Omega.ofSubsingleton P
    h ⊥ R bot_le (fun heq ↦ PEmpty.elim (nnP fun p ↦ False.elim (Omega.not_hold_bot
      (heq ▸ (⟨p⟩ : R.Hold))))) P (Omega.ext
        ⟨fun ⟨p⟩ ↦ ⟨.inr p, ⟨p⟩⟩, fun | ⟨.inl _, hb⟩ => False.elim hb | ⟨.inr _, hr⟩ => hr⟩)) P₀.El
/-- Propositional form: the strengthened `δ`-sup condition on `Omega.{v}` implies `EM` in `v`. -/
theorem excludedMiddlePropIn_of_omega_delta_sup.{v}
    (h : ∀ (Q R : Omega.{v}), Q ≤ R → Q ≠ R → ∀ P : Omega.{v},
      R = omegaSup (deltaFamily Q R P.El) → P.Hold) : ExcludedMiddlePropIn.{v} :=
  excludedMiddle_tfae_1_to_6.{v, 0}.2.2.2.2.2.2 fun X ⟨nnX⟩ ↦
    let P := Omega.ofSubsingleton (Trunc X)
    h ⊥ P bot_le (fun e ↦ PEmpty.elim (nnX fun x ↦ False.elim (Omega.not_hold_bot
      (e ▸ (⟨Trunc.mk x⟩ : P.Hold))))) P (Omega.ext
        ⟨fun hp ↦ ⟨.inr ⟨⟨hp⟩⟩, hp⟩, fun | ⟨.inl _, hb⟩ => False.elim hb | ⟨.inr _, hp⟩ => hp⟩)
/-- Constructive strictly-below relation `x ⊏ y` on a `δ_v`-complete poset `X`. -/
def StrictlyBelow.{v, u} {X : Type u} [PartialOrder X] [IsDeltaComplete.{v} X] (x y : X) : Prop :=
  x ≤ y ∧ ∀ ⦃z : X⦄, y ≤ z → ∀ (P : Omega.{v}), z ≤ deltaSup x z P.El → P.Hold
theorem strictlyBelow_iff_eq.{v, u} {X : Type u} [PartialOrder X] [IsDeltaComplete.{v} X]
    {x y : X} : StrictlyBelow.{v} x y ↔
      x ≤ y ∧ ∀ ⦃z : X⦄, y ≤ z → ∀ (P : Omega.{v}), z = deltaSup x z P.El → P.Hold :=
  ⟨fun ⟨hxy, h⟩ ↦ ⟨hxy, fun _ hyz P heq ↦ h hyz P heq.le⟩, fun ⟨hxy, h⟩ ↦ ⟨hxy, fun _ hyz P hle ↦
    h hyz P (le_antisymm hle (deltaSup_le (hxy.trans hyz) (hxy.trans hyz) fun _ ↦ le_rfl))⟩⟩
/-- Constructive `Type`-level witness of `x ⊏ y` relative to `d : DeltaCompleteData.{v, u} X`. -/
structure StrictlyBelowData.{v, u} {X : Type u} [PartialOrder X]
    (d : DeltaCompleteData.{v, u} X) (x y : X) : Type (max (v + 1) u) where
  /-- Underlying order inequality `x ≤ y`. -/
  le_pts : x ≤ y
  /-- Constructive extraction of `P.El` whenever `z ≤ (d.supDelta _ P.El).1` for `z ≥ y`. -/
  witness : ∀ ⦃z : X⦄ (hyz : y ≤ z) (P : Omega.{v}),
    z ≤ (d.supDelta (le_pts.trans hyz) P.El).1 → P.El
instance instSubsingletonStrictlyBelowData.{v, u} {X : Type u} [PartialOrder X]
    (d : DeltaCompleteData.{v, u} X) (x y : X) : Subsingleton (StrictlyBelowData d x y) :=
  ⟨fun ⟨h₁, _⟩ ⟨h₂, _⟩ ↦ by
    cases Subsingleton.elim h₁ h₂; congr 1
    exact funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _⟩
theorem nonempty_strictlyBelowData_iff.{v, u} {X : Type u} [PartialOrder X] [IsDeltaComplete.{v} X]
    (d : DeltaCompleteData.{v, u} X) {x y : X} :
    Nonempty (StrictlyBelowData d x y) ↔ StrictlyBelow.{v} x y :=
  ⟨fun ⟨s⟩ ↦ ⟨s.le_pts, fun _ hyz P hle ↦ (s.witness hyz P (((d.supDelta _ P.El).2.unique
     (isSupFamily_deltaSup (s.le_pts.trans hyz) P.El)).symm ▸ hle)).down.down⟩,
   fun ⟨hxy, h⟩ ↦ ⟨⟨hxy, fun _ hyz P hle ↦ ULift.up ⟨h hyz P (((d.supDelta _ P.El).2.unique
     (isSupFamily_deltaSup (hxy.trans hyz) P.El)) ▸ hle)⟩⟩⟩⟩
theorem le_and_ne_omega_iff.{v} (Q P : Omega.{v}) : (Q ≤ P ∧ Q ≠ P) ↔ ¬ Q.Hold ∧ ¬¬ P.Hold :=
  ⟨fun ⟨hle, hne⟩ ↦ ⟨fun hQ ↦ hne (Omega.ext ⟨fun _ ↦ hle hQ, fun _ ↦ hQ⟩),
     fun hnP ↦ hne (Omega.ext ⟨fun hQ ↦ (hnP (hle hQ)).elim, fun hP ↦ (hnP hP).elim⟩)⟩,
   fun ⟨hnQ, hnnP⟩ ↦ ⟨fun hQ ↦ (hnQ hQ).elim, fun heq ↦ hnnP fun hP ↦ hnQ (heq.symm ▸ hP)⟩⟩
/-- Characterization of `StrictlyBelow.{v}` in `Omega.{v}`: `Q ⊏ P ↔ ¬ Q.Hold ∧ P.Hold`. -/
theorem strictlyBelow_omega_iff.{v} (Q P : Omega.{v}) :
    StrictlyBelow.{v} Q P ↔ ¬ Q.Hold ∧ P.Hold := by
  refine ⟨fun ⟨hle, hs⟩ ↦ ⟨fun hQ ↦ Omega.not_hold_bot (hs le_top ⊥ fun _ ↦
      left_le_deltaSup (le_top : Q ≤ ⊤) (⊥ : Omega.{v}).El hQ),
    hs le_rfl P fun hP ↦ right_le_deltaSup hle (ULift.up ⟨hP⟩) hP⟩,
    fun ⟨hnQ, hP⟩ ↦ ⟨fun hQ ↦ (hnQ hQ).elim, fun z hyz R hle ↦ ?_⟩⟩
  obtain ⟨_ | r, hi⟩ : (omegaSup (deltaFamily Q z R.El)).Hold :=
    (((isSupFamily_deltaSup (fun hQ ↦ (hnQ hQ).elim : Q ≤ z) R.El).unique
      (isSupFamily_omegaSup _)) ▸ hle) (hyz hP)
  exacts [(hnQ hi).elim, r.down.down]
@[simp] theorem strictlyBelow_bot_omega_iff.{v} (P : Omega.{v}) :
    StrictlyBelow.{v} (⊥ : Omega.{v}) P ↔ P.Hold := by simp [strictlyBelow_omega_iff]
/-- Characterization of `A ⊏ B` in `Powerset.{v, u} Y` when `A` is decidable (generalizing
§6.2.2's `Y : Type v` to `Y : Type u` via `Omega.{v}` wrapping `Prop`). -/
theorem strictlyBelow_powerset_iff.{v, u} {Y : Type u} {A B : Powerset.{v, u} Y}
    (hdec : ∀ y : Y, DecidableType (A y).El) :
    StrictlyBelow.{v} A B ↔ A ≤ B ∧ ∃ x : Y, (B x).Hold ∧ ¬ (A x).Hold := by
  refine ⟨fun ⟨hAB, hs⟩ ↦ ⟨hAB, ?_⟩, fun ⟨hAB, x, hBx, hnAx⟩ ↦ ⟨hAB, fun C hBC P hle ↦ ?_⟩⟩
  · let P : Omega.{v} := ⟨∃ x : Y, (B x).Hold ∧ ¬ (A x).Hold⟩
    refine hs le_rfl P fun x hBx ↦ ?_
    rw [(isSupFamily_deltaSup hAB P.El).unique (isSupFamily_powersetSup _)]
    rcases hdec x with hAx | hnAx
    exacts [⟨.inl PUnit.unit, hAx.down.down⟩,
      ⟨.inr (ULift.up ⟨⟨x, hBx, fun h ↦ PEmpty.elim (hnAx (ULift.up ⟨h⟩))⟩⟩), hBx⟩]
  · obtain ⟨_ | p, hi⟩ : (powersetSup (deltaFamily A C P.El) x).Hold :=
      ((isSupFamily_deltaSup (hAB.trans hBC) P.El).unique (isSupFamily_powersetSup _)) ▸
        hle x (hBC x hBx)
    exacts [(hnAx hi).elim, p.down.down]
section StrictlyBelowProps
universe v u
variable {X : Type u} [PartialOrder X] [IsDeltaComplete.{v} X]
/-- `x ⊏ y` implies both `x ≤ y` and `x ≠ y` in any `δ_v`-complete poset. -/
theorem sbelow_below_neq {x y : X} (h : StrictlyBelow.{v} x y) : x ≤ y ∧ x ≠ y :=
  ⟨h.1, fun e ↦ Omega.not_hold_bot (h.2 le_rfl ⊥ (by
    rw [deltaSup_eq_left_of_not h.1 fun p ↦ p.down.down, e]))⟩
/-- Under `ExcludedMiddlePropIn.{v}`, `x ⊏ y` is equivalent to `x ≤ y ∧ x ≠ y`. -/
theorem strictlyBelow_iff_le_and_ne_of_em (hem : ExcludedMiddlePropIn.{v}) {x y : X} :
    StrictlyBelow.{v} x y ↔ x ≤ y ∧ x ≠ y :=
  ⟨sbelow_below_neq, fun ⟨hxy, hne⟩ ↦ ⟨hxy, fun z hyz P hle ↦ by
    obtain ⟨p | np⟩ := hem P.El inferInstance; · exact p.down.down
    rw [deltaSup_eq_left_of_not (hxy.trans hyz) fun p ↦ PEmpty.elim (np p)] at hle
    exact (hne (le_antisymm hxy (hyz.trans hle))).elim⟩⟩
/-- Left transitivity of `⊏` with `≤`: `x ≤ y → y ⊏ z → x ⊏ z`. -/
theorem sbelow_of_le_of_sbelow {x y z : X} (hxy : x ≤ y) (hyz : StrictlyBelow.{v} y z) :
    StrictlyBelow.{v} x z := ⟨hxy.trans hyz.1, fun _ hzw P hle ↦
  hyz.2 hzw P (hle.trans (deltaSup_mono_left hxy (hyz.1.trans hzw) P.El))⟩
/-- Right transitivity of `⊏` with `≤`: `x ⊏ y → y ≤ z → x ⊏ z`. -/
theorem sbelow_of_sbelow_of_le {x y z : X} (hxy : StrictlyBelow.{v} x y) (hyz : y ≤ z) :
    StrictlyBelow.{v} x z := ⟨hxy.1.trans hyz, fun _ hzw P hle ↦ hxy.2 (hyz.trans hzw) P hle⟩
end StrictlyBelowProps
/-- If `(Q ≤ P ∧ Q ≠ P) → Q ⊏ P` holds on `Omega.{v}`, then `ExcludedMiddlePropIn.{v}` holds. -/
theorem excludedMiddle_of_le_ne_imp_strictlyBelow.{v}
    (h : ∀ Q P : Omega.{v}, Q ≤ P → Q ≠ P → StrictlyBelow.{v} Q P) : ExcludedMiddlePropIn.{v} :=
  excludedMiddlePropIn_of_omega_delta_sup fun Q R hQR hne P hsup ↦ (h Q R hQR hne).2 le_rfl P
    (((isSupFamily_deltaSup hQR P.El).unique (isSupFamily_omegaSup _)) ▸ hsup.le)
/-- An element `y` of a `δ_v`-complete poset is positive if `∃ x, x ⊏ y`. -/
def IsPositiveElement.{v, u} {X : Type u} [PartialOrder X] [IsDeltaComplete.{v} X] (y : X) : Prop :=
  ∃ x : X, StrictlyBelow.{v} x y
/-- Specified witness that a `δ_v`-complete poset `X` is positive: `x, y : X` with `x ⊏ y`. -/
structure PositivePosetData.{v, u} (X : Type u) [PartialOrder X] [IsDeltaComplete.{v} X] :
    Type u where
  /-- Lower witness element `x`. -/
  x : X
  /-- Upper witness element `y`. -/
  y : X
  /-- Proof that `x` is strictly below `y`. -/
  sbelow : StrictlyBelow.{v} x y
/-- Every positive poset is nontrivial. -/
def PositivePosetData.toNontrivialPosetData.{v, u} {X : Type u} [PartialOrder X]
    [IsDeltaComplete.{v} X] (p : PositivePosetData.{v} X) : NontrivialPosetData X :=
  ⟨p.x, p.y, (sbelow_below_neq p.sbelow).1, (sbelow_below_neq p.sbelow).2⟩
/-- Three-way characterization of positive elements in a `v`-sup-lattice with least element `⊥`. -/
theorem positive_element_tfae.{v, u} {X : Type u} [PartialOrder X] [IsVSupLattice.{v} X]
    [OrderBot X] (y : X) :
    (StrictlyBelow.{v} (⊥ : X) y ↔ ∀ {I : Type v} (α : I → X), y ≤ vSup α → Nonempty I) ∧
    (StrictlyBelow.{v} (⊥ : X) y ↔ IsPositiveElement.{v} y) :=
  ⟨⟨fun hby I α hy ↦ nonempty_trunc_iff.mp <| (sbelow_of_sbelow_of_le hby hy).2 le_rfl
      (Omega.ofSubsingleton (Trunc I)) <| vSup_le α fun i ↦
        (le_vSup α i).trans (right_le_deltaSup bot_le (ULift.up ⟨⟨Trunc.mk i⟩⟩)),
    fun h ↦ ⟨bot_le, fun z hyz P hle ↦ nonempty_el_iff.mp (h (fun _ : P.El ↦ z) (hyz.trans
      (hle.trans (deltaSup_le bot_le bot_le fun p ↦ le_vSup (fun _ : P.El ↦ z) p))))⟩⟩,
   ⟨fun h ↦ ⟨⊥, h⟩, fun ⟨_, hx⟩ ↦ sbelow_of_le_of_sbelow bot_le hx⟩⟩
/-- Canonical positivity witness `(⊥, ⊤)` on `Omega.{v}`. -/
def positivePosetData_omega.{v} : PositivePosetData.{v} Omega.{v} :=
  ⟨⊥, ⊤, (strictlyBelow_bot_omega_iff ⊤).mpr Omega.hold_top⟩
theorem powerset_bot_ne_iff.{v, u} {Y : Type u} (A : Powerset.{v, u} Y) :
    ((⊥ : Powerset.{v, u} Y) ≤ A ∧ (⊥ : Powerset.{v, u} Y) ≠ A) ↔ ¬ IsEmpty (Σ x : Y, (A x).El) :=
  ⟨fun ⟨_, hne⟩ hem ↦ hne (Powerset.ext fun x ↦
     ⟨False.elim, fun hx ↦ hem.false ⟨x, ULift.up ⟨hx⟩⟩⟩),
   fun hne ↦ ⟨bot_le, fun e ↦ hne ⟨fun ⟨_, p⟩ ↦ by cases e; exact p.down.down⟩⟩⟩
theorem strictlyBelow_bot_powerset_iff.{v, u} {Y : Type u} (A : Powerset.{v, u} Y) :
    StrictlyBelow.{v} (⊥ : Powerset.{v, u} Y) A ↔ Nonempty (Σ x : Y, (A x).El) :=
  (@strictlyBelow_powerset_iff.{v, u} Y ⊥ A fun _ ↦ .inr fun p ↦ p.down.down.elim).trans
    ⟨fun ⟨_, x, hx, _⟩ ↦ ⟨⟨x, ULift.up ⟨hx⟩⟩⟩,
     fun ⟨⟨x, p⟩⟩ ↦ ⟨bot_le, x, p.down.down, not_hold_emptyPowerset x⟩⟩
/-- Canonical positivity witness `(⊥, ⊤)` on `Powerset.{v, u} Y` when `Y` is inhabited. -/
def positivePosetData_powerset.{v, u} {Y : Type u} (y₀ : Y) :
    PositivePosetData.{v} (Powerset.{v, u} Y) :=
  ⟨⊥, ⊤, ⟨bot_le, fun C hC P hle ↦ by
    obtain ⟨_ | p, hi⟩ : (powersetSup (deltaFamily (⊥ : Powerset.{v, u} Y) C P.El) y₀).Hold :=
      ((isSupFamily_deltaSup (bot_le : (⊥ : Powerset.{v, u} Y) ≤ C) P.El).unique
        (isSupFamily_powersetSup _)) ▸ hle y₀ (hC y₀ Omega.hold_top)
    exacts [False.elim (not_hold_emptyPowerset y₀ hi), p.down.down]⟩⟩
/-- If `x ≤ y`, `x ≠ y`, and `y` is `v`-compact in a `v`-dcpo `D`, then `x ⊏ y` constructively. -/
theorem strictlyBelow_of_le_ne_compact.{v, u} {D : Type u} [PartialOrder D] [IsVdcpo.{v} D]
    {x y : D} (hxy : x ≤ y) (hne : x ≠ y) (hy : ∀ {I : Type v} (α : I → D)
      (hα : IsDirectedFamily α), y ≤ dirSup α hα → ∃ i : I, y ≤ α i) : StrictlyBelow.{v} x y := by
  refine ⟨hxy, fun z hyz P hle ↦ ?_⟩
  have hdir := deltaFamily_isDirectedFamily (hxy.trans hyz) P.El
  obtain ⟨_ | p, hi⟩ := hy (deltaFamily x z P.El) hdir (hyz.trans
    (((isSupFamily_deltaSup (hxy.trans hyz) P.El).unique (isSupFamily_dirSup _ hdir)) ▸ hle))
  exacts [(hne (le_antisymm hxy hi)).elim, p.down.down]
/-- A `v`-compact element `x` of a pointed `v`-dcpo `D` is positive iff `x ≠ ⊥`. -/
theorem isPositiveElement_of_compact_iff_ne_bot.{v, u} {D : Type u} [PartialOrder D]
    [IsVdcpo.{v} D] [OrderBot D] {x : D} (hx : ∀ {I : Type v} (α : I → D)
      (hα : IsDirectedFamily α), x ≤ dirSup α hα → ∃ i : I, x ≤ α i) :
    IsPositiveElement.{v} x ↔ x ≠ ⊥ :=
  ⟨fun ⟨_, hw⟩ hx0 ↦ (sbelow_below_neq hw).2 ((le_antisymm (hx0 ▸ hw.1) bot_le).trans hx0.symm),
   fun hne ↦ ⟨⊥, strictlyBelow_of_le_ne_compact bot_le hne.symm hx⟩⟩

/-! ## Retract lemmas -/
/-- The map `Δ_{x,y} : Omega.{v} → X` sending `P` to `deltaSup x y P.El`. -/
noncomputable def DeltaMap.{v, u} {X : Type u} [PartialOrder X] [IsDeltaComplete.{v} X] (x y : X)
    (P : Omega.{v}) : X := deltaSup x y P.El
/-- Constructive `SectionRetract OmegaNotNot.{v} X` from nontrivial locally `v`-small data. -/
def nontrivialRetractData.{v, u} {X : Type u} [PartialOrder X] (d : DeltaCompleteData.{v, u} X)
    (ls : LocallySmallOrderData.{v, u} X) (nt : NontrivialPosetData X) :
    SectionRetract OmegaNotNot.{v} X where
  sec P := (d.supDelta nt.le_pts P.El).1
  ret z := OmegaNotNot.mkOfNotNot (Omega.ofSubsingleton (TypeNot (ls z nt.botPt).1))
    fun hnn ↦ ⟨fun t ↦ False.elim (hnn fun ⟨nf⟩ ↦ PEmpty.elim (nf t))⟩
  ret_sec P := OmegaNotNot.ext ⟨fun ⟨nf⟩ ↦ (P.elim fun np ↦ False.elim <| PEmpty.elim <| nf <|
      (ls _ nt.botPt).2.symm ⟨(d.supDelta nt.le_pts P.El).2.2 nt.botPt
        fun | .inl _ => le_rfl | .inr p => PEmpty.elim (np p)⟩).down.down,
    fun hP ↦ ⟨fun t ↦ False.elim <| nt.ne_pts <| le_antisymm nt.le_pts <|
      ((d.supDelta nt.le_pts P.El).2.1 (.inr (ULift.up ⟨hP⟩))).trans (((ls _ nt.botPt).2 t).down)⟩⟩
/-- `SectionRetract OmegaNotNot.{v} X` for any nontrivial locally `v`-small `δ_v`-complete `X`. -/
noncomputable def nontrivialRetract.{v, u} {X : Type u} [PartialOrder X] [IsDeltaComplete.{v} X]
    (hX : IsLocallySmallOrder.{v, u} X) (nt : NontrivialPosetData X) :
    SectionRetract OmegaNotNot.{v} X :=
  nontrivialRetractData (Classical.choice (nonempty_deltaCompleteData_iff.mpr inferInstance))
    (Classical.choice ((nonempty_locallySmallOrderData_iff X).mpr hX)) nt
/-- For `x ≤ y` in a locally `v`-small `δ_v`-complete poset, `x ≠ y` iff `DeltaMap` retracts. -/
theorem nontrivial_retract_iff.{v, u} {X : Type u} [PartialOrder X] [IsDeltaComplete.{v} X]
    (hX : IsLocallySmallOrder.{v, u} X) {x y : X} (hxy : x ≤ y) :
    x ≠ y ↔ ∃ r : X → OmegaNotNot.{v}, ∀ P : OmegaNotNot.{v}, r (DeltaMap x y P.1) = P :=
  ⟨fun hne ↦
    let d := Classical.choice (nonempty_deltaCompleteData_iff.mpr ‹IsDeltaComplete.{v} X›)
    let sr := nontrivialRetractData d
      (Classical.choice ((nonempty_locallySmallOrderData_iff X).mpr hX)) ⟨x, y, hxy, hne⟩
    ⟨sr.ret, fun P ↦ (congrArg sr.ret ((isSupFamily_deltaSup hxy P.El).unique
      (d.supDelta hxy P.El).2)).trans (sr.ret_sec P)⟩,
   fun ⟨r, hr⟩ heq ↦ OmegaNotNot.bot_ne_top <| (hr ⊥).symm.trans <| (congrArg r <|
     (deltaSup_eq_left_of_not hxy fun p ↦ p.down.down).trans <| heq.trans
       (deltaSup_eq_right_of_inh hxy (ULift.up ⟨OmegaNotNot.hold_top.{v}⟩)).symm).trans (hr ⊤)⟩
/-- Constructive `SectionRetract Omega.{v} X` for `z ≥ y` from `StrictlyBelowData` (zero choice). -/
def positiveRetractData.{v, u} {X : Type u} [PartialOrder X] (d : DeltaCompleteData.{v, u} X)
    (ls : LocallySmallOrderData.{v, u} X) {x y : X} (s : StrictlyBelowData d x y) {z : X}
    (hyz : y ≤ z) : SectionRetract Omega.{v} X where
  sec P := (d.supDelta (s.le_pts.trans hyz) P.El).1
  ret w := Omega.ofSubsingleton (ls z w).1
  ret_sec P := Omega.ext ⟨fun ⟨t⟩ ↦ (s.witness hyz P (((ls z _).2 t).down)).down.down,
    fun hP ↦ ⟨(ls z _).2.symm ⟨(d.supDelta _ P.El).2.1 (.inr (ULift.up ⟨hP⟩))⟩⟩⟩
/-- `SectionRetract Omega.{v} X` for any positive locally `v`-small `δ_v`-complete poset `X`. -/
noncomputable def positiveRetract.{v, u} {X : Type u} [PartialOrder X] [IsDeltaComplete.{v} X]
    (hX : IsLocallySmallOrder.{v, u} X) (pos : PositivePosetData.{v} X) :
    SectionRetract Omega.{v} X :=
  let d := Classical.choice (nonempty_deltaCompleteData_iff.mpr ‹IsDeltaComplete.{v} X›)
  positiveRetractData d (Classical.choice ((nonempty_locallySmallOrderData_iff X).mpr hX))
    (Classical.choice ((nonempty_strictlyBelowData_iff d).mpr pos.sbelow)) le_rfl
/-- In a locally `v`-small `δ_v`-complete poset, `x ⊏ y` (`x ≤ y`) iff `DeltaMap x z` retracts. -/
theorem positive_retract_iff.{v, u} {X : Type u} [PartialOrder X] [IsDeltaComplete.{v} X]
    (hX : IsLocallySmallOrder.{v, u} X) {x y : X} (hxy : x ≤ y) :
    StrictlyBelow.{v} x y ↔
      ∀ ⦃z : X⦄, y ≤ z → ∃ r : X → Omega.{v}, ∀ P : Omega.{v}, r (DeltaMap x z P) = P :=
  ⟨fun hs _ hyz ↦
    let d := Classical.choice (nonempty_deltaCompleteData_iff.mpr ‹IsDeltaComplete.{v} X›)
    let sr := positiveRetractData d
      (Classical.choice ((nonempty_locallySmallOrderData_iff X).mpr hX))
      (Classical.choice ((nonempty_strictlyBelowData_iff d).mpr hs)) hyz
    ⟨sr.ret, fun P ↦ (congrArg sr.ret ((isSupFamily_deltaSup (hxy.trans hyz) P.El).unique
      (d.supDelta (hxy.trans hyz) P.El).2)).trans (sr.ret_sec P)⟩,
   fun hr ↦ strictlyBelow_iff_eq.mpr ⟨hxy, fun _ hyz P hz ↦
     let ⟨r, hrs⟩ := hr hyz
     ((hrs ⊤).symm.trans ((congrArg r ((deltaSup_eq_right_of_inh (hxy.trans hyz)
       Lifting.topEl.{v}).trans hz)).trans (hrs P))) ▸ Omega.hold_top⟩⟩

/-! ## Small completeness with resizing, decidable / `¬¬`-stable equality, and `(W)EM` -/
/-- A poset `X` is `v`-small if its order is locally `v`-small and its carrier is `v`-small. -/
def IsVSmallPoset.{v, u} (X : Type u) [LE X] : Prop := IsLocallySmallOrder.{v, u} X ∧ Small.{v} X
/-- Constructive `OmegaNotNotResizingData.{v, v}` from nontrivial `v`-small `δ_v`-complete data. -/
def omegaNotNotResizingData_of_nontrivial_small.{v, u} {X : Type u} [PartialOrder X]
    (d : DeltaCompleteData.{v, u} X) (ls : LocallySmallOrderData.{v, u} X)
    (sX : SmallTypeData.{v, u} X) (nt : NontrivialPosetData X) :
    OmegaNotNotResizingData.{v, v} := ⟨smallTypeData_of_retract (nontrivialRetractData d ls nt) sX⟩
/-- Constructive `OmegaResizingData.{v, v}` from positive `v`-small `δ_v`-complete data. -/
def omegaResizingData_of_positive_small.{v, u} {X : Type u} [PartialOrder X]
    (d : DeltaCompleteData.{v, u} X) (ls : LocallySmallOrderData.{v, u} X)
    (sX : SmallTypeData.{v, u} X) {x y : X} (pos : StrictlyBelowData d x y) :
    OmegaResizingData.{v, v} := ⟨smallTypeData_of_retract (positiveRetractData d ls pos le_rfl) sX⟩
theorem omegaNotNotResizing_of_nontrivial_small.{v, u} {X : Type u} [PartialOrder X]
    [IsDeltaComplete.{v} X] (hX : IsVSmallPoset.{v, u} X) (nt : NontrivialPosetData X) :
    OmegaNotNotResizing.{v, v} := (have := hX.2; small_of_retract (nontrivialRetract hX.1 nt))
theorem omegaResizing_of_positive_small.{v, u} {X : Type u} [PartialOrder X]
    [IsDeltaComplete.{v} X] (hX : IsVSmallPoset.{v, u} X) (pos : PositivePosetData.{v} X) :
    OmegaResizing.{v, v} := (have := hX.2; small_of_retract (positiveRetract hX.1 pos))
/-- There exists a nontrivial `v`-small `δ_v`-complete poset iff `OmegaNotNotResizing.{v, v}`. -/
theorem nontrivial_small_deltaComplete_iff_omegaNotNotResizing.{v} :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsDeltaComplete.{v} X),
      IsVSmallPoset.{v} X ∧ Nonempty (NontrivialPosetData X)) ↔ OmegaNotNotResizing.{v, v} :=
  ⟨fun ⟨_, _, _, hS, ⟨nt⟩⟩ ↦ omegaNotNotResizing_of_nontrivial_small hS nt, fun hR ↦
    ⟨OmegaNotNot.{v}, inferInstance, inferInstance, ⟨isLocallySmallOrder_omegaNotNot, hR⟩,
      ⟨nontrivialPosetData_omegaNotNot⟩⟩⟩
/-- There exists a positive `v`-small `δ_v`-complete poset iff `OmegaResizing.{v, v}`. -/
theorem positive_small_deltaComplete_iff_omegaResizing.{v} :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsDeltaComplete.{v} X),
      IsVSmallPoset.{v} X ∧ Nonempty (PositivePosetData.{v} X)) ↔ OmegaResizing.{v, v} :=
  ⟨fun ⟨_, _, _, hS, ⟨pos⟩⟩ ↦ omegaResizing_of_positive_small hS pos, fun hR ↦
    ⟨Omega.{v}, inferInstance, inferInstance, ⟨isLocallySmallOrder_omega, hR⟩,
      ⟨positivePosetData_omega⟩⟩⟩
/-- Constructive type-level `¬¬`-stable equality `∀ x y : X, IsNotNotStable (PLift (x = y))`. -/
def HasNotNotStableEqType.{u} (X : Type u) : Type u := ∀ x y : X, IsNotNotStable (PLift (x = y))
theorem isHSet_of_hasNotNotStableEqType.{u} {X : Type u} (h : HasNotNotStableEqType X) :
    IsHSet X := isHSet_of_constant_endo (fun x y q ↦ (h x y fun n ↦ n ⟨q⟩).down) fun x y p q ↦
  congrArg PLift.down (congrArg (h x y) (Subsingleton.elim (fun n ↦ n ⟨p⟩) (fun n ↦ n ⟨q⟩)))
instance instSubsingletonHasNotNotStableEqType.{u} (X : Type u) :
    Subsingleton (HasNotNotStableEqType X) := subsingleton_of_to_subsingleton fun h ↦
  let _ : ∀ x y : X, Subsingleton (PLift (x = y)) := isHSet_of_hasNotNotStableEqType h
  @subsingleton_pi X _ fun _ ↦ @subsingleton_pi X _ fun _ ↦ inferInstance
/-- Every type with decidable equality has `¬¬`-stable equality. -/
def hasNotNotStableEqType_of_hasDecidableEqType.{u} {X : Type u} (h : HasDecidableEqType X) :
    HasNotNotStableEqType X := fun x y ↦ match h x y with
  | .inl p => fun _ ↦ p | .inr np => fun nnp ↦ PEmpty.elim (nnp np)
/-- Types with decidable equality (`HasDecidableEqType`) are closed under retracts. -/
def hasDecidableEqType_of_retract.{u, v} {X : Type u} {Y : Type v} (sr : SectionRetract X Y)
    (hY : HasDecidableEqType Y) : HasDecidableEqType X := fun x₁ x₂ ↦
  match hY (sr.sec x₁) (sr.sec x₂) with
  | .inl ⟨p⟩ => .inl ⟨(sr.ret_sec x₁).symm.trans ((ap sr.ret p).trans (sr.ret_sec x₂))⟩
  | .inr np => .inr fun ⟨q⟩ ↦ np ⟨ap sr.sec q⟩
/-- `DecidableEq` wrapper for closure of decidable equality under `SectionRetract`. -/
def decidableEq_of_retract.{u, v} {X : Type u} {Y : Type v} (sr : SectionRetract X Y)
    (hY : DecidableEq Y) : DecidableEq X := hasDecidableEqTypeEquivDecidableEq X
  (hasDecidableEqType_of_retract sr ((hasDecidableEqTypeEquivDecidableEq Y).symm hY))
/-- Types with `¬¬`-stable equality (`HasNotNotStableEqType`) are closed under retracts. -/
def hasNotNotStableEqType_of_retract.{u, v} {X : Type u} {Y : Type v} (sr : SectionRetract X Y)
    (hY : HasNotNotStableEqType Y) : HasNotNotStableEqType X := fun x₁ x₂ nn ↦
  let ⟨p⟩ := hY (sr.sec x₁) (sr.sec x₂) fun nY ↦ nn fun ⟨q⟩ ↦ nY ⟨ap sr.sec q⟩
  ⟨(sr.ret_sec x₁).symm.trans ((ap sr.ret p).trans (sr.ret_sec x₂))⟩
/-- `ℕ` has `¬¬`-stable equality. -/
def hasNotNotStableEqType_nat : HasNotNotStableEqType ℕ :=
  hasNotNotStableEqType_of_hasDecidableEqType hasDecidableEqType_nat
/-- Dependent function types preserve `HasNotNotStableEqType`. -/
def hasNotNotStableEqType_pi.{u, v} {A : Type u} {B : A → Type v}
    (hB : ∀ a : A, HasNotNotStableEqType (B a)) : HasNotNotStableEqType (∀ a : A, B a) :=
  fun f g nn ↦ ⟨funext fun a ↦ (hB a (f a) (g a) fun na ↦ nn fun ⟨p⟩ ↦ na ⟨happly p a⟩).down⟩
/-- Baire space `ℕ → ℕ` has `¬¬`-stable equality. -/
def hasNotNotStableEqType_nat_to_nat : HasNotNotStableEqType (ℕ → ℕ) :=
  hasNotNotStableEqType_pi fun _ ↦ hasNotNotStableEqType_nat
/-- Every simple type carrier `σ.carrier` has `¬¬`-stable equality constructively without choice. -/
def hasNotNotStableEqType_simpleType_carrier : ∀ σ : SimpleType, HasNotNotStableEqType σ.carrier
  | .base => hasNotNotStableEqType_nat
  | .arrow _ τ => hasNotNotStableEqType_pi fun _ ↦ hasNotNotStableEqType_simpleType_carrier τ
/-- `OmegaNotNot.{u}` has `¬¬`-stable equality in every universe `u`. -/
def hasNotNotStableEqType_omegaNotNot.{u} : HasNotNotStableEqType OmegaNotNot.{u} := fun P Q nn ↦
  ⟨OmegaNotNot.ext ⟨fun hP ↦ (Q.elim fun nQ ↦ nn fun ⟨e⟩ ↦ nQ (ULift.up ⟨e ▸ hP⟩)).down.down,
    fun hQ ↦ (P.elim fun nP ↦ nn fun ⟨e⟩ ↦ nP (ULift.up ⟨e.symm ▸ hQ⟩)).down.down⟩⟩
/-- Constructive `WeakExcludedMiddleType.{v}` from nontrivial locally `v`-small decidable `X`. -/
def weakExcludedMiddleType_of_nontrivial_decEq.{v, u} {X : Type u} [PartialOrder X]
    (d : DeltaCompleteData.{v, u} X) (ls : LocallySmallOrderData.{v, u} X)
    (nt : NontrivialPosetData X) (hdec : HasDecidableEqType X) : WeakExcludedMiddleType.{v} :=
  weakExcludedMiddleTypeEquivDecEq.symm
    (hasDecidableEqType_of_retract (nontrivialRetractData d ls nt) hdec)
/-- Universe-general forward direction: any nontrivial locally `v`-small `δ_v`-complete poset in
`Type u` with decidable equality yields weak excluded middle in `v`. -/
theorem weakExcludedMiddle_of_nontrivial_decEq.{v, u} {X : Type u} [PartialOrder X]
    [IsDeltaComplete.{v} X] (hloc : IsLocallySmallOrder.{v} X) (nt : NontrivialPosetData X)
    (hdec : HasDecidableEqType X) : Nonempty WeakExcludedMiddleType.{v} :=
  let ⟨d⟩ := nonempty_deltaCompleteData_iff.mpr ‹IsDeltaComplete.{v} X›
  let ⟨ls⟩ := (nonempty_locallySmallOrderData_iff X).mpr hloc
  ⟨weakExcludedMiddleType_of_nontrivial_decEq d ls nt hdec⟩
/-- Constructive equivalence between decidable equality on `OmegaNotNot.{v}` and `WEM`. -/
def nontrivialDecEqEquivWeakExcludedMiddleType.{v} :
    HasDecidableEqType OmegaNotNot.{v} ≃ WeakExcludedMiddleType.{v} :=
  weakExcludedMiddleTypeEquivDecEq.symm
/-- Nontrivial locally `v`-small `δ_v`-complete poset with decidable equality exists iff `WEM`. -/
theorem nontrivial_decEq_iff_weakExcludedMiddle.{v} :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsDeltaComplete.{v} X),
      IsLocallySmallOrder.{v} X ∧ Nonempty (NontrivialPosetData X) ∧
      Nonempty (HasDecidableEqType X)) ↔ Nonempty WeakExcludedMiddleType.{v} :=
  ⟨fun ⟨_, _, _, hloc, ⟨nt⟩, ⟨hdec⟩⟩ ↦ weakExcludedMiddle_of_nontrivial_decEq hloc nt hdec,
   fun ⟨wem⟩ ↦ ⟨OmegaNotNot.{v}, inferInstance, inferInstance, isLocallySmallOrder_omegaNotNot,
     ⟨nontrivialPosetData_omegaNotNot⟩, ⟨weakExcludedMiddleTypeEquivDecEq wem⟩⟩⟩
/-- Constructive `ExcludedMiddleType.{v}` from positive locally `v`-small decidable `X`. -/
def excludedMiddleType_of_positive_decEq.{v, u} {X : Type u} [PartialOrder X]
    (d : DeltaCompleteData.{v, u} X) (ls : LocallySmallOrderData.{v, u} X) {x y : X}
    (pos : StrictlyBelowData d x y) (hdec : HasDecidableEqType X) : ExcludedMiddleType.{v} :=
  excludedMiddleTypeEquivDecEqOmega.symm
    (hasDecidableEqType_of_retract (positiveRetractData d ls pos le_rfl) hdec)
/-- Constructive `DNE` on `Omega.{v}` from positive locally `v`-small `HasNotNotStableEqType`. -/
def dneOmega_of_positive_notNotStableEq.{v, u} {X : Type u} [PartialOrder X]
    (d : DeltaCompleteData.{v, u} X) (ls : LocallySmallOrderData.{v, u} X) {x y : X}
    (pos : StrictlyBelowData d x y) (hstab : HasNotNotStableEqType X) (P : Omega.{v}) :
    IsNotNotStable P.El := fun nnP ↦
  let ⟨heq⟩ := hasNotNotStableEqType_of_retract (positiveRetractData d ls pos le_rfl) hstab P ⊤
    fun neq ↦ nnP fun p ↦ neq ⟨Omega.ext ⟨fun _ ↦ Omega.hold_top, fun _ ↦ p.down.down⟩⟩
  ULift.up ⟨heq.symm ▸ Omega.hold_top.{v}⟩
/-- Universe-general forward direction: any positive locally `v`-small `δ_v`-complete poset in
`Type u` with `¬¬`-stable equality implies `ExcludedMiddlePropIn.{v}`. -/
theorem excludedMiddlePropIn_of_positive_notNotStableEq.{v, u} {X : Type u} [PartialOrder X]
    [IsDeltaComplete.{v} X] (hl : IsLocallySmallOrder.{v} X) (p : PositivePosetData.{v} X)
    (s : HasNotNotStableEqType X) : ExcludedMiddlePropIn.{v} :=
  let ⟨d⟩ := nonempty_deltaCompleteData_iff.mpr ‹IsDeltaComplete.{v} X›
  let ⟨ls⟩ := (nonempty_locallySmallOrderData_iff X).mpr hl
  let ⟨sb⟩ := (nonempty_strictlyBelowData_iff d).mpr p.sbelow
  excludedMiddle_tfae_1_to_6.{v, 0}.2.2.2.2.2.2 fun Y ⟨nnY⟩ ↦
    (dneOmega_of_positive_notNotStableEq d ls sb s (Omega.ofSubsingleton (Trunc Y))
      fun nQ ↦ nnY fun y ↦ nQ (ULift.up ⟨⟨Trunc.mk y⟩⟩)).down.down
/-- Universe-general forward direction: any positive locally `v`-small `δ_v`-complete poset in
`Type u` with decidable equality implies `ExcludedMiddlePropIn.{v}`. -/
theorem excludedMiddlePropIn_of_positive_decEq.{v, u} {X : Type u} [PartialOrder X]
    [IsDeltaComplete.{v} X] (hl : IsLocallySmallOrder.{v} X) (p : PositivePosetData.{v} X)
    (hd : HasDecidableEqType X) : ExcludedMiddlePropIn.{v} :=
  excludedMiddlePropIn_of_positive_notNotStableEq hl p
    (hasNotNotStableEqType_of_hasDecidableEqType hd)
/-- Equivalence of positive locally `v`-small `δ_v`-complete posets with `¬¬`-stable or decidable
equality and `ExcludedMiddlePropIn.{v}`. -/
theorem positive_notNotStable_decEq_tfae.{v} :
    ((∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsDeltaComplete.{v} X),
        IsLocallySmallOrder.{v} X ∧ Nonempty (PositivePosetData.{v} X) ∧
        Nonempty (HasNotNotStableEqType X)) ↔
      (∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsDeltaComplete.{v} X),
        IsLocallySmallOrder.{v} X ∧ Nonempty (PositivePosetData.{v} X) ∧
        Nonempty (HasDecidableEqType X))) ∧
    ((∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsDeltaComplete.{v} X),
        IsLocallySmallOrder.{v} X ∧ Nonempty (PositivePosetData.{v} X) ∧
        Nonempty (HasDecidableEqType X)) ↔ ExcludedMiddlePropIn.{v}) := by
  have h13 : (∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsDeltaComplete.{v} X),
      IsLocallySmallOrder.{v} X ∧ Nonempty (PositivePosetData.{v} X) ∧
      Nonempty (HasNotNotStableEqType X)) → ExcludedMiddlePropIn.{v} :=
    fun ⟨_, _, _, hl, ⟨p⟩, ⟨s⟩⟩ ↦ excludedMiddlePropIn_of_positive_notNotStableEq hl p s
  have mk (hem : ExcludedMiddlePropIn.{v}) : HasDecidableEqType Omega.{v} :=
    excludedMiddleTypeEquivDecEqOmega fun P ↦ Classical.choice (hem P.El inferInstance)
  exact ⟨⟨fun h1 ↦ ⟨Omega.{v}, inferInstance, inferInstance, isLocallySmallOrder_omega,
      ⟨positivePosetData_omega⟩, ⟨mk (h13 h1)⟩⟩, fun ⟨X, _, _, hl, hp, ⟨hd⟩⟩ ↦
      ⟨X, ‹_›, ‹_›, hl, hp, ⟨hasNotNotStableEqType_of_hasDecidableEqType hd⟩⟩⟩,
    ⟨fun ⟨X, _, _, hl, hp, ⟨hd⟩⟩ ↦
      h13 ⟨X, ‹_›, ‹_›, hl, hp, ⟨hasNotNotStableEqType_of_hasDecidableEqType hd⟩⟩, fun hem ↦
      ⟨Omega.{v}, inferInstance, inferInstance, isLocallySmallOrder_omega,
        ⟨positivePosetData_omega⟩, ⟨mk hem⟩⟩⟩⟩
/-- Specialization `(i)` of smallness impredicativity (`↔ OmegaNotNotResizing.{v, v}`). -/
theorem corollary_nontrivial_small_resizing.{v} :
    ((∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsVSupLattice.{v} X),
        IsVSmallPoset.{v} X ∧ Nonempty (NontrivialPosetData X)) ↔ OmegaNotNotResizing.{v, v}) ∧
    ((∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsVBoundedComplete.{v} X),
        IsVSmallPoset.{v} X ∧ Nonempty (NontrivialPosetData X)) ↔ OmegaNotNotResizing.{v, v}) ∧
    ((∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsVdcpo.{v} X),
        IsVSmallPoset.{v} X ∧ Nonempty (NontrivialPosetData X)) ↔ OmegaNotNotResizing.{v, v}) := by
  refine ⟨⟨fun ⟨_, _, _, hS, ⟨n⟩⟩ ↦ ?_, fun hR ↦ ⟨OmegaNotNot.{v}, inferInstance, inferInstance,
      ?_⟩⟩, ⟨fun ⟨_, _, _, hS, ⟨n⟩⟩ ↦ ?_, fun hR ↦ ⟨OmegaNotNot.{v}, inferInstance, inferInstance,
      ?_⟩⟩, ⟨fun ⟨_, _, _, hS, ⟨n⟩⟩ ↦ ?_, fun hR ↦ ⟨OmegaNotNot.{v}, inferInstance, inferInstance,
      ?_⟩⟩⟩
  all_goals first | exact omegaNotNotResizing_of_nontrivial_small hS n |
    exact ⟨⟨isLocallySmallOrder_omegaNotNot, hR⟩, ⟨nontrivialPosetData_omegaNotNot⟩⟩
/-- Specialization `(ii)` of positive smallness impredicativity (`↔ OmegaResizing.{v, v}`). -/
theorem corollary_positive_small_resizing.{v} :
    ((∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsVSupLattice.{v} X),
        IsVSmallPoset.{v} X ∧ Nonempty (PositivePosetData.{v} X)) ↔ OmegaResizing.{v, v}) ∧
    ((∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsVBoundedComplete.{v} X),
        IsVSmallPoset.{v} X ∧ Nonempty (PositivePosetData.{v} X)) ↔ OmegaResizing.{v, v}) ∧
    ((∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsVdcpo.{v} X),
        IsVSmallPoset.{v} X ∧ Nonempty (PositivePosetData.{v} X)) ↔ OmegaResizing.{v, v}) := by
  refine ⟨⟨fun ⟨_, _, _, hS, ⟨p⟩⟩ ↦ ?_, fun hR ↦ ⟨Omega.{v}, inferInstance, inferInstance, ?_⟩⟩,
    ⟨fun ⟨_, _, _, hS, ⟨p⟩⟩ ↦ ?_, fun hR ↦ ⟨Omega.{v}, inferInstance, inferInstance, ?_⟩⟩,
    ⟨fun ⟨_, _, _, hS, ⟨p⟩⟩ ↦ ?_, fun hR ↦ ⟨Omega.{v}, inferInstance, inferInstance, ?_⟩⟩⟩
  all_goals first | exact omegaResizing_of_positive_small hS p |
    exact ⟨⟨isLocallySmallOrder_omega, hR⟩, ⟨positivePosetData_omega⟩⟩
/-- Specialization `(iii)` of nontrivial decidable-equality equivalence (`↔ WEM`). -/
theorem corollary_nontrivial_decEq_weakEM.{v} :
    ((∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsVSupLattice.{v} X),
        IsLocallySmallOrder.{v} X ∧ Nonempty (NontrivialPosetData X) ∧
        Nonempty (HasDecidableEqType X)) ↔ Nonempty WeakExcludedMiddleType.{v}) ∧
    ((∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsVBoundedComplete.{v} X),
        IsLocallySmallOrder.{v} X ∧ Nonempty (NontrivialPosetData X) ∧
        Nonempty (HasDecidableEqType X)) ↔ Nonempty WeakExcludedMiddleType.{v}) ∧
    ((∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsVdcpo.{v} X),
        IsLocallySmallOrder.{v} X ∧ Nonempty (NontrivialPosetData X) ∧
        Nonempty (HasDecidableEqType X)) ↔ Nonempty WeakExcludedMiddleType.{v}) := by
  refine ⟨⟨fun ⟨X, _, _, hl, hn, hd⟩ ↦ ?_, fun ⟨w⟩ ↦ ⟨OmegaNotNot.{v}, inferInstance,
      inferInstance, ?_⟩⟩, ⟨fun ⟨X, _, _, hl, hn, hd⟩ ↦ ?_, fun ⟨w⟩ ↦ ⟨OmegaNotNot.{v},
      inferInstance, inferInstance, ?_⟩⟩, ⟨fun ⟨X, _, _, hl, hn, hd⟩ ↦ ?_, fun ⟨w⟩ ↦
      ⟨OmegaNotNot.{v}, inferInstance, inferInstance, ?_⟩⟩⟩
  all_goals first
    | exact nontrivial_decEq_iff_weakExcludedMiddle.mp ⟨X, ‹_›, inferInstance, hl, hn, hd⟩
    | exact ⟨isLocallySmallOrder_omegaNotNot, ⟨nontrivialPosetData_omegaNotNot⟩,
        ⟨weakExcludedMiddleTypeEquivDecEq w⟩⟩
/-- Specialization `(iv)` of positive decidable-equality equivalence (`↔ EM`). -/
theorem corollary_positive_decEq_em.{v} :
    ((∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsVSupLattice.{v} X),
        IsLocallySmallOrder.{v} X ∧ Nonempty (PositivePosetData.{v} X) ∧
        Nonempty (HasDecidableEqType X)) ↔ ExcludedMiddlePropIn.{v}) ∧
    ((∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsVBoundedComplete.{v} X),
        IsLocallySmallOrder.{v} X ∧ Nonempty (PositivePosetData.{v} X) ∧
        Nonempty (HasDecidableEqType X)) ↔ ExcludedMiddlePropIn.{v}) ∧
    ((∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsVdcpo.{v} X),
        IsLocallySmallOrder.{v} X ∧ Nonempty (PositivePosetData.{v} X) ∧
        Nonempty (HasDecidableEqType X)) ↔ ExcludedMiddlePropIn.{v}) := by
  refine ⟨⟨fun ⟨X, _, _, hl, hp, hd⟩ ↦ ?_, fun hem ↦ ⟨Omega.{v}, inferInstance, inferInstance,
      ?_⟩⟩, ⟨fun ⟨X, _, _, hl, hp, hd⟩ ↦ ?_, fun hem ↦ ⟨Omega.{v}, inferInstance, inferInstance,
      ?_⟩⟩, ⟨fun ⟨X, _, _, hl, hp, hd⟩ ↦ ?_, fun hem ↦ ⟨Omega.{v}, inferInstance, inferInstance,
      ?_⟩⟩⟩
  all_goals first
    | exact positive_notNotStable_decEq_tfae.2.mp ⟨X, ‹_›, inferInstance, hl, hp, hd⟩
    | exact ⟨isLocallySmallOrder_omega, ⟨positivePosetData_omega⟩,
        ⟨excludedMiddleTypeEquivDecEqOmega fun P ↦ Classical.choice (hem P.El inferInstance)⟩⟩

/-! ## Unspecified nontriviality and positivity (`Trunc`) -/
/-- Propositionally truncated nontriviality `‖NontrivialPosetData X‖` of a poset `X`. -/
def UnspecifiedNontrivial.{u} (X : Type u) [PartialOrder X] : Type u :=
  Trunc (NontrivialPosetData X)
/-- Propositionally truncated positivity `‖PositivePosetData.{v} X‖` of a `δ_v`-complete poset. -/
def UnspecifiedPositive.{v, u} (X : Type u) [PartialOrder X] [IsDeltaComplete.{v} X] : Type u :=
  Trunc (PositivePosetData.{v} X)
/-- Universe-general forward direction: any `UnspecifiedNontrivial` `v`-small `δ_v`-complete poset
in `Type u` implies `OmegaNotNotResizing.{v, v}`. -/
theorem omegaNotNotResizing_of_unspecifiedNontrivial_small.{v, u} {X : Type u} [PartialOrder X]
    [IsDeltaComplete.{v} X] (hX : IsVSmallPoset.{v, u} X) (unt : UnspecifiedNontrivial X) :
    OmegaNotNotResizing.{v, v} :=
  Trunc.ind (β := fun _ ↦ OmegaNotNotResizing.{v, v}) (omegaNotNotResizing_of_nontrivial_small hX)
    unt
/-- Universe-general forward direction: any `UnspecifiedPositive` `v`-small `δ_v`-complete poset
in `Type u` implies `OmegaResizing.{v, v}`. -/
theorem omegaResizing_of_unspecifiedPositive_small.{v, u} {X : Type u} [PartialOrder X]
    [IsDeltaComplete.{v} X] (hX : IsVSmallPoset.{v, u} X) (upos : UnspecifiedPositive.{v} X) :
    OmegaResizing.{v, v} :=
  Trunc.ind (β := fun _ ↦ OmegaResizing.{v, v}) (omegaResizing_of_positive_small hX) upos
/-- Unconditional `Small.{v}` equivalence for `UnspecifiedNontrivial` `δ_v`-complete posets. -/
theorem unspecified_nontrivial_small_iff_omegaNotNotResizing.{v} :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsDeltaComplete.{v} X),
      IsVSmallPoset.{v} X ∧ Nonempty (UnspecifiedNontrivial X)) ↔ OmegaNotNotResizing.{v, v} :=
  ⟨fun ⟨_, _, _, hS, ⟨unt⟩⟩ ↦ omegaNotNotResizing_of_unspecifiedNontrivial_small hS unt,
   fun hR ↦ ⟨OmegaNotNot.{v}, inferInstance, inferInstance, ⟨isLocallySmallOrder_omegaNotNot, hR⟩,
     ⟨Trunc.mk nontrivialPosetData_omegaNotNot⟩⟩⟩
/-- Unconditional `Small.{v}` equivalence for `UnspecifiedPositive` `δ_v`-complete posets. -/
theorem unspecified_positive_small_iff_omegaResizing.{v} :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsDeltaComplete.{v} X),
      IsVSmallPoset.{v} X ∧ Nonempty (UnspecifiedPositive.{v} X)) ↔ OmegaResizing.{v, v} :=
  ⟨fun ⟨_, _, _, hS, ⟨upos⟩⟩ ↦ omegaResizing_of_unspecifiedPositive_small hS upos,
   fun hR ↦ ⟨Omega.{v}, inferInstance, inferInstance, ⟨isLocallySmallOrder_omega, hR⟩,
     ⟨Trunc.mk positivePosetData_omega⟩⟩⟩
/-- Constructive elimination of `UnspecifiedNontrivial` with decidable equality into `WEM`. -/
def weakExcludedMiddleType_of_unspecifiedNontrivial_decEq.{v, u} {X : Type u} [PartialOrder X]
    (d : DeltaCompleteData.{v, u} X) (ls : LocallySmallOrderData.{v, u} X)
    (hdec : HasDecidableEqType X) (unt : UnspecifiedNontrivial X) : WeakExcludedMiddleType.{v} :=
  truncRecSubsingleton (fun nt ↦ weakExcludedMiddleType_of_nontrivial_decEq d ls nt hdec) unt
/-- Universe-general forward direction: any `UnspecifiedNontrivial` locally `v`-small
`δ_v`-complete poset in `Type u` with decidable equality implies weak excluded middle in `v`. -/
theorem weakExcludedMiddle_of_unspecifiedNontrivial_decEq.{v, u} {X : Type u} [PartialOrder X]
    [IsDeltaComplete.{v} X] (hloc : IsLocallySmallOrder.{v} X) (hd : HasDecidableEqType X)
    (unt : UnspecifiedNontrivial X) : Nonempty WeakExcludedMiddleType.{v} :=
  Trunc.ind (β := fun _ ↦ Nonempty WeakExcludedMiddleType.{v})
    (fun nt ↦ weakExcludedMiddle_of_nontrivial_decEq hloc nt hd) unt
/-- Universe-general forward direction: any `UnspecifiedPositive` locally `v`-small `δ_v`-complete
poset in `Type u` with decidable equality implies `ExcludedMiddlePropIn.{v}`. -/
theorem excludedMiddlePropIn_of_unspecifiedPositive_decEq.{v, u} {X : Type u} [PartialOrder X]
    [IsDeltaComplete.{v} X] (hloc : IsLocallySmallOrder.{v} X) (hd : HasDecidableEqType X)
    (upos : UnspecifiedPositive.{v} X) : ExcludedMiddlePropIn.{v} :=
  Trunc.ind (β := fun _ ↦ ExcludedMiddlePropIn.{v})
    (fun pos ↦ excludedMiddlePropIn_of_positive_decEq hloc pos hd) upos
/-- Equivalence of `UnspecifiedNontrivial` decidable `δ_v`-complete posets with `WEM`. -/
theorem unspecified_nontrivial_decEq_iff_weakEM.{v} :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsDeltaComplete.{v} X),
      IsLocallySmallOrder.{v} X ∧ Nonempty (HasDecidableEqType X) ∧
      Nonempty (UnspecifiedNontrivial X)) ↔ Nonempty WeakExcludedMiddleType.{v} :=
  ⟨fun ⟨_, _, _, hloc, ⟨hd⟩, ⟨unt⟩⟩ ↦
     weakExcludedMiddle_of_unspecifiedNontrivial_decEq hloc hd unt,
   fun ⟨wem⟩ ↦ ⟨OmegaNotNot.{v}, inferInstance, inferInstance, isLocallySmallOrder_omegaNotNot,
     ⟨weakExcludedMiddleTypeEquivDecEq wem⟩, ⟨Trunc.mk nontrivialPosetData_omegaNotNot⟩⟩⟩
/-- Equivalence of `UnspecifiedPositive` decidable `δ_v`-complete posets with `EM`. -/
theorem unspecified_positive_decEq_iff_em.{v} :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (_ : IsDeltaComplete.{v} X),
      IsLocallySmallOrder.{v} X ∧ Nonempty (HasDecidableEqType X) ∧
      Nonempty (UnspecifiedPositive.{v} X)) ↔ ExcludedMiddlePropIn.{v} :=
  ⟨fun ⟨_, _, _, hloc, ⟨hd⟩, ⟨upos⟩⟩ ↦
     excludedMiddlePropIn_of_unspecifiedPositive_decEq hloc hd upos,
   fun hem ↦ ⟨Omega.{v}, inferInstance, inferInstance, isLocallySmallOrder_omega,
     ⟨excludedMiddleTypeEquivDecEqOmega fun P ↦ Classical.choice (hem P.El inferInstance)⟩,
     ⟨Trunc.mk positivePosetData_omega⟩⟩⟩
/-! ## Single-universe duality, Tarski's Theorem, Pataraia's Lemma, and lifting counterexample -/
/-- A poset `X` has all `v`-infima if every `Type v`-indexed family has a greatest lower bound. -/
def HasAllVInfima.{v, u} (X : Type u) [PartialOrder X] : Prop :=
  ∀ (I : Type v) (α : I → X), ∃ g : X, IsGLB (Set.range α) g
/-- Predicative single-universe duality: every `v`-sup-lattice `X : Type v` has all `v`-infima. -/
theorem hasAllVInfima_of_isVSupLattice_single_universe.{v} {X : Type v} [PartialOrder X]
    [IsVSupLattice.{v, v} X] : HasAllVInfima.{v, v} X := fun I α ↦
  let L : Type v := { l : X // ∀ i : I, l ≤ α i }
  ⟨vSup (Subtype.val : L → X), ⟨by rintro _ ⟨i, rfl⟩; exact vSup_le _ fun w ↦ w.2 i,
    fun b hb ↦ le_vSup (Subtype.val : L → X) ⟨b, fun i ↦ hb ⟨i, rfl⟩⟩⟩⟩
/-- Multi-universe greatest-fixed-point property on locally `v`-small `v`-sup-lattices in `u`. -/
def HasGreatestFixedPointsVSup.{v, u} : Prop :=
  ∀ (X : Type u) [PartialOrder X] [IsVSupLattice.{v, u} X],
    IsLocallySmallOrder.{v, u} X → ∀ (f : X →o X), ∃ x : X, IsGreatest { y : X | f y = y } x
/-- Predicative single-universe Knaster–Tarski Fixed Point Theorem
(`HasGreatestFixedPointsVSup.{v, v}`). -/
theorem tarski_single_universe.{v} : HasGreatestFixedPointsVSup.{v, v} := fun X _ _ hloc f ↦
  let ls := Classical.choice ((nonempty_locallySmallOrderData_iff X).mpr hloc)
  let P : Type v := Σ y : X, (ls y (f y)).1
  let x : X := vSup (Sigma.fst : P → X)
  have hpost : x ≤ f x := vSup_le _ fun w ↦
    (((ls w.1 (f w.1)).2 w.2).down).trans (f.monotone (le_vSup (Sigma.fst : P → X) w))
  ⟨x, le_antisymm (le_vSup (Sigma.fst : P → X)
    ⟨f x, (ls (f x) (f (f x))).2.symm ⟨f.monotone hpost⟩⟩) hpost,
    fun y hy ↦ le_vSup (Sigma.fst : P → X) ⟨y, (ls y (f y)).2.symm ⟨hy.symm.le⟩⟩⟩
/-- Monotone inflationary endofunctions `{ g : D →o D // ∀ x : D, x ≤ g x }` on a poset `D`. -/
def InflMonoEndo.{u} (D : Type u) [PartialOrder D] : Type u := { g : D →o D // ∀ x : D, x ≤ g x }
instance instPartialOrderInflMonoEndo.{u} {D : Type u} [PartialOrder D] :
    PartialOrder (InflMonoEndo D) where
  le g₁ g₂ := ∀ x : D, g₁.1 x ≤ g₂.1 x; le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := Subtype.ext (OrderHom.ext _ _ (funext fun x ↦ le_antisymm (h₁ x) (h₂ x)))
private theorem isDirectedFamily_inflMonoEndo_eval.{v} {D : Type v} [PartialOrder D] (x : D) :
    IsDirectedFamily (fun g : InflMonoEndo D ↦ g.1 x) :=
  ⟨⟨⟨OrderHom.id, fun _ ↦ le_rfl⟩⟩, fun g₁ g₂ ↦
    ⟨⟨g₁.1.comp g₂.1, fun z ↦ (g₂.2 z).trans (g₁.2 (g₂.1 z))⟩,
     g₁.1.monotone (g₂.2 x), g₁.2 (g₂.1 x)⟩⟩
/-- Pataraia's Lemma in a single universe: greatest monotone inflationary endofunction on `D`. -/
theorem pataraia_lemma_single_universe.{v} (D : Type v) [PartialOrder D] [IsVdcpo.{v, v} D] :
    ∃ γ : InflMonoEndo D, (∀ g : InflMonoEndo D, g ≤ γ) ∧
      ∀ (h : InflMonoEndo D) (x : D), h.1 (γ.1 x) = γ.1 x :=
  let γ : InflMonoEndo D := ⟨⟨fun x ↦ dirSup _ (isDirectedFamily_inflMonoEndo_eval x),
    fun _ _ hxy ↦ dirSup_mono _ _ fun g ↦ g.1.monotone hxy⟩,
    fun x ↦ le_dirSup _ (isDirectedFamily_inflMonoEndo_eval x) ⟨OrderHom.id, fun _ ↦ le_rfl⟩⟩
  have hmax : ∀ g : InflMonoEndo D, g ≤ γ := fun g x ↦
    le_dirSup (fun k : InflMonoEndo D ↦ k.1 x) (isDirectedFamily_inflMonoEndo_eval x) g
  ⟨γ, hmax, fun h x ↦ le_antisymm
    (hmax ⟨h.1.comp γ.1, fun z ↦ (γ.2 z).trans (h.2 (γ.1 z))⟩ x) (h.2 (γ.1 x))⟩
/-- Multi-universe least-fixed-point property on pointed `v`-dcpos in `Type u`. -/
def HasLeastFixedPointsPointedVdcpo.{v, u} : Prop := ∀ (D : Type u) [PartialOrder D]
  [IsVdcpo.{v, u} D] [OrderBot D] (f : D →o D), ∃ x : D, IsLeast { y : D | f y = y } x
/-- Predicative single-universe Pataraia Fixed Point Theorem
(`HasLeastFixedPointsPointedVdcpo.{v, v}`). -/
theorem pataraia_single_universe.{v} : HasLeastFixedPointsPointedVdcpo.{v, v} := fun D _ _ _ f ↦ by
  let S : Type v := { x : D // x ≤ f x ∧ ∀ z : D, f z ≤ z → x ≤ z }
  have hVdcpoS : @IsVdcpo.{v, v} S (Subtype.partialOrder _) := ⟨fun α hα ↦
    let hαD : IsDirectedFamily (Subtype.val ∘ α) := ⟨hα.1, fun i j ↦ hα.2 i j⟩
    ⟨⟨dirSup (Subtype.val ∘ α) hαD,
      dirSup_le _ hαD fun i ↦ ((α i).2.1).trans (f.monotone (le_dirSup _ hαD i)),
      fun z hz ↦ dirSup_le _ hαD fun i ↦ (α i).2.2 z hz⟩,
      ⟨fun i ↦ le_dirSup _ hαD i, fun _ hw ↦ dirSup_le _ hαD hw⟩⟩⟩
  obtain ⟨γ, _, hfix⟩ := @pataraia_lemma_single_universe.{v} S (Subtype.partialOrder _) hVdcpoS
  let fS : InflMonoEndo S := ⟨⟨fun w ↦ ⟨f w.1, f.monotone w.2.1,
      fun z hz ↦ (f.monotone (w.2.2 z hz)).trans hz⟩, fun _ _ h ↦ f.monotone h⟩, fun w ↦ w.2.1⟩
  let b : S := ⟨⊥, bot_le, fun _ _ ↦ bot_le⟩
  exact ⟨(γ.1 b).1, congrArg Subtype.val (hfix fS b), fun y hy ↦ (γ.1 b).2.2 y hy.le⟩
/-- When `P_U` is a subsingleton, `Lifting.isDefined : Lifting.{v, u} P_U → Omega.{v}` embeds. -/
theorem isEmbeddingMap_lifting_isDefined.{v, u} {P_U : Type u} [Subsingleton P_U] :
    IsEmbeddingMap (@Lifting.isDefined.{v, u} P_U) := isEmbeddingMap_iff_injective.mpr fun _ _ h ↦
  Lifting.ext (congrArg Omega.Hold h).to_iff fun _ _ ↦ Subsingleton.elim _ _
instance instIsVSupLatticeLiftingSubsingleton.{v, u} {P_U : Type u} [Subsingleton P_U] :
    IsVSupLattice.{v, max (v + 1) u} (Lifting.{v, u} P_U) where
  exists_sup {I} α := ⟨⟨omegaSup (fun i : I ↦ (α i).isDefined),
    fun r ↦ let ⟨i, hi⟩ := Classical.indefiniteDescription _ r.down.down; (α i).liftValue ⟨⟨hi⟩⟩⟩,
    ⟨fun j ↦ Lifting.le_iff_exists_map.mpr ⟨fun q ↦ ⟨⟨⟨j, q.down.down⟩⟩⟩,
      fun _ ↦ Subsingleton.elim _ _⟩, fun _ hm ↦ Lifting.le_iff_exists_map.mpr
      ⟨fun r ↦ let ⟨i, hi⟩ := Classical.indefiniteDescription _ r.down.down
        ⟨⟨hm i ⟨⟨hi⟩⟩ ▸ hi⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩⟩
/-- Order isomorphism `Lifting.{v, u} PEmpty ≃o PUnit` for the empty proposition `PEmpty`. -/
def liftingPEmptyOrderIsoPUnit.{v, u} : Lifting.{v, u} PEmpty.{u + 1} ≃o PUnit.{1} :=
  ⟨Lifting.pemptyEquivPUnit,
   ⟨fun _ _ ↦ Lifting.pemptyEquivPUnit.injective (Subsingleton.elim _ _), fun _ ↦ le_rfl⟩⟩
/-- Order isomorphism `Lifting.{v, u} PUnit ≃o Omega.{v}` for the unit proposition `PUnit`. -/
def liftingPUnitOrderIsoOmega.{v, u} : Lifting.{v, u} PUnit.{u + 1} ≃o Omega.{v} :=
  Lifting.punitOrderIsoOmega
/-- Constructive equivalence `m.isDefined.El ≃ P_U` from a maximal `m : Lifting.{v, u} P_U`. -/
def maximalElEquiv.{v, u} {P_U : Type u} [Subsingleton P_U] {m : Lifting.{v, u} P_U}
    (hm : IsMax m) : m.isDefined.El ≃ P_U :=
  ⟨m.liftValue, fun p ↦
    have hmle : m ≤ Lifting.eta p := Lifting.le_iff_exists_map.mpr
      ⟨fun _ ↦ Lifting.topEl.{v}, fun _ ↦ Subsingleton.elim _ _⟩
    ULift.up ⟨(congrArg Lifting.isDefined (le_antisymm hmle (hm hmle))).symm ▸ Omega.hold_top.{v}⟩,
   fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
/-- Constructive `SmallTypeData.{v, u} P_U` from a maximal element of `Lifting.{v, u} P_U`. -/
def smallTypeData_of_isMax_lifting.{v, u} {P_U : Type u} [Subsingleton P_U]
    {m : Lifting.{v, u} P_U} (hm : IsMax m) : SmallTypeData.{v, u} P_U :=
  ⟨m.isDefined.El, maximalElEquiv hm⟩
/-- Every maximal element of `Lifting.{v, u} P_U` is the greatest element. -/
theorem isGreatest_of_isMax_lifting.{v, u} {P_U : Type u} [Subsingleton P_U]
    {m : Lifting.{v, u} P_U} (hm : IsMax m) (l : Lifting.{v, u} P_U) : l ≤ m :=
  Lifting.le_iff_exists_map.mpr
    ⟨fun q ↦ (maximalElEquiv hm).symm (l.liftValue q), fun _ ↦ Subsingleton.elim _ _⟩
/-- Constructive greatest element `⟨Q, e⟩` of `Lifting.{v, u} P_U` from `e : Q.El ≃ P_U`. -/
def greatestLiftingOfEquiv.{v, u} {P_U : Type u} [Subsingleton P_U] (Q : Omega.{v})
    (e : Q.El ≃ P_U) : { g : Lifting.{v, u} P_U // ∀ l : Lifting.{v, u} P_U, l ≤ g } :=
  ⟨⟨Q, e⟩, fun l ↦ Lifting.le_iff_exists_map.mpr
    ⟨fun q ↦ e.symm (l.liftValue q), fun _ ↦ Subsingleton.elim _ _⟩⟩
/-- `Lifting.{v, u} P_U` has a maximal (equivalently, greatest) element iff `Small.{v} P_U`. -/
theorem maximal_iff_resize.{v, u} {P_U : Type u} [Subsingleton P_U] :
    (∃ m : Lifting.{v, u} P_U, IsMax m) ↔ Small.{v} P_U :=
  ⟨fun ⟨_, hm⟩ ↦ nonempty_smallTypeData_iff_small.mp ⟨smallTypeData_of_isMax_lifting hm⟩, fun hS ↦
    let ⟨Y, eY⟩ := nonempty_smallTypeData_iff_small.mpr hS
    let g := greatestLiftingOfEquiv (Omega.ofSubsingleton Y)
      ⟨fun q ↦ eY (Classical.choice q.down.down), fun p ↦ ULift.up ⟨⟨eY.symm p⟩⟩,
        fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
    ⟨g.1, fun _ _ ↦ g.2 _⟩⟩
/-- `Lifting.{v, u} P_U` has all `v`-infima iff `P_U` is `v`-small (`Small.{v} P_U`). -/
theorem lifting_hasAllVInfima_iff_small.{v, u} {P_U : Type u} [Subsingleton P_U] :
    HasAllVInfima.{v, max (v + 1) u} (Lifting.{v, u} P_U) ↔ Small.{v} P_U := by
  refine ⟨fun hInf ↦ ?_, fun hS I α ↦ ?_⟩
  · obtain ⟨g, hg⟩ := hInf PEmpty.{v + 1} PEmpty.elim
    exact maximal_iff_resize.mp ⟨g, fun l _ ↦ hg.2 (by rintro _ ⟨x, _⟩; exact PEmpty.elim x)⟩
  · obtain ⟨Y, eY⟩ := nonempty_smallTypeData_iff_small.mpr hS
    let R : Omega.{v} := ⟨(Omega.ofSubsingleton Y).Hold ∧ ∀ i : I, (α i).isDefined.Hold⟩
    refine ⟨⟨R, fun r ↦ eY (Classical.choice r.down.down.1)⟩, ⟨by
      rintro _ ⟨i, rfl⟩
      exact Lifting.le_iff_exists_map.mpr ⟨fun r ↦ ⟨⟨r.down.down.2 i⟩⟩,
        fun _ ↦ Subsingleton.elim _ _⟩,
      fun b hb ↦ Lifting.le_iff_exists_map.mpr
        ⟨fun pb ↦ ⟨⟨⟨⟨eY.symm (b.liftValue pb)⟩, fun i ↦ hb ⟨i, rfl⟩ pb ▸ pb.down.down⟩⟩⟩,
          fun _ ↦ Subsingleton.elim _ _⟩⟩⟩

end Papers.arxiv_2301_12405
