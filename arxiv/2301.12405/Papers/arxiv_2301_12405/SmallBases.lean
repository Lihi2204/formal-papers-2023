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

public import Papers.arxiv_2301_12405.ContinuousDcpo
public import Papers.arxiv_2301_12405.LogicAndResizing

/-!
# Small Bases, Small Compact Bases, and Predicative Algebraic Examples

Chapter 4, Sections 4.7–4.9 (`mainmatter/continuous-and-algebraic.tex`, lines 1091–1540) of
Tom de Jong, *Domain Theory in Constructive and Predicative Univalent Foundations*
(`arXiv:2301.12405v8`), formalized under standard Lean axioms.

## Source correspondence

- §4.7 (`basis-approximating`, `basis-small-way-below`, `tacitly-use-small-basis`) →
  `IsDirectedFamily.comp_equiv`, `IsSupFamily.comp_equiv`,
  `SmallBasis`, `SmallBasis.ddsetIdx`, `SmallBasis.ddsetFam`, `SmallBasis.ddsetPowerset`,
  `HasUnspecifiedSmallBasis`, `IsSmallBasisMap`, `SmallBasis.ddsetIdxEquiv`
- §4.7 (`structural-continuity-if-small-basis`, `below-in-terms-of-way-below-basis`,
  `locally-small-if-small-basis`) → `SmallBasis.toStructurallyContinuous`,
  `HasUnspecifiedSmallBasis.isContinuousVdcpo`, `SmallBasis.le_iff_forall_vWayBelow`,
  `SmallBasis.ddsetPowerset_le_iff`, `SmallBasis.locallySmallOrderData`,
  `SmallBasis.isLocallySmallOrder`, `SmallBasis.smallTypeData_vWayBelow`,
  `SmallBasis.small_vWayBelow`
- §4.7 (`nullary-interpolation-basis`, `unary-interpolation-basis`, `binary-interpolation-basis`,
  `subbasis-lemma`, `small-basis-closed-under-continuous-retracts`,
  `exponential-is-locally-small`) →
  `SmallBasis.exists_vWayBelow`, `SmallBasis.exists_vWayBelow_between`,
  `SmallBasis.exists_vWayBelow_binary`, `subbasis_lemma`, `subbasis_lemma_subtype`,
  `SmallBasis.ofSubbasis`, `SmallBasis.retract`, `HasUnspecifiedSmallBasis.ofScottRetract`,
  `SmallBasis.vScottHom_le_iff`, `SmallBasis.locallySmallOrderData_vScottHom`,
  `HasUnspecifiedSmallBasis.isLocallySmallOrder_vScottHom`
- §4.8 (`structural-algebraicity-if-small-compact-basis`, `small-and-compact-basis`) →
  `SmallCompactBasis`, `SmallCompactBasis.dsetIdx`,
  `SmallCompactBasis.dsetFam`, `SmallCompactBasis.dsetPowerset`,
  `HasUnspecifiedSmallCompactBasis`, `SmallCompactBasis.toStructurallyAlgebraic`,
  `HasUnspecifiedSmallCompactBasis.isAlgebraicVdcpo`, `SmallCompactBasis.toSmallBasis`,
  `SmallBasis.toSmallCompactBasis`, `isSmallCompactBasisMap_iff`,
  `SmallCompactBasis.exists_map_eq_of_isVCompact`
- §4.9 (`Omega-small-compact-basis`, `lifting-has-small-compact-basis`,
  `powerset-small-compact-basis`, `lifting-structurally-algebraic-but-no-small-basis`) →
  `omegaSmallCompactBasis`,
  `omegaStructurallyAlgebraic`, `isEmpty_compl_range_twoToOmega`, `liftingSmallCompactBasis`,
  `liftingStructurallyAlgebraic`, `isEmpty_compl_range_liftingBasisMap`,
  `powersetSmallCompactBasis`, `powersetStructurallyAlgebraic`, `not_injective_listToPowerset`,
  `liftingAnyStructurallyAlgebraic`, `nonempty_smallCompactBasis_lifting_iff_small`,
  `hasUnspecifiedSmallBasis_lifting_iff_small`, `lifting_subsingleton_algebraic_and_smallBasis_iff`,
  `forall_hasUnspecifiedSmallBasis_lifting_iff_propositionalResizing`

## Formalization Notes: None.
-/

@[expose] public section
namespace Papers.arxiv_2301_12405

/-! ## Reindexing helpers for directed families and suprema -/

/-- Reindexing a directed family along an equivalence `J ≃ I` preserves directedness. -/
theorem IsDirectedFamily.comp_equiv.{v₁, v₂, u} {I : Type v₁} {J : Type v₂} {P : Type u}
    [Preorder P] {α : I → P} (hα : IsDirectedFamily α) (e : J ≃ I) : IsDirectedFamily (α ∘ e) :=
  ⟨let ⟨i₀⟩ := hα.nonempty; ⟨e.symm i₀⟩, fun j₁ j₂ ↦
    let ⟨k, h₁, h₂⟩ := hα.semidirected (e j₁) (e j₂)
    ⟨e.symm k, by simpa [Function.comp] using h₁, by simpa [Function.comp] using h₂⟩⟩

/-- Reindexing a family along an equivalence `J ≃ I` preserves its least upper bound. -/
theorem IsSupFamily.comp_equiv.{v₁, v₂, u} {I : Type v₁} {J : Type v₂} {P : Type u}
    [Preorder P] {α : I → P} {x : P} (hx : IsSupFamily α x) (e : J ≃ I) : IsSupFamily (α ∘ e) x :=
  ⟨fun j ↦ hx.1 (e j), fun y hy ↦ hx.2 y fun i ↦ by simpa [Function.comp] using hy (e.symm i)⟩

/-! ## Small bases -/

/-- Specified small basis for a `v`-dcpo `D`: a `Type v` carrier `B` and map `β : B → D` equipped
with `Type v` witnesses for `VWayBelow (β b) x` whose associated family is directed with supremum
`x` for every `x : D`. -/
structure SmallBasis.{v, u} (D : Type u) [PartialOrder D] [IsVdcpo.{v} D] :
    Type (max (v + 1) u) where
  /-- Index type in `Type v` parameterizing the basis elements. -/
  Carrier : Type v
  /-- Basis evaluation map `β : Carrier → D`. -/
  map : Carrier → D
  /-- `Type v` witness family representing the proposition `VWayBelow (map b) x`. -/
  wayBelowCarrier : Carrier → D → Type v
  /-- Equivalence identifying `wayBelowCarrier b x` with `PLift (VWayBelow (map b) x)`. -/
  wayBelowEquiv : ∀ (b : Carrier) (x : D), wayBelowCarrier b x ≃ PLift (VWayBelow.{v} (map b) x)
  /-- Directedness of the canonical approximating family `(b, _) ↦ map b` for each `x : D`. -/
  directed_approx : ∀ x : D, IsDirectedFamily (fun w : Σ b : Carrier, wayBelowCarrier b x ↦ map w.1)
  /-- Supremum property `x = ⨆_{(b, _)} map b` of the basis elements way below `x`. -/
  sup_approx : ∀ x : D, IsSupFamily (fun w : Σ b : Carrier, wayBelowCarrier b x ↦ map w.1) x

/-- Propositional existence of an unspecified small basis `Trunc (SmallBasis.{v, u} D)`. -/
def HasUnspecifiedSmallBasis.{v, u} (D : Type u) [PartialOrder D] [IsVdcpo.{v} D] : Prop :=
  Nonempty (Trunc (SmallBasis.{v, u} D))
theorem hasUnspecifiedSmallBasis_def.{v, u} (D : Type u) [PartialOrder D] [IsVdcpo.{v} D] :
    HasUnspecifiedSmallBasis.{v, u} D = Nonempty (Trunc (SmallBasis.{v, u} D)) := rfl

/-- Unbundled predicate asserting that a map `β : B → D` from `B : Type v` is a small basis. -/
def IsSmallBasisMap.{v, u} {D : Type u} [PartialOrder D] [IsVdcpo.{v} D] {B : Type v}
    (β : B → D) : Prop :=
  (∀ x : D, IsDirectedFamily (fun w : { b : B // VWayBelow.{v} (β b) x } ↦ β w.1) ∧
    IsSupFamily (fun w : { b : B // VWayBelow.{v} (β b) x } ↦ β w.1) x) ∧
    ∀ (b : B) (x : D), Small.{v} (PLift (VWayBelow.{v} (β b) x))

section SmallBasisAPI
universe v u u₂
variable {D : Type u} {E : Type u₂} [PartialOrder D] [PartialOrder E]
  [IsVdcpo.{v} D] [IsVdcpo.{v} E]

theorem hasUnspecifiedSmallBasis_iff_nonempty :
    HasUnspecifiedSmallBasis.{v, u} D ↔ Nonempty (SmallBasis.{v, u} D) := nonempty_trunc_iff
theorem SmallBasis.hasUnspecifiedSmallBasis (sb : SmallBasis.{v, u} D) :
    HasUnspecifiedSmallBasis.{v, u} D := ⟨Trunc.mk sb⟩
/-- Each way-below witness type `sb.wayBelowCarrier b x` is a subsingleton. -/
instance SmallBasis.instSubsingletonWayBelowCarrier (sb : SmallBasis.{v, u} D)
    (b : sb.Carrier) (x : D) : Subsingleton (sb.wayBelowCarrier b x) :=
  (sb.wayBelowEquiv b x).injective.subsingleton
theorem SmallBasis.vWayBelow_of_carrier (sb : SmallBasis.{v, u} D) {b : sb.Carrier} {x : D}
    (w : sb.wayBelowCarrier b x) : VWayBelow.{v} (sb.map b) x := (sb.wayBelowEquiv b x w).down
/-- Encode `VWayBelow (sb.map b) x` into the `Type v` witness `sb.wayBelowCarrier b x`. -/
def SmallBasis.carrierOfVWayBelow (sb : SmallBasis.{v, u} D) {b : sb.Carrier} {x : D}
    (h : VWayBelow.{v} (sb.map b) x) : sb.wayBelowCarrier b x := (sb.wayBelowEquiv b x).symm ⟨h⟩
@[simp] theorem SmallBasis.nonempty_wayBelowCarrier_iff (sb : SmallBasis.{v, u} D)
    (b : sb.Carrier) (x : D) : Nonempty (sb.wayBelowCarrier b x) ↔ VWayBelow.{v} (sb.map b) x :=
  (sb.wayBelowEquiv b x).nonempty_congr.trans ⟨fun ⟨⟨h⟩⟩ ↦ h, fun h ↦ ⟨⟨h⟩⟩⟩
/-- Constructive `v`-smallness witness for `PLift (VWayBelow (sb.map b) x)`. -/
def SmallBasis.smallTypeData_vWayBelow_map (sb : SmallBasis.{v, u} D) (b : sb.Carrier) (x : D) :
    SmallTypeData.{v, 0} (PLift (VWayBelow.{v} (sb.map b) x)) :=
  ⟨sb.wayBelowCarrier b x, sb.wayBelowEquiv b x⟩
theorem SmallBasis.small_vWayBelow_map (sb : SmallBasis.{v, u} D) (b : sb.Carrier) (x : D) :
    Small.{v} (PLift (VWayBelow.{v} (sb.map b) x)) :=
  nonempty_smallTypeData_iff_small.mp ⟨sb.smallTypeData_vWayBelow_map b x⟩
/-- Small index type `Σ b : sb.Carrier, sb.wayBelowCarrier b x` in `Type v`. -/
def SmallBasis.ddsetIdx (sb : SmallBasis.{v, u} D) (x : D) : Type v :=
  Σ b : sb.Carrier, sb.wayBelowCarrier b x
theorem SmallBasis.ddsetIdx_def (sb : SmallBasis.{v, u} D) (x : D) :
    sb.ddsetIdx x = Σ b : sb.Carrier, sb.wayBelowCarrier b x := rfl
/-- Canonical approximating family `sb.ddsetIdx x → D` sending `(b, _) ↦ sb.map b`. -/
def SmallBasis.ddsetFam (sb : SmallBasis.{v, u} D) (x : D) : sb.ddsetIdx x → D := fun w ↦ sb.map w.1
@[simp] theorem SmallBasis.ddsetFam_apply (sb : SmallBasis.{v, u} D) (x : D) (w : sb.ddsetIdx x) :
    sb.ddsetFam x w = sb.map w.1 := rfl
/-- Equivalence identifying `sb.ddsetIdx x` with `{ b : sb.Carrier // VWayBelow (sb.map b) x }`. -/
def SmallBasis.ddsetIdxEquiv (sb : SmallBasis.{v, u} D) (x : D) :
    sb.ddsetIdx x ≃ { b : sb.Carrier // VWayBelow.{v} (sb.map b) x } :=
  ⟨fun w ↦ ⟨w.1, sb.vWayBelow_of_carrier w.2⟩, fun w ↦ ⟨w.1, sb.carrierOfVWayBelow w.2⟩,
   fun ⟨b, r⟩ ↦ congrArg (Sigma.mk b) (Subsingleton.elim _ r), fun ⟨_, _⟩ ↦ rfl⟩
@[simp] theorem SmallBasis.ddsetIdxEquiv_fst (sb : SmallBasis.{v, u} D) (x : D)
    (w : sb.ddsetIdx x) : (sb.ddsetIdxEquiv x w).1 = w.1 := rfl
@[simp] theorem SmallBasis.ddsetIdxEquiv_symm_fst (sb : SmallBasis.{v, u} D) (x : D)
    (w : { b : sb.Carrier // VWayBelow.{v} (sb.map b) x }) :
    ((sb.ddsetIdxEquiv x).symm w).1 = w.1 := rfl
theorem SmallBasis.isDirectedFamily_ddsetFam (sb : SmallBasis.{v, u} D) (x : D) :
    IsDirectedFamily (sb.ddsetFam x) := sb.directed_approx x
theorem SmallBasis.isSupFamily_ddsetFam (sb : SmallBasis.{v, u} D) (x : D) :
    IsSupFamily (sb.ddsetFam x) x := sb.sup_approx x
@[simp] theorem SmallBasis.dirSup_ddsetFam (sb : SmallBasis.{v, u} D) (x : D) :
    dirSup (sb.ddsetFam x) (sb.isDirectedFamily_ddsetFam x) = x :=
  IsSupFamily.dirSup_eq (sb.isDirectedFamily_ddsetFam x) (sb.isSupFamily_ddsetFam x)
theorem SmallBasis.vWayBelow_ddsetFam (sb : SmallBasis.{v, u} D) (x : D) (w : sb.ddsetIdx x) :
    VWayBelow.{v} (sb.ddsetFam x w) x := sb.vWayBelow_of_carrier w.2
/-- `v`-powerset representation `b ↦ Omega.ofSubsingleton (sb.wayBelowCarrier b x)`. -/
def SmallBasis.ddsetPowerset (sb : SmallBasis.{v, u} D) (x : D) : Powerset.{v, v} sb.Carrier :=
  fun b ↦ Omega.ofSubsingleton (sb.wayBelowCarrier b x)
theorem SmallBasis.ddsetPowerset_def (sb : SmallBasis.{v, u} D) (x : D) (b : sb.Carrier) :
    sb.ddsetPowerset x b = Omega.ofSubsingleton (sb.wayBelowCarrier b x) := rfl
@[simp] theorem SmallBasis.hold_ddsetPowerset (sb : SmallBasis.{v, u} D) (x : D)
    (b : sb.Carrier) : (sb.ddsetPowerset x b).Hold ↔ VWayBelow.{v} (sb.map b) x :=
  (Omega.hold_ofSubsingleton (sb.wayBelowCarrier b x)).trans (sb.nonempty_wayBelowCarrier_iff b x)
theorem SmallBasis.ddsetPowerset_monotone (sb : SmallBasis.{v, u} D) :
    Monotone sb.ddsetPowerset := fun x y hxy b hbx ↦
  (sb.hold_ddsetPowerset y b).mpr (((sb.hold_ddsetPowerset x b).mp hbx).trans_le hxy)
theorem SmallBasis.isSmallBasisMap (sb : SmallBasis.{v, u} D) : IsSmallBasisMap.{v} sb.map :=
  ⟨fun x ↦ ⟨(sb.directed_approx x).comp_equiv (sb.ddsetIdxEquiv x).symm,
      (sb.sup_approx x).comp_equiv (sb.ddsetIdxEquiv x).symm⟩, sb.small_vWayBelow_map⟩
/-- Construct a `SmallBasis` from explicit `SmallTypeData` witnesses and subtype approximation. -/
def SmallBasis.ofSmallTypeData {B : Type v} (β : B → D)
    (hw : ∀ (b : B) (x : D), SmallTypeData.{v, 0} (PLift (VWayBelow.{v} (β b) x)))
    (hdir : ∀ x : D, IsDirectedFamily (fun w : { b : B // VWayBelow.{v} (β b) x } ↦ β w.1))
    (hsup : ∀ x : D, IsSupFamily (fun w : { b : B // VWayBelow.{v} (β b) x } ↦ β w.1) x) :
    SmallBasis.{v, u} D :=
  let e : ∀ x : D, (Σ b : B, (hw b x).1) ≃ { b : B // VWayBelow.{v} (β b) x } := fun x ↦
    have _ : ∀ b : B, Subsingleton (hw b x).1 := fun b ↦ (hw b x).2.injective.subsingleton
    ⟨fun w ↦ ⟨w.1, ((hw w.1 x).2 w.2).down⟩, fun w ↦ ⟨w.1, (hw w.1 x).2.symm ⟨w.2⟩⟩,
     fun ⟨b, r⟩ ↦ congrArg (Sigma.mk b) (Subsingleton.elim _ r), fun ⟨_, _⟩ ↦ rfl⟩
  ⟨B, β, fun b x ↦ (hw b x).1, fun b x ↦ (hw b x).2,
   fun x ↦ (hdir x).comp_equiv (e x), fun x ↦ (hsup x).comp_equiv (e x)⟩
/-- Construct a `SmallBasis` from an unbundled `IsSmallBasisMap` proof. -/
noncomputable def SmallBasis.ofIsSmallBasisMap {B : Type v} {β : B → D}
    (h : IsSmallBasisMap.{v} β) : SmallBasis.{v, u} D :=
  SmallBasis.ofSmallTypeData β
    (fun b x ↦ Classical.choice (nonempty_smallTypeData_iff_small.mpr (h.2 b x)))
    (fun x ↦ (h.1 x).1) (fun x ↦ (h.1 x).2)

/-- Equipping a `v`-dcpo `D` with a `SmallBasis` makes `D` structurally continuous. -/
def SmallBasis.toStructurallyContinuous (sb : SmallBasis.{v, u} D) :
    StructurallyContinuous.{v, u} D where
  approx x := ⟨sb.ddsetIdx x, sb.ddsetFam x, sb.directed_approx x⟩
  isApprox x := ⟨sb.vWayBelow_ddsetFam x, sb.sup_approx x⟩
@[simp] theorem SmallBasis.toStructurallyContinuous_idx (sb : SmallBasis.{v, u} D) (x : D) :
    (sb.toStructurallyContinuous.approx x).Idx = sb.ddsetIdx x := rfl
@[simp] theorem SmallBasis.toStructurallyContinuous_fam (sb : SmallBasis.{v, u} D) (x : D) :
    (sb.toStructurallyContinuous.approx x).fam = sb.ddsetFam x := rfl
/-- Any `v`-dcpo with an unspecified small basis is continuous (proved via `Trunc.map`). -/
theorem HasUnspecifiedSmallBasis.isContinuousVdcpo (h : HasUnspecifiedSmallBasis.{v, u} D) :
    IsContinuousVdcpo.{v, u} D := let ⟨t⟩ := h; ⟨Trunc.map SmallBasis.toStructurallyContinuous t⟩

/-- In a `v`-dcpo with a small basis `sb`, `x ≤ y` holds iff every basis element way below `x` is
way below `y`. -/
theorem SmallBasis.le_iff_forall_vWayBelow (sb : SmallBasis.{v, u} D) {x y : D} :
    x ≤ y ↔ ∀ b : sb.Carrier, VWayBelow.{v} (sb.map b) x → VWayBelow.{v} (sb.map b) y :=
  ⟨fun hxy _ hbx ↦ hbx.trans_le hxy,
   fun h ↦ (sb.sup_approx x).2 y fun w ↦ (h w.1 (sb.vWayBelow_of_carrier w.2)).le⟩
theorem SmallBasis.ddsetPowerset_le_iff (sb : SmallBasis.{v, u} D) {x y : D} :
    sb.ddsetPowerset x ≤ sb.ddsetPowerset y ↔ x ≤ y := by
  rw [Powerset.le_iff, sb.le_iff_forall_vWayBelow]
  exact forall_congr' fun b ↦ by rw [sb.hold_ddsetPowerset, sb.hold_ddsetPowerset]
theorem SmallBasis.ddsetPowerset_injective (sb : SmallBasis.{v, u} D) :
    Function.Injective sb.ddsetPowerset := fun _ _ h ↦
  le_antisymm (sb.ddsetPowerset_le_iff.mp h.le) (sb.ddsetPowerset_le_iff.mp h.ge)

/-- Constructive `LocallySmallOrderData.{v, u} D` induced by a `SmallBasis`. -/
def SmallBasis.locallySmallOrderData (sb : SmallBasis.{v, u} D) :
    LocallySmallOrderData.{v, u} D := fun x y ↦
  ⟨∀ b : sb.Carrier, sb.wayBelowCarrier b x → sb.wayBelowCarrier b y,
   ⟨fun φ ↦ ⟨sb.le_iff_forall_vWayBelow.mpr fun b hbx ↦
      sb.vWayBelow_of_carrier (φ b (sb.carrierOfVWayBelow hbx))⟩,
    fun h _ w ↦ sb.carrierOfVWayBelow ((sb.vWayBelow_of_carrier w).trans_le h.down),
    fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩
/-- Every `v`-dcpo equipped with a small basis has locally `v`-small order. -/
theorem SmallBasis.isLocallySmallOrder (sb : SmallBasis.{v, u} D) : IsLocallySmallOrder.{v, u} D :=
  (nonempty_locallySmallOrderData_iff D).mp ⟨sb.locallySmallOrderData⟩
theorem HasUnspecifiedSmallBasis.isLocallySmallOrder (h : HasUnspecifiedSmallBasis.{v, u} D) :
    IsLocallySmallOrder.{v, u} D :=
  let ⟨sb⟩ := hasUnspecifiedSmallBasis_iff_nonempty.mp h; sb.isLocallySmallOrder
/-- Every way-below proposition `VWayBelow x y` on a `v`-dcpo with a small basis is `v`-small. -/
theorem SmallBasis.small_vWayBelow (sb : SmallBasis.{v, u} D) (x y : D) :
    Small.{v} (PLift (VWayBelow.{v} x y)) :=
  sb.toStructurallyContinuous.isLocallySmallOrder_iff_vWayBelow_small.mp sb.isLocallySmallOrder x y
/-- Explicit `SmallTypeData.{v, 0}` witness for `PLift (VWayBelow x y)` from a small basis. -/
noncomputable def SmallBasis.smallTypeData_vWayBelow (sb : SmallBasis.{v, u} D) (x y : D) :
    SmallTypeData.{v, 0} (PLift (VWayBelow.{v} x y)) :=
  Classical.choice (nonempty_smallTypeData_iff_small.mpr (sb.small_vWayBelow x y))
theorem HasUnspecifiedSmallBasis.small_vWayBelow (h : HasUnspecifiedSmallBasis.{v, u} D)
    (x y : D) : Small.{v} (PLift (VWayBelow.{v} x y)) :=
  let ⟨sb⟩ := hasUnspecifiedSmallBasis_iff_nonempty.mp h; sb.small_vWayBelow x y

theorem SmallBasis.vWayBelow_iff_exists_le_map (sb : SmallBasis.{v, u} D) {x y : D} :
    VWayBelow.{v} x y ↔ ∃ b : sb.Carrier, x ≤ sb.map b ∧ VWayBelow.{v} (sb.map b) y :=
  sb.toStructurallyContinuous.vWayBelow_iff_exists_le_approx.trans
    ⟨fun ⟨w, hw⟩ ↦ ⟨w.1, hw, sb.vWayBelow_of_carrier w.2⟩,
     fun ⟨b, hxb, hby⟩ ↦ ⟨⟨b, sb.carrierOfVWayBelow hby⟩, hxb⟩⟩
/-- Nullary interpolation in the basis: for every `x : D`, some `sb.map b` is way below `x`. -/
theorem SmallBasis.exists_vWayBelow (sb : SmallBasis.{v, u} D) (x : D) :
    ∃ b : sb.Carrier, VWayBelow.{v} (sb.map b) x :=
  let ⟨w⟩ := (sb.directed_approx x).nonempty; ⟨w.1, sb.vWayBelow_of_carrier w.2⟩
/-- Unary interpolation in the basis: if `VWayBelow x y`, some `sb.map b` interpolates between `x`
and `y`. -/
theorem SmallBasis.exists_vWayBelow_between (sb : SmallBasis.{v, u} D) {x y : D}
    (hxy : VWayBelow.{v} x y) :
    ∃ b : sb.Carrier, VWayBelow.{v} x (sb.map b) ∧ VWayBelow.{v} (sb.map b) y := by
  obtain ⟨d, hxd, hdy⟩ := sb.toStructurallyContinuous.exists_vWayBelow_between hxy
  obtain ⟨b, hdb, hby⟩ := sb.vWayBelow_iff_exists_le_map.mp hdy
  exact ⟨b, hxd.trans_le hdb, hby⟩
/-- Binary interpolation in the basis: if `VWayBelow x z` and `VWayBelow y z`, some `sb.map b`
lies way above `x` and `y` and way below `z`. -/
theorem SmallBasis.exists_vWayBelow_binary (sb : SmallBasis.{v, u} D) {x y z : D}
    (hxz : VWayBelow.{v} x z) (hyz : VWayBelow.{v} y z) :
    ∃ b : sb.Carrier,
      VWayBelow.{v} x (sb.map b) ∧ VWayBelow.{v} y (sb.map b) ∧ VWayBelow.{v} (sb.map b) z := by
  obtain ⟨d, hxd, hyd, hdz⟩ := sb.toStructurallyContinuous.exists_vWayBelow_binary hxz hyz
  obtain ⟨b, hdb, hbz⟩ := sb.vWayBelow_iff_exists_le_map.mp hdz
  exact ⟨b, hxd.trans_le hdb, hyd.trans_le hdb, hbz⟩

/-- Subbasis criterion: if `σ : I → Σ b : B, W b` (with `I : Type v` and each `W b` witnessing
`VWayBelow (β b) x`) has directed composite `i ↦ β (σ i).1` with supremum `x`, then the full family
`(b, _) ↦ β b` is also directed with supremum `x`. -/
theorem subbasis_lemma.{uB, uW} {B : Type uB} {W : B → Type uW} {x : D} (β : B → D)
    (hW : ∀ b : B, W b → VWayBelow.{v} (β b) x) {I : Type v} (σ : I → Σ b : B, W b)
    (hdir : IsDirectedFamily (fun i : I ↦ β (σ i).1))
    (hsup : IsSupFamily (fun i : I ↦ β (σ i).1) x) :
    IsDirectedFamily (fun w : Σ b : B, W b ↦ β w.1) ∧
      IsSupFamily (fun w : Σ b : B, W b ↦ β w.1) x := by
  refine ⟨⟨let ⟨i₀⟩ := hdir.nonempty; ⟨σ i₀⟩, fun w₁ w₂ ↦ ?_⟩,
    ⟨fun w ↦ (hW w.1 w.2).le, fun y hy ↦ hsup.2 y fun i ↦ hy (σ i)⟩⟩
  have hsup_eq : x ≤ dirSup (fun i : I ↦ β (σ i).1) hdir := (IsSupFamily.dirSup_eq hdir hsup).ge
  obtain ⟨i₁, hi₁⟩ := (hW w₁.1 w₁.2) (fun i : I ↦ β (σ i).1) hdir hsup_eq
  obtain ⟨i₂, hi₂⟩ := (hW w₂.1 w₂.2) (fun i : I ↦ β (σ i).1) hdir hsup_eq
  obtain ⟨i, h₁, h₂⟩ := hdir.semidirected i₁ i₂
  exact ⟨σ i, hi₁.trans h₁, hi₂.trans h₂⟩
theorem subbasis_lemma_subtype.{uB} {B : Type uB} {x : D} (β : B → D) {I : Type v}
    (σ : I → { b : B // VWayBelow.{v} (β b) x })
    (hdir : IsDirectedFamily (fun i : I ↦ β (σ i).1))
    (hsup : IsSupFamily (fun i : I ↦ β (σ i).1) x) :
    IsDirectedFamily (fun w : { b : B // VWayBelow.{v} (β b) x } ↦ β w.1) ∧
      IsSupFamily (fun w : { b : B // VWayBelow.{v} (β b) x } ↦ β w.1) x := by
  have h := subbasis_lemma β (W := fun b ↦ PLift (VWayBelow.{v} (β b) x)) (fun _ w ↦ w.down)
    (fun i ↦ ⟨(σ i).1, ⟨(σ i).2⟩⟩) hdir hsup
  let e : { b : B // VWayBelow.{v} (β b) x } ≃ Σ b : B, PLift (VWayBelow.{v} (β b) x) :=
    ⟨fun w ↦ ⟨w.1, ⟨w.2⟩⟩, fun w ↦ ⟨w.1, w.2.down⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, ⟨_⟩⟩ ↦ rfl⟩
  exact ⟨h.1.comp_equiv e, h.2.comp_equiv e⟩
/-- Construct a `SmallBasis` from explicit `wayBelowCarrier` data and a `Type v`-indexed subbasis
family `σ x : I x → Σ b : B, wayBelowCarrier b x` per element `x : D`. -/
def SmallBasis.ofSubbasis {B : Type v} (β : B → D) (wayBelowCarrier : B → D → Type v)
    (wayBelowEquiv : ∀ (b : B) (x : D), wayBelowCarrier b x ≃ PLift (VWayBelow.{v} (β b) x))
    (I : D → Type v) (σ : ∀ x : D, I x → Σ b : B, wayBelowCarrier b x)
    (hdir : ∀ x : D, IsDirectedFamily (fun i : I x ↦ β (σ x i).1))
    (hsup : ∀ x : D, IsSupFamily (fun i : I x ↦ β (σ x i).1) x) : SmallBasis.{v, u} D where
  Carrier := B; map := β; wayBelowCarrier := wayBelowCarrier; wayBelowEquiv := wayBelowEquiv
  directed_approx x :=
    (subbasis_lemma β (fun b w ↦ (wayBelowEquiv b x w).down) (σ x) (hdir x) (hsup x)).1
  sup_approx x :=
    (subbasis_lemma β (fun b w ↦ (wayBelowEquiv b x w).down) (σ x) (hdir x) (hsup x)).2
/-- Construct a `SmallBasis` from propositional `Small.{v}` way-below witnesses and a `Type v`
subbasis family `σ x : I x → { b : B // VWayBelow (β b) x }` per element `x : D`. -/
noncomputable def SmallBasis.ofSubbasisSmall {B : Type v} (β : B → D)
    (hsmall : ∀ (b : B) (x : D), Small.{v} (PLift (VWayBelow.{v} (β b) x)))
    (I : D → Type v) (σ : ∀ x : D, I x → { b : B // VWayBelow.{v} (β b) x })
    (hdir : ∀ x : D, IsDirectedFamily (fun i : I x ↦ β (σ x i).1))
    (hsup : ∀ x : D, IsSupFamily (fun i : I x ↦ β (σ x i).1) x) : SmallBasis.{v, u} D :=
  SmallBasis.ofIsSmallBasisMap ⟨fun x ↦ subbasis_lemma_subtype β (σ x) (hdir x) (hsup x), hsmall⟩

/-- Closure of small bases under Scott continuous retracts: given `sr : VScottRetract D E` and
`sb : SmallBasis E`, `sr.ret ∘ sb.map` forms a small basis for `D`. -/
noncomputable def SmallBasis.retract (sb : SmallBasis.{v, u₂} E)
    (sr : VScottRetract.{v} D E) : SmallBasis.{v, u} D :=
  have hlsD := isLocallySmallOrder_of_scottRetract sr sb.isLocallySmallOrder
  let scD := StructurallyContinuous.ofScottRetract sr sb.toStructurallyContinuous
  have hsmallD : ∀ (b : sb.Carrier) (x : D),
      Small.{v} (PLift (VWayBelow.{v} ((sr.ret ∘ sb.map) b) x)) :=
    fun b x ↦ scD.isLocallySmallOrder_iff_vWayBelow_small.mp hlsD ((sr.ret ∘ sb.map) b) x
  let hw : ∀ (b : sb.Carrier) (x : D),
      SmallTypeData.{v, 0} (PLift (VWayBelow.{v} ((sr.ret ∘ sb.map) b) x)) :=
    fun b x ↦ Classical.choice (nonempty_smallTypeData_iff_small.mpr (hsmallD b x))
  SmallBasis.ofSubbasis (sr.ret ∘ sb.map) (fun b x ↦ (hw b x).1) (fun b x ↦ (hw b x).2)
    (fun x ↦ sb.ddsetIdx (sr.sec x))
    (fun x w ↦ ⟨w.1, (hw w.1 x).2.symm ⟨sr.vWayBelow_ret (sb.vWayBelow_of_carrier w.2)⟩⟩)
    (fun x ↦ (sb.directed_approx (sr.sec x)).comp_monotone sr.ret.monotone)
    (fun x ↦ by
      have hcont := sr.ret.continuous (sb.ddsetFam (sr.sec x)) (sb.directed_approx (sr.sec x))
      rwa [sb.dirSup_ddsetFam (sr.sec x), sr.ret_sec x] at hcont)
@[simp] theorem SmallBasis.retract_carrier (sb : SmallBasis.{v, u₂} E)
    (sr : VScottRetract.{v} D E) : (sb.retract sr).Carrier = sb.Carrier := rfl
@[simp] theorem SmallBasis.retract_map (sb : SmallBasis.{v, u₂} E)
    (sr : VScottRetract.{v} D E) : (sb.retract sr).map = sr.ret ∘ sb.map := rfl
@[simp] theorem SmallBasis.retract_map_apply (sb : SmallBasis.{v, u₂} E)
    (sr : VScottRetract.{v} D E) (b : sb.Carrier) : (sb.retract sr).map b = sr.ret (sb.map b) := rfl
theorem HasUnspecifiedSmallBasis.ofScottRetract (sr : VScottRetract.{v} D E)
    (hE : HasUnspecifiedSmallBasis.{v, u₂} E) : HasUnspecifiedSmallBasis.{v, u} D :=
  let ⟨t⟩ := hE; ⟨Trunc.map (fun sb ↦ sb.retract sr) t⟩

/-- Pointwise order on `VScottHom D E` is determined by values on any small basis of `D`. -/
theorem SmallBasis.vScottHom_le_iff (sb : SmallBasis.{v, u} D) {f g : VScottHom.{v} D E} :
    f ≤ g ↔ ∀ b : sb.Carrier, f (sb.map b) ≤ g (sb.map b) := by
  refine ⟨fun hfg b ↦ hfg (sb.map b), fun h x ↦ ?_⟩
  rw [← sb.dirSup_ddsetFam x, f.map_dirSup (sb.ddsetFam x) (sb.directed_approx x)]
  exact dirSup_le _ _ fun w ↦
    (h w.1).trans (g.monotone ((sb.vWayBelow_of_carrier w.2).le.trans (sb.dirSup_ddsetFam x).ge))
/-- Constructive `LocallySmallOrderData` for `VScottHom D E` from `SmallBasis D` and
`LocallySmallOrderData E`. -/
def SmallBasis.locallySmallOrderData_vScottHom (sb : SmallBasis.{v, u} D)
    (lsE : LocallySmallOrderData.{v, u₂} E) :
    LocallySmallOrderData.{v, max u u₂} (VScottHom.{v} D E) := fun f g ↦
  have _ : ∀ b : sb.Carrier, Subsingleton (lsE (f (sb.map b)) (g (sb.map b))).1 :=
    fun b ↦ (lsE (f (sb.map b)) (g (sb.map b))).2.injective.subsingleton
  ⟨∀ b : sb.Carrier, (lsE (f (sb.map b)) (g (sb.map b))).1,
   ⟨fun φ ↦ ⟨sb.vScottHom_le_iff.mpr fun b ↦ ((lsE _ _).2 (φ b)).down⟩,
    fun h b ↦ (lsE _ _).2.symm ⟨h.down (sb.map b)⟩,
    fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩
theorem SmallBasis.isLocallySmallOrder_vScottHom (sb : SmallBasis.{v, u} D)
    (hE : IsLocallySmallOrder.{v, u₂} E) :
    IsLocallySmallOrder.{v, max u u₂} (VScottHom.{v} D E) :=
  let ⟨lsE⟩ := (nonempty_locallySmallOrderData_iff E).mpr hE
  (nonempty_locallySmallOrderData_iff (VScottHom.{v} D E)).mp
    ⟨sb.locallySmallOrderData_vScottHom lsE⟩
/-- If `D` has an unspecified small basis and `E` is locally `v`-small, then `VScottHom D E` is
locally `v`-small. -/
theorem HasUnspecifiedSmallBasis.isLocallySmallOrder_vScottHom
    (hD : HasUnspecifiedSmallBasis.{v, u} D) (hE : IsLocallySmallOrder.{v, u₂} E) :
    IsLocallySmallOrder.{v, max u u₂} (VScottHom.{v} D E) :=
  let ⟨sb⟩ := hasUnspecifiedSmallBasis_iff_nonempty.mp hD; sb.isLocallySmallOrder_vScottHom hE
end SmallBasisAPI

/-! ## Small compact bases -/

/-- Specified small compact basis for a `v`-dcpo `D`: a `Type v` carrier `B` and `v`-compact map
`β : B → D` equipped with `Type v` witnesses for `β b ≤ x` whose associated family is directed
with supremum `x` for every `x : D`. -/
structure SmallCompactBasis.{v, u} (D : Type u) [PartialOrder D] [IsVdcpo.{v} D] :
    Type (max (v + 1) u) where
  /-- Index type in `Type v` parameterizing the compact basis elements. -/
  Carrier : Type v
  /-- Basis evaluation map `β : Carrier → D`. -/
  map : Carrier → D
  /-- Every basis element `map b` is `v`-compact in `D`. -/
  compact_map : ∀ b : Carrier, IsVCompact.{v} (map b)
  /-- `Type v` witness family representing the order relation `map b ≤ x`. -/
  leCarrier : Carrier → D → Type v
  /-- Equivalence identifying `leCarrier b x` with `PLift (map b ≤ x)`. -/
  leEquiv : ∀ (b : Carrier) (x : D), leCarrier b x ≃ PLift (map b ≤ x)
  /-- Directedness of the canonical compact family `(b, _) ↦ map b` below `x`. -/
  directed_below : ∀ x : D, IsDirectedFamily (fun w : Σ b : Carrier, leCarrier b x ↦ map w.1)
  /-- Supremum property `x = ⨆_{(b, _)} map b` of the compact basis elements below `x`. -/
  sup_below : ∀ x : D, IsSupFamily (fun w : Σ b : Carrier, leCarrier b x ↦ map w.1) x

/-- Propositional existence of an unspecified small compact basis `Trunc (SmallCompactBasis D)`. -/
def HasUnspecifiedSmallCompactBasis.{v, u} (D : Type u) [PartialOrder D] [IsVdcpo.{v} D] : Prop :=
  Nonempty (Trunc (SmallCompactBasis.{v, u} D))
theorem hasUnspecifiedSmallCompactBasis_def.{v, u} (D : Type u) [PartialOrder D] [IsVdcpo.{v} D] :
    HasUnspecifiedSmallCompactBasis.{v, u} D = Nonempty (Trunc (SmallCompactBasis.{v, u} D)) := rfl

/-- Unbundled predicate asserting that `β : B → D` (`B : Type v`) is a small compact basis. -/
def IsSmallCompactBasisMap.{v, u} {D : Type u} [PartialOrder D] [IsVdcpo.{v} D] {B : Type v}
    (β : B → D) : Prop :=
  (∀ b : B, IsVCompact.{v} (β b)) ∧
    (∀ x : D, IsDirectedFamily (fun w : { b : B // β b ≤ x } ↦ β w.1) ∧
      IsSupFamily (fun w : { b : B // β b ≤ x } ↦ β w.1) x) ∧
    ∀ (b : B) (x : D), Small.{v} (PLift (β b ≤ x))

section SmallCompactBasisAPI
universe v u
variable {D : Type u} [PartialOrder D] [IsVdcpo.{v} D]

theorem hasUnspecifiedSmallCompactBasis_iff_nonempty :
    HasUnspecifiedSmallCompactBasis.{v, u} D ↔ Nonempty (SmallCompactBasis.{v, u} D) :=
  nonempty_trunc_iff
theorem SmallCompactBasis.hasUnspecifiedSmallCompactBasis (scb : SmallCompactBasis.{v, u} D) :
    HasUnspecifiedSmallCompactBasis.{v, u} D := ⟨Trunc.mk scb⟩
/-- Each order witness type `scb.leCarrier b x` is a subsingleton. -/
instance SmallCompactBasis.instSubsingletonLeCarrier (scb : SmallCompactBasis.{v, u} D)
    (b : scb.Carrier) (x : D) : Subsingleton (scb.leCarrier b x) :=
  (scb.leEquiv b x).injective.subsingleton
theorem SmallCompactBasis.le_of_carrier (scb : SmallCompactBasis.{v, u} D) {b : scb.Carrier}
    {x : D} (w : scb.leCarrier b x) : scb.map b ≤ x := (scb.leEquiv b x w).down
/-- Encode `scb.map b ≤ x` into the `Type v` witness `scb.leCarrier b x`. -/
def SmallCompactBasis.carrierOfLe (scb : SmallCompactBasis.{v, u} D) {b : scb.Carrier} {x : D}
    (h : scb.map b ≤ x) : scb.leCarrier b x := (scb.leEquiv b x).symm ⟨h⟩
@[simp] theorem SmallCompactBasis.nonempty_leCarrier_iff (scb : SmallCompactBasis.{v, u} D)
    (b : scb.Carrier) (x : D) : Nonempty (scb.leCarrier b x) ↔ scb.map b ≤ x :=
  (scb.leEquiv b x).nonempty_congr.trans ⟨fun ⟨⟨h⟩⟩ ↦ h, fun h ↦ ⟨⟨h⟩⟩⟩
/-- Small index type `Σ b : scb.Carrier, scb.leCarrier b x` in `Type v`. -/
def SmallCompactBasis.dsetIdx (scb : SmallCompactBasis.{v, u} D) (x : D) : Type v :=
  Σ b : scb.Carrier, scb.leCarrier b x
theorem SmallCompactBasis.dsetIdx_def (scb : SmallCompactBasis.{v, u} D) (x : D) :
    scb.dsetIdx x = Σ b : scb.Carrier, scb.leCarrier b x := rfl
/-- Canonical compact approximating family `scb.dsetIdx x → D` sending `(b, _) ↦ scb.map b`. -/
def SmallCompactBasis.dsetFam (scb : SmallCompactBasis.{v, u} D) (x : D) : scb.dsetIdx x → D :=
  fun w ↦ scb.map w.1
@[simp] theorem SmallCompactBasis.dsetFam_apply (scb : SmallCompactBasis.{v, u} D) (x : D)
    (w : scb.dsetIdx x) : scb.dsetFam x w = scb.map w.1 := rfl
/-- Equivalence identifying `scb.dsetIdx x` with `{ b : scb.Carrier // scb.map b ≤ x }`. -/
def SmallCompactBasis.dsetIdxEquiv (scb : SmallCompactBasis.{v, u} D) (x : D) :
    scb.dsetIdx x ≃ { b : scb.Carrier // scb.map b ≤ x } :=
  ⟨fun w ↦ ⟨w.1, scb.le_of_carrier w.2⟩, fun w ↦ ⟨w.1, scb.carrierOfLe w.2⟩,
   fun ⟨b, r⟩ ↦ congrArg (Sigma.mk b) (Subsingleton.elim _ r), fun ⟨_, _⟩ ↦ rfl⟩
theorem SmallCompactBasis.isDirectedFamily_dsetFam (scb : SmallCompactBasis.{v, u} D) (x : D) :
    IsDirectedFamily (scb.dsetFam x) := scb.directed_below x
theorem SmallCompactBasis.isSupFamily_dsetFam (scb : SmallCompactBasis.{v, u} D) (x : D) :
    IsSupFamily (scb.dsetFam x) x := scb.sup_below x
@[simp] theorem SmallCompactBasis.dirSup_dsetFam (scb : SmallCompactBasis.{v, u} D) (x : D) :
    dirSup (scb.dsetFam x) (scb.isDirectedFamily_dsetFam x) = x :=
  IsSupFamily.dirSup_eq (scb.isDirectedFamily_dsetFam x) (scb.isSupFamily_dsetFam x)
/-- `v`-powerset representation `b ↦ Omega.ofSubsingleton (scb.leCarrier b x)`. -/
def SmallCompactBasis.dsetPowerset (scb : SmallCompactBasis.{v, u} D) (x : D) :
    Powerset.{v, v} scb.Carrier := fun b ↦ Omega.ofSubsingleton (scb.leCarrier b x)
theorem SmallCompactBasis.dsetPowerset_def (scb : SmallCompactBasis.{v, u} D) (x : D)
    (b : scb.Carrier) : scb.dsetPowerset x b = Omega.ofSubsingleton (scb.leCarrier b x) := rfl
@[simp] theorem SmallCompactBasis.hold_dsetPowerset (scb : SmallCompactBasis.{v, u} D) (x : D)
    (b : scb.Carrier) : (scb.dsetPowerset x b).Hold ↔ scb.map b ≤ x :=
  (Omega.hold_ofSubsingleton (scb.leCarrier b x)).trans (scb.nonempty_leCarrier_iff b x)
/-- Construct a `SmallCompactBasis` from explicit `SmallTypeData` order witnesses and subtype
directedness/supremum proofs. -/
def SmallCompactBasis.ofSmallTypeData {B : Type v} (β : B → D)
    (hc : ∀ b : B, IsVCompact.{v} (β b))
    (hl : ∀ (b : B) (x : D), SmallTypeData.{v, 0} (PLift (β b ≤ x)))
    (hdir : ∀ x : D, IsDirectedFamily (fun w : { b : B // β b ≤ x } ↦ β w.1))
    (hsup : ∀ x : D, IsSupFamily (fun w : { b : B // β b ≤ x } ↦ β w.1) x) :
    SmallCompactBasis.{v, u} D :=
  let e : ∀ x : D, (Σ b : B, (hl b x).1) ≃ { b : B // β b ≤ x } := fun x ↦
    have _ : ∀ b : B, Subsingleton (hl b x).1 := fun b ↦ (hl b x).2.injective.subsingleton
    ⟨fun w ↦ ⟨w.1, ((hl w.1 x).2 w.2).down⟩, fun w ↦ ⟨w.1, (hl w.1 x).2.symm ⟨w.2⟩⟩,
     fun ⟨b, r⟩ ↦ congrArg (Sigma.mk b) (Subsingleton.elim _ r), fun ⟨_, _⟩ ↦ rfl⟩
  ⟨B, β, hc, fun b x ↦ (hl b x).1, fun b x ↦ (hl b x).2,
   fun x ↦ (hdir x).comp_equiv (e x), fun x ↦ (hsup x).comp_equiv (e x)⟩
/-- Construct a `SmallCompactBasis` from `LocallySmallOrderData` on `D` and subtype
directedness/supremum proofs. -/
def SmallCompactBasis.ofLocallySmallOrderData {B : Type v} (β : B → D)
    (hc : ∀ b : B, IsVCompact.{v} (β b)) (lsD : LocallySmallOrderData.{v, u} D)
    (hdir : ∀ x : D, IsDirectedFamily (fun w : { b : B // β b ≤ x } ↦ β w.1))
    (hsup : ∀ x : D, IsSupFamily (fun w : { b : B // β b ≤ x } ↦ β w.1) x) :
    SmallCompactBasis.{v, u} D :=
  SmallCompactBasis.ofSmallTypeData β hc (fun b x ↦ lsD (β b) x) hdir hsup

/-- Equipping a `v`-dcpo `D` with a `SmallCompactBasis` makes `D` structurally algebraic. -/
def SmallCompactBasis.toStructurallyAlgebraic (scb : SmallCompactBasis.{v, u} D) :
    StructurallyAlgebraic.{v, u} D :=
  ⟨fun x ↦ ⟨scb.dsetIdx x, scb.dsetFam x, scb.directed_below x⟩,
   fun _ w ↦ scb.compact_map w.1, scb.sup_below⟩
@[simp] theorem SmallCompactBasis.toStructurallyAlgebraic_idx (scb : SmallCompactBasis.{v, u} D)
    (x : D) : (scb.toStructurallyAlgebraic.approx x).Idx = scb.dsetIdx x := rfl
@[simp] theorem SmallCompactBasis.toStructurallyAlgebraic_fam (scb : SmallCompactBasis.{v, u} D)
    (x : D) : (scb.toStructurallyAlgebraic.approx x).fam = scb.dsetFam x := rfl
/-- Any `v`-dcpo with an unspecified small compact basis is algebraic (via `Trunc.map`). -/
theorem HasUnspecifiedSmallCompactBasis.isAlgebraicVdcpo
    (h : HasUnspecifiedSmallCompactBasis.{v, u} D) : IsAlgebraicVdcpo.{v, u} D :=
  let ⟨t⟩ := h; ⟨Trunc.map SmallCompactBasis.toStructurallyAlgebraic t⟩

/-- Every `SmallCompactBasis` is a `SmallBasis` with identical carrier, map, and witness family. -/
def SmallCompactBasis.toSmallBasis (scb : SmallCompactBasis.{v, u} D) : SmallBasis.{v, u} D where
  Carrier := scb.Carrier; map := scb.map; wayBelowCarrier := scb.leCarrier
  wayBelowEquiv b x := (scb.leEquiv b x).trans
    ⟨fun h ↦ ⟨(scb.compact_map b).vWayBelow_of_le h.down⟩, fun h ↦ ⟨h.down.le⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  directed_approx := scb.directed_below; sup_approx := scb.sup_below
@[simp] theorem SmallCompactBasis.toSmallBasis_carrier (scb : SmallCompactBasis.{v, u} D) :
    scb.toSmallBasis.Carrier = scb.Carrier := rfl
@[simp] theorem SmallCompactBasis.toSmallBasis_map (scb : SmallCompactBasis.{v, u} D) :
    scb.toSmallBasis.map = scb.map := rfl
@[simp] theorem SmallCompactBasis.toSmallBasis_wayBelowCarrier (scb : SmallCompactBasis.{v, u} D) :
    scb.toSmallBasis.wayBelowCarrier = scb.leCarrier := rfl
@[simp] theorem SmallCompactBasis.toSmallBasis_ddsetIdx (scb : SmallCompactBasis.{v, u} D) (x : D) :
    scb.toSmallBasis.ddsetIdx x = scb.dsetIdx x := rfl
@[simp] theorem SmallCompactBasis.toSmallBasis_ddsetFam (scb : SmallCompactBasis.{v, u} D) (x : D) :
    scb.toSmallBasis.ddsetFam x = scb.dsetFam x := rfl
@[simp] theorem SmallCompactBasis.toSmallBasis_ddsetPowerset (scb : SmallCompactBasis.{v, u} D)
    (x : D) : scb.toSmallBasis.ddsetPowerset x = scb.dsetPowerset x := rfl
/-- Conversely, a `SmallBasis` whose basis elements are all `v`-compact is a `SmallCompactBasis`. -/
def SmallBasis.toSmallCompactBasis (sb : SmallBasis.{v, u} D)
    (hc : ∀ b : sb.Carrier, IsVCompact.{v} (sb.map b)) : SmallCompactBasis.{v, u} D where
  Carrier := sb.Carrier; map := sb.map; compact_map := hc; leCarrier := sb.wayBelowCarrier
  leEquiv b x := (sb.wayBelowEquiv b x).trans
    ⟨fun h ↦ ⟨h.down.le⟩, fun h ↦ ⟨(hc b).vWayBelow_of_le h.down⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  directed_below := sb.directed_approx; sup_below := sb.sup_approx
@[simp] theorem SmallBasis.toSmallCompactBasis_carrier (sb : SmallBasis.{v, u} D)
    (hc : ∀ b : sb.Carrier, IsVCompact.{v} (sb.map b)) :
    (sb.toSmallCompactBasis hc).Carrier = sb.Carrier := rfl
@[simp] theorem SmallBasis.toSmallCompactBasis_map (sb : SmallBasis.{v, u} D)
    (hc : ∀ b : sb.Carrier, IsVCompact.{v} (sb.map b)) :
    (sb.toSmallCompactBasis hc).map = sb.map := rfl
theorem HasUnspecifiedSmallCompactBasis.hasUnspecifiedSmallBasis
    (h : HasUnspecifiedSmallCompactBasis.{v, u} D) : HasUnspecifiedSmallBasis.{v, u} D :=
  let ⟨t⟩ := h; ⟨Trunc.map SmallCompactBasis.toSmallBasis t⟩
/-- Constructive `LocallySmallOrderData` on `D` from a `SmallCompactBasis`. -/
def SmallCompactBasis.locallySmallOrderData (scb : SmallCompactBasis.{v, u} D) :
    LocallySmallOrderData.{v, u} D := scb.toSmallBasis.locallySmallOrderData
theorem SmallCompactBasis.isLocallySmallOrder (scb : SmallCompactBasis.{v, u} D) :
    IsLocallySmallOrder.{v, u} D := scb.toSmallBasis.isLocallySmallOrder
theorem SmallCompactBasis.dsetPowerset_le_iff (scb : SmallCompactBasis.{v, u} D)
    {x y : D} : scb.dsetPowerset x ≤ scb.dsetPowerset y ↔ x ≤ y :=
  scb.toSmallBasis.ddsetPowerset_le_iff
theorem SmallCompactBasis.isSmallCompactBasisMap (scb : SmallCompactBasis.{v, u} D) :
    IsSmallCompactBasisMap.{v} scb.map :=
  ⟨scb.compact_map, fun x ↦ ⟨(scb.directed_below x).comp_equiv (scb.dsetIdxEquiv x).symm,
      (scb.sup_below x).comp_equiv (scb.dsetIdxEquiv x).symm⟩,
   fun b x ↦ nonempty_smallTypeData_iff_small.mp ⟨⟨scb.leCarrier b x, scb.leEquiv b x⟩⟩⟩
/-- Construct a `SmallCompactBasis` from an unbundled `IsSmallCompactBasisMap` proof. -/
noncomputable def SmallCompactBasis.ofIsSmallCompactBasisMap {B : Type v} {β : B → D}
    (h : IsSmallCompactBasisMap.{v} β) : SmallCompactBasis.{v, u} D :=
  SmallCompactBasis.ofSmallTypeData β h.1
    (fun b x ↦ Classical.choice (nonempty_smallTypeData_iff_small.mpr (h.2.2 b x)))
    (fun x ↦ (h.2.1 x).1) (fun x ↦ (h.2.1 x).2)
/-- A map `β : B → D` is a small compact basis iff `β` is a small basis and every `β b` is
`v`-compact. -/
theorem isSmallCompactBasisMap_iff {B : Type v} {β : B → D} :
    IsSmallCompactBasisMap.{v} β ↔ IsSmallBasisMap.{v} β ∧ ∀ b : B, IsVCompact.{v} (β b) :=
  ⟨fun h ↦ ⟨(SmallCompactBasis.ofIsSmallCompactBasisMap h).toSmallBasis.isSmallBasisMap, h.1⟩,
   fun ⟨hsb, hc⟩ ↦
     ((SmallBasis.ofIsSmallBasisMap hsb).toSmallCompactBasis hc).isSmallCompactBasisMap⟩
/-- Every `v`-compact element of `D` lies in the image of any small compact basis for `D`. -/
theorem SmallCompactBasis.exists_map_eq_of_isVCompact (scb : SmallCompactBasis.{v, u} D) {x : D}
    (hx : IsVCompact.{v} x) : ∃ b : scb.Carrier, scb.map b = x := by
  obtain ⟨w, hxw⟩ := hx (scb.dsetFam x) (scb.directed_below x) (scb.dirSup_dsetFam x).ge
  exact ⟨w.1, le_antisymm (scb.le_of_carrier w.2) hxw⟩
end SmallCompactBasisAPI

/-! ## Examples of dcpos with small compact bases -/

/-- Canonical small compact basis `TwoType.{u} → Omega.{u}` (`0 ↦ ⊥`, `1 ↦ ⊤`) for `Omega.{u}`. -/
def omegaSmallCompactBasis.{u} : SmallCompactBasis.{u, u + 1} Omega.{u} :=
  SmallCompactBasis.ofLocallySmallOrderData (twoToOmega.{u, u})
    (fun | .inl ⟨⟩ => isVCompact_bot | .inr ⟨⟩ => isVCompact_omega_top) locallySmallOrderData_omega
    (fun _ ↦ ⟨⟨⟨twoZero, bot_le⟩⟩, fun w₁ w₂ ↦ match w₁, w₂ with
      | ⟨.inr ⟨⟩, h₁⟩, _ => ⟨⟨twoOne, h₁⟩, le_rfl, le_top⟩
      | ⟨.inl ⟨⟩, _⟩, ⟨.inr ⟨⟩, h₂⟩ => ⟨⟨twoOne, h₂⟩, bot_le, le_rfl⟩
      | ⟨.inl ⟨⟩, h₁⟩, ⟨.inl ⟨⟩, _⟩ => ⟨⟨twoZero, h₁⟩, le_rfl, le_rfl⟩⟩)
    (fun _ ↦ ⟨fun w ↦ w.2, fun _ hQ ↦ Omega.le_iff.mpr fun hP ↦
      Omega.le_iff.mp (hQ ⟨twoOne, Omega.le_iff.mpr fun _ ↦ hP⟩) Omega.hold_top⟩)
@[simp] theorem omegaSmallCompactBasis_carrier.{u} :
    omegaSmallCompactBasis.{u}.Carrier = TwoType.{u} := rfl
@[simp] theorem omegaSmallCompactBasis_map.{u} :
    omegaSmallCompactBasis.{u}.map = twoToOmega.{u, u} := rfl
/-- `Omega.{u}` is structurally algebraic via `omegaSmallCompactBasis`. -/
def omegaStructurallyAlgebraic.{u} : StructurallyAlgebraic.{u, u + 1} Omega.{u} :=
  omegaSmallCompactBasis.toStructurallyAlgebraic
theorem isAlgebraicVdcpo_omega.{u} : IsAlgebraicVdcpo.{u, u + 1} Omega.{u} :=
  omegaStructurallyAlgebraic.isAlgebraicVdcpo
/-- Constructive density of `twoToOmega`: the complement of its image in `Omega.{u}` is empty. -/
theorem isEmpty_compl_range_twoToOmega.{u} :
    IsEmpty (Σ P : Omega.{u}, TypeNot (Σ b : TwoType.{u}, PLift (twoToOmega.{u, u} b = P))) :=
  ⟨fun ⟨P, hne⟩ ↦
    have hnP : ¬ P.Hold := fun hP ↦ PEmpty.elim <|
      hne ⟨twoOne, ⟨Omega.ext ⟨fun _ ↦ hP, fun _ ↦ Omega.hold_top⟩⟩⟩
    PEmpty.elim <| hne ⟨twoZero, ⟨Omega.ext ⟨False.elim, fun hP ↦ (hnP hP).elim⟩⟩⟩⟩

/-- Canonical basis map `PUnit.{u + 1} ⊕ X → Lifting.{u, u} X` (`inl _ ↦ ⊥`, `inr x ↦ eta x`). -/
def liftingBasisMap.{u} (X : Type u) : PUnit.{u + 1} ⊕ X → Lifting.{u, u} X
  | Sum.inl _ => ⊥ | Sum.inr x => Lifting.eta x
@[simp] theorem liftingBasisMap_inl.{u} (X : Type u) (u₀ : PUnit.{u + 1}) :
    liftingBasisMap X (Sum.inl u₀) = ⊥ := rfl
@[simp] theorem liftingBasisMap_inr.{u} (X : Type u) (x : X) :
    liftingBasisMap X (Sum.inr x) = Lifting.eta x := rfl
/-- Canonical small compact basis `PUnit.{u + 1} ⊕ X → Lifting.{u, u} X` for `Lifting.{u, u} X`. -/
def liftingSmallCompactBasis.{u} (X : Type u) : SmallCompactBasis.{u, u + 1} (Lifting.{u, u} X) :=
  SmallCompactBasis.ofLocallySmallOrderData (liftingBasisMap X)
    (fun | .inl _ => isVCompact_lifting_bot | .inr x => isVCompact_lifting_eta x)
    (Lifting.locallySmallOrderData X)
    (fun _ ↦ ⟨⟨⟨Sum.inl PUnit.unit, bot_le⟩⟩, fun w₁ w₂ ↦ match w₁, w₂ with
      | ⟨.inl _, _⟩, w₂ => ⟨w₂, bot_le, le_rfl⟩
      | w₁, ⟨.inl _, _⟩ => ⟨w₁, le_rfl, bot_le⟩
      | ⟨.inr x₁, h₁⟩, ⟨.inr _, h₂⟩ =>
        have heq := (Lifting.eta_le_iff.mp h₂).symm.trans (Lifting.eta_le_iff.mp h₁)
        ⟨⟨.inr x₁, h₁⟩, le_rfl, heq.le⟩⟩)
    (fun l ↦ ⟨fun w ↦ w.2, fun _ hm p ↦ by
      have hl := Lifting.eq_eta_of_el l p
      exact hl.trans (Lifting.eta_le_iff.mp
        (hm ⟨Sum.inr (l.liftValue p), Lifting.eta_le_iff.mpr hl⟩)).symm⟩)
@[simp] theorem liftingSmallCompactBasis_carrier.{u} (X : Type u) :
    (liftingSmallCompactBasis X).Carrier = (PUnit.{u + 1} ⊕ X) := rfl
@[simp] theorem liftingSmallCompactBasis_map.{u} (X : Type u) :
    (liftingSmallCompactBasis X).map = liftingBasisMap X := rfl
/-- `Lifting.{u, u} X` is structurally algebraic via `liftingSmallCompactBasis X`. -/
def liftingStructurallyAlgebraic.{u} (X : Type u) :
    StructurallyAlgebraic.{u, u + 1} (Lifting.{u, u} X) :=
  (liftingSmallCompactBasis X).toStructurallyAlgebraic
theorem isAlgebraicVdcpo_lifting.{u} (X : Type u) :
    IsAlgebraicVdcpo.{u, u + 1} (Lifting.{u, u} X) :=
  (liftingStructurallyAlgebraic X).isAlgebraicVdcpo
/-- Constructive density of `liftingBasisMap X`: its image has empty complement. -/
theorem isEmpty_compl_range_liftingBasisMap.{u} (X : Type u) :
    IsEmpty (Σ l : Lifting.{u, u} X,
      TypeNot (Σ b : PUnit.{u + 1} ⊕ X, PLift (liftingBasisMap X b = l))) :=
  ⟨fun ⟨l, hne⟩ ↦
    have hnl : ¬ l.isDefined.Hold := fun h ↦
      let p : l.isDefined.El := ⟨⟨h⟩⟩
      PEmpty.elim <| hne ⟨Sum.inr (l.liftValue p), ⟨(Lifting.eq_eta_of_el l p).symm⟩⟩
    PEmpty.elim <| hne ⟨Sum.inl PUnit.unit, ⟨(Lifting.eq_bot_iff.mpr hnl).symm⟩⟩⟩

/-- Canonical small compact basis `List X → Powerset.{u, u} X` via `listToPowerset`. -/
def powersetSmallCompactBasis.{u} (X : Type u) :
    SmallCompactBasis.{u, u + 1} (Powerset.{u, u} X) :=
  SmallCompactBasis.ofLocallySmallOrderData (listToPowerset.{u} (X := X))
    (fun l ↦ (isKuratowskiFiniteSubset_listToPowerset l).isVCompact)
    (locallySmallOrderData_fun_omega X)
    isDirectedFamily_listApproxPowerset isSupFamily_listApproxPowerset
@[simp] theorem powersetSmallCompactBasis_carrier.{u} (X : Type u) :
    (powersetSmallCompactBasis X).Carrier = List X := rfl
@[simp] theorem powersetSmallCompactBasis_map.{u} (X : Type u) :
    (powersetSmallCompactBasis X).map = listToPowerset.{u} (X := X) := rfl
/-- `Powerset.{u, u} X` is structurally algebraic via `powersetSmallCompactBasis X`. -/
def powersetStructurallyAlgebraic.{u} (X : Type u) :
    StructurallyAlgebraic.{u, u + 1} (Powerset.{u, u} X) :=
  (powersetSmallCompactBasis X).toStructurallyAlgebraic
theorem isAlgebraicVdcpo_powerset.{u} (X : Type u) :
    IsAlgebraicVdcpo.{u, u + 1} (Powerset.{u, u} X) :=
  (powersetStructurallyAlgebraic X).isAlgebraicVdcpo
/-- Whenever `X` is nonempty, `listToPowerset` is not injective (`[x, x]` vs. `[x]`). -/
theorem not_injective_listToPowerset.{u} {X : Type u} [Nonempty X] :
    ¬ Function.Injective (listToPowerset.{u} (X := X)) := fun hinj ↦ by
  obtain ⟨x⟩ := ‹Nonempty X›
  have heq : listToPowerset [x, x] = listToPowerset [x] := Powerset.ext fun _ ↦ by simp
  exact Nat.succ_ne_self 1 (congrArg List.length (hinj heq))

/-! ## Structural algebraicity vs. small bases on `Lifting.{v, u} P` -/

/-- Canonical compact approximating family `PUnit.{v + 1} ⊕ l.isDefined.El → Lifting.{v, u} X`. -/
def liftingCompactApproxFam.{v, u} {X : Type u} (l : Lifting.{v, u} X) :
    PUnit.{v + 1} ⊕ l.isDefined.El → Lifting.{v, u} X
  | Sum.inl _ => ⊥ | Sum.inr q => Lifting.eta (l.liftValue q)
@[simp] theorem liftingCompactApproxFam_inl.{v, u} {X : Type u} (l : Lifting.{v, u} X)
    (u₀ : PUnit.{v + 1}) : liftingCompactApproxFam l (Sum.inl u₀) = ⊥ := rfl
@[simp] theorem liftingCompactApproxFam_inr.{v, u} {X : Type u} (l : Lifting.{v, u} X)
    (q : l.isDefined.El) : liftingCompactApproxFam l (Sum.inr q) = Lifting.eta (l.liftValue q) :=
  rfl
/-- Across arbitrary universes `v` and `u`, `Lifting.{v, u} X` is always `v`-structurally algebraic
via `PUnit.{v + 1} ⊕ l.isDefined.El` (in particular for any proposition `P : Type u`). -/
def liftingAnyStructurallyAlgebraic.{v, u} (X : Type u) :
    StructurallyAlgebraic.{v, max (v + 1) u} (Lifting.{v, u} X) where
  approx l := ⟨PUnit.{v + 1} ⊕ l.isDefined.El, liftingCompactApproxFam l,
    ⟨⟨Sum.inl PUnit.unit⟩, fun i j ↦ match i, j with
      | Sum.inl _, j => ⟨j, bot_le, le_rfl⟩ | i, Sum.inl _ => ⟨i, le_rfl, bot_le⟩
      | Sum.inr q₁, Sum.inr q₂ => ⟨Sum.inr q₁, le_rfl, by
        simp only [liftingCompactApproxFam_inr, Subsingleton.elim q₂ q₁, le_rfl]⟩⟩⟩
  isCompact l | Sum.inl _ => isVCompact_lifting_bot
              | Sum.inr q => isVCompact_lifting_eta (l.liftValue q)
  isSup l :=
    ⟨fun | Sum.inl _ => bot_le | Sum.inr q => Lifting.eta_le_iff.mpr (Lifting.eq_eta_of_el l q),
     fun _ hm q ↦ (Lifting.eq_eta_of_el l q).trans (Lifting.eta_le_iff.mp (hm (Sum.inr q))).symm⟩
theorem isAlgebraicVdcpo_lifting_any.{v, u} (X : Type u) :
    IsAlgebraicVdcpo.{v, max (v + 1) u} (Lifting.{v, u} X) :=
  (liftingAnyStructurallyAlgebraic X).isAlgebraicVdcpo
/-- Constructive `SmallCompactBasis` for `Lifting.{v, u} P` from `s : SmallTypeData.{v, u} P`. -/
def liftingSubsingletonSmallCompactBasis.{v, u} (P : Type u) [Subsingleton P]
    (s : SmallTypeData.{v, u} P) : SmallCompactBasis.{v, max (v + 1) u} (Lifting.{v, u} P) :=
  let β : PUnit.{v + 1} ⊕ s.1 → Lifting.{v, u} P | .inl _ => ⊥ | .inr y => Lifting.eta (s.2 y)
  SmallCompactBasis.ofSmallTypeData β
    (fun | .inl _ => isVCompact_lifting_bot | .inr y => isVCompact_lifting_eta (s.2 y))
    (fun b l ↦ match b with
      | .inl _ => ⟨PUnit.{v + 1}, ⟨fun _ ↦ ⟨bot_le⟩, fun _ ↦ .unit, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
      | .inr y => ⟨l.isDefined.El, ⟨fun q ↦
          ⟨Lifting.eta_le_iff.mpr ((Lifting.eq_eta_of_el l q).trans
            (congrArg Lifting.eta (Subsingleton.elim (l.liftValue q) (s.2 y))))⟩,
        fun h ↦ (Lifting.eta_le_iff.mp h.down).symm ▸ Lifting.topEl.{v},
        fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩)
    (fun _ ↦ ⟨⟨⟨.inl .unit, bot_le⟩⟩, fun w₁ w₂ ↦ match w₁, w₂ with
      | ⟨.inl _, _⟩, w₂ => ⟨w₂, bot_le, le_rfl⟩ | w₁, ⟨.inl _, _⟩ => ⟨w₁, le_rfl, bot_le⟩
      | ⟨.inr y₁, h₁⟩, ⟨.inr y₂, _⟩ =>
        ⟨⟨.inr y₁, h₁⟩, le_rfl, (congrArg Lifting.eta (Subsingleton.elim (s.2 y₂) (s.2 y₁))).le⟩⟩)
    (fun l ↦ ⟨fun w ↦ w.2, fun _ hm q ↦ by
      let y : s.1 := s.2.symm (l.liftValue q)
      have hl : l = Lifting.eta (s.2 y) :=
        (Lifting.eq_eta_of_el l q).trans (congrArg Lifting.eta (s.2.apply_symm_apply _).symm)
      exact hl.trans (Lifting.eta_le_iff.mp (hm ⟨Sum.inr y, Lifting.eta_le_iff.mpr hl⟩)).symm⟩)
/-- Any `SmallBasis` for `Lifting.{v, u} P` yields `SmallTypeData.{v, u} P` for subsingleton `P`. -/
noncomputable def smallTypeData_of_smallBasis_lifting.{v, u} {P : Type u} [Subsingleton P]
    (sb : SmallBasis.{v} (Lifting.{v, u} P)) : SmallTypeData.{v, u} P :=
  ⟨Trunc (Σ b : sb.Carrier, (sb.map b).isDefined.El),
   ⟨truncRecSubsingleton fun w ↦ (sb.map w.1).liftValue w.2, fun p ↦ Classical.choice <|
      let x := Lifting.eta.{v, u} p
      have hx : (dirSup (sb.ddsetFam x) (sb.directed_approx x)).isDefined.Hold :=
        (sb.dirSup_ddsetFam x).symm ▸ Lifting.hold_isDefined_eta p
      let ⟨w, hw⟩ := (Lifting.hold_isDefined_dirSup (sb.ddsetFam x) (sb.directed_approx x)).mp hx
      ⟨Trunc.mk ⟨w.1, ⟨⟨hw⟩⟩⟩⟩, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩
theorem small_of_smallBasis_lifting.{v, u} {P : Type u} [Subsingleton P]
    (sb : SmallBasis.{v} (Lifting.{v, u} P)) : Small.{v} P :=
  nonempty_smallTypeData_iff_small.mp ⟨smallTypeData_of_smallBasis_lifting sb⟩
/-- For `[Subsingleton P]`, `Lifting.{v, u} P` has an unspecified small basis iff `Small.{v} P`. -/
theorem hasUnspecifiedSmallBasis_lifting_iff_small.{v, u} (P : Type u) [Subsingleton P] :
    HasUnspecifiedSmallBasis.{v} (Lifting.{v, u} P) ↔ Small.{v} P :=
  ⟨fun h ↦ let ⟨sb⟩ := hasUnspecifiedSmallBasis_iff_nonempty.mp h; small_of_smallBasis_lifting sb,
   fun h ↦ let ⟨s⟩ := nonempty_smallTypeData_iff_small.mpr h
     (liftingSubsingletonSmallCompactBasis P s).toSmallBasis.hasUnspecifiedSmallBasis⟩
theorem nonempty_smallBasis_lifting_iff_small.{v, u} (P : Type u) [Subsingleton P] :
    Nonempty (SmallBasis.{v} (Lifting.{v, u} P)) ↔ Small.{v} P :=
  hasUnspecifiedSmallBasis_iff_nonempty.symm.trans (hasUnspecifiedSmallBasis_lifting_iff_small P)
theorem hasUnspecifiedSmallCompactBasis_lifting_iff_small.{v, u} (P : Type u) [Subsingleton P] :
    HasUnspecifiedSmallCompactBasis.{v} (Lifting.{v, u} P) ↔ Small.{v} P :=
  ⟨fun h ↦ (hasUnspecifiedSmallBasis_lifting_iff_small P).mp h.hasUnspecifiedSmallBasis,
   fun h ↦ let ⟨s⟩ := nonempty_smallTypeData_iff_small.mpr h
     (liftingSubsingletonSmallCompactBasis P s).hasUnspecifiedSmallCompactBasis⟩
/-- For `[Subsingleton P]`, `Lifting.{v, u} P` has a small compact basis iff `Small.{v} P`. -/
theorem nonempty_smallCompactBasis_lifting_iff_small.{v, u} (P : Type u) [Subsingleton P] :
    Nonempty (SmallCompactBasis.{v} (Lifting.{v, u} P)) ↔ Small.{v} P :=
  hasUnspecifiedSmallCompactBasis_iff_nonempty.symm.trans
    (hasUnspecifiedSmallCompactBasis_lifting_iff_small P)
/-- `Lifting.{v, u} P` is structurally algebraic yet admits a small (compact) basis iff
`Small.{v} P`. -/
theorem lifting_subsingleton_algebraic_and_smallBasis_iff.{v, u} (P : Type u) [Subsingleton P] :
    Nonempty (StructurallyAlgebraic.{v} (Lifting.{v, u} P)) ∧
      (Nonempty (SmallCompactBasis.{v} (Lifting.{v, u} P)) ↔ Small.{v} P) ∧
      (HasUnspecifiedSmallBasis.{v} (Lifting.{v, u} P) ↔ Small.{v} P) :=
  ⟨⟨liftingAnyStructurallyAlgebraic P⟩, nonempty_smallCompactBasis_lifting_iff_small P,
   hasUnspecifiedSmallBasis_lifting_iff_small P⟩
/-- `Lifting.{v, u} P` has an unspecified small basis for all propositions `P : Type u` iff
`PropositionalResizing.{u, v}`. -/
theorem forall_hasUnspecifiedSmallBasis_lifting_iff_propositionalResizing.{u, v} :
    (∀ (P : Type u) [Subsingleton P], HasUnspecifiedSmallBasis.{v} (Lifting.{v, u} P)) ↔
      PropositionalResizing.{u, v} :=
  ⟨fun h P hP ↦ (@hasUnspecifiedSmallBasis_lifting_iff_small.{v, u} P hP).mp (@h P hP),
   fun h P hP ↦ (@hasUnspecifiedSmallBasis_lifting_iff_small.{v, u} P hP).mpr (h P hP)⟩
/-- `Lifting.{v, u} P` has a small compact basis for all propositions `P : Type u` iff
`PropositionalResizing.{u, v}`. -/
theorem forall_smallCompactBasis_lifting_iff_propositionalResizing.{u, v} :
    (∀ (P : Type u) [Subsingleton P], Nonempty (SmallCompactBasis.{v} (Lifting.{v, u} P))) ↔
      PropositionalResizing.{u, v} :=
  ⟨fun h P hP ↦ (@nonempty_smallCompactBasis_lifting_iff_small.{v, u} P hP).mp (@h P hP),
   fun h P hP ↦ (@nonempty_smallCompactBasis_lifting_iff_small.{v, u} P hP).mpr (h P hP)⟩

end Papers.arxiv_2301_12405
