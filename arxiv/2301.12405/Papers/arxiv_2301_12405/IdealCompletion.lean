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

public import Papers.arxiv_2301_12405.SmallBases
public import Papers.arxiv_2301_12405.Bilimits

/-!
# Rounded Ideal Completion, Dyadics, and Ideal Completions of Small Bases

Chapter 4, Sections 4.10–4.11 (`mainmatter/continuous-and-algebraic.tex`, lines 1541–2302) of
Tom de Jong, *Domain Theory in Constructive and Predicative Univalent Foundations*
(`arXiv:2301.12405v8`), formalized under standard Lean axioms.

## Source correspondence

- §4.10 (`abstract-nullary-interpolation`, `abstract-binary-interpolation`,
  `def:union-of-ideals`, `union-of-directed-family-of-ideals-is-ideal`, `Idl-is-dcpo`,
  `ideals-are-rounded`) → `AbstractBasis`, `RoundedIdeal`, `unionOfIdealsSubset`,
  `unionOfDirectedIdeals`, `instIsVdcpoRoundedIdeal`, `isLocallySmallOrder_roundedIdeal`,
  `RoundedIdeal.rounded`
- §4.10 (`principal-ideal-is-monotone`, `directed-sup-of-principal-ideals`,
  `Idl-way-below-characterization`, `Idl-has-small-basis`) → `principalIdeal`,
  `principalIdeal_mono`, `RoundedIdeal.isDirectedFamily_principalFam`,
  `RoundedIdeal.isSupFamily_principalFam`, `idl_vWayBelow_iff_exists_mem`,
  `idl_vWayBelow_iff_principal_chain`, `vWayBelow_principalIdeal_of_mem`, `idlSmallBasis`,
  `idlStructurallyContinuous`
- §4.10.1 (`abstract-basis-if-reflexive`, `principal-ideal-below-characterization`,
  `principal-ideals-are-compact`, `Idl-has-small-compact-basis`, `Idl-mediating-map`) →
  `AbstractBasis.ofReflexive`,
  `mem_iff_principalIdeal_le`, `isVCompact_principalIdeal`, `idlSmallCompactBasis`,
  `idlStructurallyAlgebraic`, `idlMediatingMap`, `idlMediatingMap_principalIdeal`
- §4.10.2 (`sec:dyadics`, `dyadics-order-properties`, `dyadics-form-abstract-basis`) →
  `Dyadic`, `hasDecidableEqType_dyadic`, `isHSet_dyadic`,
  `dyadicLt`, `IsTrichotomousRel`, `IsDenseRel`, `HasNoEndpointsRel`, `dyadics_order_properties`,
  `dyadicAbstractBasis`, `dyadicIdealSmallBasis`, `not_isVCompact_dyadicIdeal`,
  `not_isAlgebraicVdcpo_dyadicIdeal`
- §4.11 (`ddsets-is-continuous`, `inflation-deflation-criteria`,
  `semidirected-lower-set-criteria`, `way-below-abstract-basis`, `Idl-iso-continuous`,
  `below-abstract-basis`, `Idl-iso-algebraic`) → `ddsetScottHom`,
  `ddsetPowerset_dirSup_le_of_isLower`, `le_ddsetPowerset_dirSup_of_rounded`,
  `ddsetPowerset_dirSup_eq`, `ddsetPowerset_isLower`, `ddsetPowerset_semidirected`,
  `wayBelowAbstractBasis`, `idlWayBelowIso`, `belowAbstractBasis`, `idlBelowEpPair`,
  `idlBelowScottRetract`, `idlBelowIsoOfCompact`,
  `nonempty_smallBasis_iff_exists_iso_roundedIdeal`,
  `nonempty_smallCompactBasis_iff_exists_refl_iso_roundedIdeal`

## Formalization Notes: None.
-/

@[expose] public section
namespace Papers.arxiv_2301_12405

/-! ## Abstract bases and the rounded ideal completion -/

/-- An abstract `v`-basis `(B, ≺)` consists of a carrier `B : Type v` equipped with an
`Omega.{v}`-valued transitive binary relation satisfying nullary and binary interpolation. -/
structure AbstractBasis.{v} : Type (v + 1) where
  /-- Underlying `Type v` carrier of the abstract basis. -/
  Carrier : Type v
  /-- `Omega.{v}`-valued binary relation `a ≺ b` on `Carrier`. -/
  rel : Carrier → Carrier → Omega.{v}
  /-- Transitivity of `rel`: if `a ≺ b` and `b ≺ c`, then `a ≺ c`. -/
  trans : ∀ {a b c : Carrier}, (rel a b).Hold → (rel b c).Hold → (rel a c).Hold
  /-- Nullary interpolation: for every `a : Carrier`, there exists `b : Carrier` with `b ≺ a`. -/
  nullary_interp : ∀ a : Carrier, ∃ b : Carrier, (rel b a).Hold
  /-- Binary interpolation: if `a₁ ≺ b` and `a₂ ≺ b`, some `a` satisfies `a₁, a₂ ≺ a ≺ b`. -/
  binary_interp : ∀ {a₁ a₂ b : Carrier}, (rel a₁ b).Hold → (rel a₂ b).Hold →
    ∃ a : Carrier, (rel a₁ a).Hold ∧ (rel a₂ a).Hold ∧ (rel a b).Hold

/-- Unary interpolation in an abstract basis, deduced from binary interpolation at `a₁ = a₂`. -/
theorem AbstractBasis.unary_interp.{v} (ab : AbstractBasis.{v}) {a b : ab.Carrier}
    (hab : (ab.rel a b).Hold) : ∃ c : ab.Carrier, (ab.rel a c).Hold ∧ (ab.rel c b).Hold :=
  let ⟨c, hac, _, hcb⟩ := ab.binary_interp hab hab; ⟨c, hac, hcb⟩

/-- A rounded `v`-ideal of an abstract `v`-basis `ab`, given by a `v`-valued lower subset of
`ab.Carrier` that is inhabited and semidirected with respect to `ab.rel`. -/
structure RoundedIdeal.{v} (ab : AbstractBasis.{v}) : Type (v + 1) where
  /-- Underlying `v`-valued subset `ab.Carrier → Omega.{v}`. -/
  subset : Powerset.{v, v} ab.Carrier
  /-- Lower-set closure: if `b ∈ I` and `a ≺ b`, then `a ∈ I`. -/
  isLower : ∀ {a b : ab.Carrier}, (subset b).Hold → (ab.rel a b).Hold → (subset a).Hold
  /-- Inhabitedness of the ideal: there exists `b : ab.Carrier` with `b ∈ I`. -/
  nonempty_mem : ∃ b : ab.Carrier, (subset b).Hold
  /-- Semidirectedness wrt `ab.rel`: any two elements in `I` lie below a common `b ∈ I`. -/
  semidirected_mem : ∀ {a₁ a₂ : ab.Carrier}, (subset a₁).Hold → (subset a₂).Hold →
    ∃ b : ab.Carrier, (subset b).Hold ∧ (ab.rel a₁ b).Hold ∧ (ab.rel a₂ b).Hold

section RoundedIdealBasic
universe v
variable {ab : AbstractBasis.{v}}

/-- Two rounded ideals are equal iff they contain the same basis elements. -/
@[ext] theorem RoundedIdeal.ext {I J : RoundedIdeal.{v} ab}
    (h : ∀ b : ab.Carrier, (I.subset b).Hold ↔ (J.subset b).Hold) : I = J := by
  have hs : I.subset = J.subset := Powerset.ext h; cases I; cases J; cases hs; rfl
theorem RoundedIdeal.subset_injective :
    Function.Injective (RoundedIdeal.subset (ab := ab)) := fun _ _ h ↦
  RoundedIdeal.ext fun b ↦ by rw [h]

/-- Subset-inclusion partial order on `RoundedIdeal.{v} ab`. -/
instance instPartialOrderRoundedIdeal (ab : AbstractBasis.{v}) :
    PartialOrder (RoundedIdeal.{v} ab) where
  le I J := I.subset ≤ J.subset
  le_refl I := le_refl I.subset
  le_trans _ _ _ hIJ hJK := hIJ.trans hJK
  le_antisymm _ _ hIJ hJI := RoundedIdeal.subset_injective (le_antisymm hIJ hJI)

theorem RoundedIdeal.le_iff {I J : RoundedIdeal.{v} ab} :
    I ≤ J ↔ ∀ b : ab.Carrier, (I.subset b).Hold → (J.subset b).Hold := Iff.rfl
theorem RoundedIdeal.subset_le_subset_iff {I J : RoundedIdeal.{v} ab} :
    I.subset ≤ J.subset ↔ I ≤ J := Iff.rfl

/-- Constructive local `v`-smallness data on `RoundedIdeal.{v} ab` induced by `Powerset`. -/
def RoundedIdeal.locallySmallOrderData (ab : AbstractBasis.{v}) :
    LocallySmallOrderData.{v, v + 1} (RoundedIdeal.{v} ab) :=
  fun I J ↦ locallySmallOrderData_fun_omega ab.Carrier I.subset J.subset
/-- The rounded ideal completion `RoundedIdeal.{v} ab` has locally `v`-small order. -/
theorem isLocallySmallOrder_roundedIdeal (ab : AbstractBasis.{v}) :
    IsLocallySmallOrder.{v, v + 1} (RoundedIdeal.{v} ab) :=
  (nonempty_locallySmallOrderData_iff (RoundedIdeal.{v} ab)).mp
    ⟨RoundedIdeal.locallySmallOrderData ab⟩
/-- The rounded ideal completion `RoundedIdeal.{v} ab` is a set (`IsHSet`). -/
theorem isHSet_roundedIdeal (ab : AbstractBasis.{v}) : IsHSet (RoundedIdeal.{v} ab) :=
  poset_isHSet (RoundedIdeal.{v} ab)

/-- Set-theoretic union `b ↦ ∃ s : S, b ∈ ℐ s` of a `Type v`-indexed family of ideals. -/
def unionOfIdealsSubset {S : Type v} (ℐ : S → RoundedIdeal.{v} ab) : Powerset.{v, v} ab.Carrier :=
  powersetSup (fun s ↦ (ℐ s).subset)
@[simp] theorem hold_unionOfIdealsSubset {S : Type v} (ℐ : S → RoundedIdeal.{v} ab)
    (b : ab.Carrier) : (unionOfIdealsSubset ℐ b).Hold ↔ ∃ s : S, ((ℐ s).subset b).Hold := Iff.rfl

/-- The union of a `Type v`-indexed directed family of rounded ideals is again a rounded ideal. -/
def unionOfDirectedIdeals {S : Type v} (ℐ : S → RoundedIdeal.{v} ab)
    (hℐ : IsDirectedFamily ℐ) : RoundedIdeal.{v} ab where
  subset := unionOfIdealsSubset ℐ
  isLower := fun ⟨s, hbs⟩ hab ↦ ⟨s, (ℐ s).isLower hbs hab⟩
  nonempty_mem := let ⟨s₀⟩ := hℐ.nonempty; let ⟨b, hb⟩ := (ℐ s₀).nonempty_mem; ⟨b, s₀, hb⟩
  semidirected_mem := fun ⟨s₁, hb₁⟩ ⟨s₂, hb₂⟩ ↦
    let ⟨s, hs₁, hs₂⟩ := hℐ.semidirected s₁ s₂
    let ⟨b, hb, h₁, h₂⟩ := (ℐ s).semidirected_mem (hs₁ _ hb₁) (hs₂ _ hb₂)
    ⟨b, ⟨s, hb⟩, h₁, h₂⟩

@[simp] theorem unionOfDirectedIdeals_subset {S : Type v} (ℐ : S → RoundedIdeal.{v} ab)
    (hℐ : IsDirectedFamily ℐ) : (unionOfDirectedIdeals ℐ hℐ).subset = unionOfIdealsSubset ℐ := rfl
theorem isSupFamily_unionOfDirectedIdeals {S : Type v} (ℐ : S → RoundedIdeal.{v} ab)
    (hℐ : IsDirectedFamily ℐ) : IsSupFamily ℐ (unionOfDirectedIdeals ℐ hℐ) :=
  ⟨fun s _ hbs ↦ ⟨s, hbs⟩, fun _ hJ b ⟨s, hbs⟩ ↦ hJ s b hbs⟩

/-- The rounded ideal completion of any abstract `v`-basis is a `v`-dcpo under subset inclusion. -/
instance instIsVdcpoRoundedIdeal (ab : AbstractBasis.{v}) :
    IsVdcpo.{v, v + 1} (RoundedIdeal.{v} ab) where
  exists_sup_of_directed ℐ hℐ :=
    ⟨unionOfDirectedIdeals ℐ hℐ, isSupFamily_unionOfDirectedIdeals ℐ hℐ⟩

theorem RoundedIdeal.dirSup_eq_union {S : Type v} (ℐ : S → RoundedIdeal.{v} ab)
    (hℐ : IsDirectedFamily ℐ) : dirSup ℐ hℐ = unionOfDirectedIdeals ℐ hℐ :=
  IsSupFamily.dirSup_eq hℐ (isSupFamily_unionOfDirectedIdeals ℐ hℐ)
@[simp] theorem RoundedIdeal.hold_dirSup_subset {S : Type v} (ℐ : S → RoundedIdeal.{v} ab)
    (hℐ : IsDirectedFamily ℐ) (b : ab.Carrier) :
    ((dirSup ℐ hℐ).subset b).Hold ↔ ∃ s : S, ((ℐ s).subset b).Hold := by
  rw [RoundedIdeal.dirSup_eq_union]; rfl

/-- Roundedness of ideals: for every `a ∈ I`, there exists `b ∈ I` with `a ≺ b`. -/
theorem RoundedIdeal.rounded (I : RoundedIdeal.{v} ab) {a : ab.Carrier}
    (ha : (I.subset a).Hold) : ∃ b : ab.Carrier, (I.subset b).Hold ∧ (ab.rel a b).Hold :=
  let ⟨b, hb, hab, _⟩ := I.semidirected_mem ha ha; ⟨b, hb, hab⟩

/-! ## Principal ideals, way-below, and small basis -/

/-- The principal ideal `↓b = { a ∈ B | a ≺ b }` generated by `b : ab.Carrier`. -/
def principalIdeal (ab : AbstractBasis.{v}) (b : ab.Carrier) : RoundedIdeal.{v} ab where
  subset a := ab.rel a b
  isLower hcb hac := ab.trans hac hcb
  nonempty_mem := ab.nullary_interp b
  semidirected_mem h₁ h₂ :=
    let ⟨a, ha₁, ha₂, hab⟩ := ab.binary_interp h₁ h₂; ⟨a, hab, ha₁, ha₂⟩

@[simp] theorem principalIdeal_subset (ab : AbstractBasis.{v}) (b a : ab.Carrier) :
    (principalIdeal ab b).subset a = ab.rel a b := rfl
/-- Monotonicity of `principalIdeal`: `a ≺ b` gives `principalIdeal ab a ≤ principalIdeal ab b`. -/
theorem principalIdeal_mono {a b : ab.Carrier} (hab : (ab.rel a b).Hold) :
    principalIdeal ab a ≤ principalIdeal ab b := fun _ hca ↦ ab.trans hca hab
/-- Every element `b ∈ I` generates a principal ideal contained in `I`. -/
theorem principalIdeal_le_of_mem {I : RoundedIdeal.{v} ab} {b : ab.Carrier}
    (hb : (I.subset b).Hold) : principalIdeal ab b ≤ I := fun _ hab ↦ I.isLower hb hab

/-- Canonical `Type v`-indexed family of principal ideals associated to elements of `I`. -/
def RoundedIdeal.principalFam (I : RoundedIdeal.{v} ab)
    (w : { b : ab.Carrier // (I.subset b).Hold }) : RoundedIdeal.{v} ab := principalIdeal ab w.1
@[simp] theorem RoundedIdeal.principalFam_apply (I : RoundedIdeal.{v} ab)
    (w : { b : ab.Carrier // (I.subset b).Hold }) : I.principalFam w = principalIdeal ab w.1 := rfl
/-- For every ideal `I`, the family `I.principalFam` over `b ∈ I` is directed. -/
theorem RoundedIdeal.isDirectedFamily_principalFam (I : RoundedIdeal.{v} ab) :
    IsDirectedFamily I.principalFam :=
  ⟨let ⟨b, hb⟩ := I.nonempty_mem; ⟨⟨b, hb⟩⟩, fun ⟨_, hb₁⟩ ⟨_, hb₂⟩ ↦
    let ⟨b, hb, h₁, h₂⟩ := I.semidirected_mem hb₁ hb₂
    ⟨⟨b, hb⟩, principalIdeal_mono h₁, principalIdeal_mono h₂⟩⟩
/-- Every ideal `I` is the supremum of its directed family `I.principalFam` of principal ideals. -/
theorem RoundedIdeal.isSupFamily_principalFam (I : RoundedIdeal.{v} ab) :
    IsSupFamily I.principalFam I :=
  ⟨fun ⟨_, hb⟩ ↦ principalIdeal_le_of_mem hb,
   fun _ hJ a ha ↦ let ⟨a', ha', haa'⟩ := I.rounded ha; hJ ⟨a', ha'⟩ a haa'⟩
@[simp] theorem RoundedIdeal.dirSup_principalFam (I : RoundedIdeal.{v} ab) :
    dirSup I.principalFam I.isDirectedFamily_principalFam = I :=
  IsSupFamily.dirSup_eq I.isDirectedFamily_principalFam I.isSupFamily_principalFam

private theorem idl_vWayBelow_imp_exists_mem {I J : RoundedIdeal.{v} ab}
    (hIJ : VWayBelow.{v} I J) : ∃ b : ab.Carrier, (J.subset b).Hold ∧ I ≤ principalIdeal ab b :=
  let ⟨⟨b, hb⟩, hIb⟩ :=
    hIJ J.principalFam J.isDirectedFamily_principalFam J.dirSup_principalFam.ge
  ⟨b, hb, hIb⟩
private theorem exists_mem_imp_principal_chain {I J : RoundedIdeal.{v} ab}
    (h : ∃ a : ab.Carrier, (J.subset a).Hold ∧ I ≤ principalIdeal ab a) :
    ∃ a b : ab.Carrier, (ab.rel a b).Hold ∧ I ≤ principalIdeal ab a ∧
      principalIdeal ab a ≤ principalIdeal ab b ∧ principalIdeal ab b ≤ J :=
  let ⟨a, haJ, hIa⟩ := h; let ⟨b, hbJ, hab⟩ := J.rounded haJ
  ⟨a, b, hab, hIa, principalIdeal_mono hab, principalIdeal_le_of_mem hbJ⟩
private theorem idl_vWayBelow_of_principal_chain {I J : RoundedIdeal.{v} ab}
    (h : ∃ a b : ab.Carrier, (ab.rel a b).Hold ∧ I ≤ principalIdeal ab a ∧
      principalIdeal ab a ≤ principalIdeal ab b ∧ principalIdeal ab b ≤ J) :
    VWayBelow.{v} I J := by
  obtain ⟨a, b, hab, hIa, _, hbJ⟩ := h; intro S 𝒥 h𝒥 hJle
  obtain ⟨s, has⟩ := (RoundedIdeal.hold_dirSup_subset 𝒥 h𝒥 a).mp (hJle a (hbJ a hab))
  exact ⟨s, hIa.trans (principalIdeal_le_of_mem has)⟩

/-- First characterization of `VWayBelow` in `RoundedIdeal ab`: `I ≪ J` iff
`I ≤ principalIdeal ab b` for some `b ∈ J`. -/
theorem idl_vWayBelow_iff_exists_mem {I J : RoundedIdeal.{v} ab} :
    VWayBelow.{v} I J ↔ ∃ b : ab.Carrier, (J.subset b).Hold ∧ I ≤ principalIdeal ab b :=
  ⟨idl_vWayBelow_imp_exists_mem, fun h ↦
    idl_vWayBelow_of_principal_chain (exists_mem_imp_principal_chain h)⟩
/-- Equivalence between the single-witness and interpolating-pair characterizations of `I ≪ J`. -/
theorem exists_mem_le_principal_iff_chain {I J : RoundedIdeal.{v} ab} :
    (∃ b : ab.Carrier, (J.subset b).Hold ∧ I ≤ principalIdeal ab b) ↔
      ∃ a b : ab.Carrier, (ab.rel a b).Hold ∧ I ≤ principalIdeal ab a ∧
        principalIdeal ab a ≤ principalIdeal ab b ∧ principalIdeal ab b ≤ J :=
  ⟨exists_mem_imp_principal_chain, fun ⟨a, _, hab, hIa, _, hbJ⟩ ↦ ⟨a, hbJ a hab, hIa⟩⟩
/-- Interpolating-chain characterization of `VWayBelow` in `RoundedIdeal ab`: `I ≪ J` iff there
exist `a ≺ b` with `I ≤ principalIdeal ab a ≤ principalIdeal ab b ≤ J`. -/
theorem idl_vWayBelow_iff_principal_chain {I J : RoundedIdeal.{v} ab} :
    VWayBelow.{v} I J ↔
      ∃ a b : ab.Carrier, (ab.rel a b).Hold ∧ I ≤ principalIdeal ab a ∧
        principalIdeal ab a ≤ principalIdeal ab b ∧ principalIdeal ab b ≤ J :=
  idl_vWayBelow_iff_exists_mem.trans exists_mem_le_principal_iff_chain
/-- If `b ∈ I`, then `principalIdeal ab b` is way below `I` in `RoundedIdeal.{v} ab`. -/
theorem vWayBelow_principalIdeal_of_mem {I : RoundedIdeal.{v} ab} {b : ab.Carrier}
    (hb : (I.subset b).Hold) : VWayBelow.{v} (principalIdeal ab b) I :=
  idl_vWayBelow_iff_exists_mem.mpr ⟨b, hb, le_rfl⟩

/-- Explicit `SmallTypeData.{v, 0}` witness for `PLift (VWayBelow I J)` on `RoundedIdeal.{v} ab`. -/
noncomputable def idlSmallTypeDataVWayBelow (I J : RoundedIdeal.{v} ab) :
    SmallTypeData.{v, 0} (PLift (VWayBelow.{v} I J)) :=
  let ls := RoundedIdeal.locallySmallOrderData ab
  ⟨Trunc (Σ b : ab.Carrier, (J.subset b).El × (ls I (principalIdeal ab b)).1),
   ⟨truncRecSubsingleton fun ⟨b, hb, hle⟩ ↦
      ⟨idl_vWayBelow_iff_exists_mem.mpr ⟨b, hb.down.down, ((ls I _).2 hle).down⟩⟩,
    fun h ↦ Classical.choice <| nonempty_trunc_iff.mpr <|
      let ⟨b, hb, hle⟩ := idl_vWayBelow_iff_exists_mem.mp h.down
      ⟨⟨b, ULift.up ⟨hb⟩, (ls I _).2.symm ⟨hle⟩⟩⟩,
    fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩
theorem isDirectedFamily_idlPrincipalWayBelow (I : RoundedIdeal.{v} ab) :
    IsDirectedFamily (fun w : { b : ab.Carrier // VWayBelow.{v} (principalIdeal ab b) I } ↦
      principalIdeal ab w.1) := by
  refine ⟨let ⟨b, hb⟩ := I.nonempty_mem; ⟨⟨b, vWayBelow_principalIdeal_of_mem hb⟩⟩, ?_⟩
  rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
  obtain ⟨c₁, hc₁I, hb₁c₁⟩ := idl_vWayBelow_iff_exists_mem.mp hb₁
  obtain ⟨c₂, hc₂I, hb₂c₂⟩ := idl_vWayBelow_iff_exists_mem.mp hb₂
  obtain ⟨b, hbI, hc₁b, hc₂b⟩ := I.semidirected_mem hc₁I hc₂I
  exact ⟨⟨b, vWayBelow_principalIdeal_of_mem hbI⟩,
    hb₁c₁.trans (principalIdeal_mono hc₁b), hb₂c₂.trans (principalIdeal_mono hc₂b)⟩
theorem isSupFamily_idlPrincipalWayBelow (I : RoundedIdeal.{v} ab) :
    IsSupFamily (fun w : { b : ab.Carrier // VWayBelow.{v} (principalIdeal ab b) I } ↦
      principalIdeal ab w.1) I :=
  ⟨fun ⟨_, hb⟩ ↦ hb.le, fun _ hJ b hbI ↦
    let ⟨c, hcI, hbc⟩ := I.rounded hbI; hJ ⟨c, vWayBelow_principalIdeal_of_mem hcI⟩ b hbc⟩
/-- The principal ideals `principalIdeal ab : ab.Carrier → RoundedIdeal.{v} ab` form a small basis
for `RoundedIdeal.{v} ab`. -/
noncomputable def idlSmallBasis (ab : AbstractBasis.{v}) :
    SmallBasis.{v, v + 1} (RoundedIdeal.{v} ab) :=
  SmallBasis.ofSmallTypeData (principalIdeal ab)
    (fun b I ↦ idlSmallTypeDataVWayBelow (principalIdeal ab b) I)
    isDirectedFamily_idlPrincipalWayBelow isSupFamily_idlPrincipalWayBelow
@[simp] theorem idlSmallBasis_carrier (ab : AbstractBasis.{v}) :
    (idlSmallBasis ab).Carrier = ab.Carrier := rfl
@[simp] theorem idlSmallBasis_map (ab : AbstractBasis.{v}) :
    (idlSmallBasis ab).map = principalIdeal ab := rfl
theorem isSmallBasisMap_principalIdeal (ab : AbstractBasis.{v}) :
    IsSmallBasisMap.{v} (principalIdeal ab) := (idlSmallBasis ab).isSmallBasisMap
/-- Every rounded ideal completion `RoundedIdeal.{v} ab` is structurally continuous. -/
noncomputable def idlStructurallyContinuous (ab : AbstractBasis.{v}) :
    StructurallyContinuous.{v, v + 1} (RoundedIdeal.{v} ab) :=
  (idlSmallBasis ab).toStructurallyContinuous
/-- Every rounded ideal completion `RoundedIdeal.{v} ab` is a continuous `v`-dcpo. -/
theorem isContinuousVdcpo_roundedIdeal (ab : AbstractBasis.{v}) :
    IsContinuousVdcpo.{v, v + 1} (RoundedIdeal.{v} ab) :=
  (idlStructurallyContinuous ab).isContinuousVdcpo

/-! ## Reflexive abstract bases and the mediating map -/

/-- Any `Omega.{v}`-valued transitive and reflexive relation on `B : Type v` defines an abstract
`v`-basis. -/
def AbstractBasis.ofReflexive {B : Type v} (rel : B → B → Omega.{v})
    (htrans : ∀ {a b c : B}, (rel a b).Hold → (rel b c).Hold → (rel a c).Hold)
    (hrefl : ∀ b : B, (rel b b).Hold) : AbstractBasis.{v} where
  Carrier := B; rel := rel; trans := htrans
  nullary_interp a := ⟨a, hrefl a⟩; binary_interp h₁ h₂ := ⟨_, h₁, h₂, hrefl _⟩
@[simp] theorem AbstractBasis.ofReflexive_carrier {B : Type v} (rel : B → B → Omega.{v})
    (htrans : ∀ {a b c : B}, (rel a b).Hold → (rel b c).Hold → (rel a c).Hold)
    (hrefl : ∀ b : B, (rel b b).Hold) :
    (AbstractBasis.ofReflexive rel htrans hrefl).Carrier = B := rfl
@[simp] theorem AbstractBasis.ofReflexive_rel {B : Type v} (rel : B → B → Omega.{v})
    (htrans : ∀ {a b c : B}, (rel a b).Hold → (rel b c).Hold → (rel a c).Hold)
    (hrefl : ∀ b : B, (rel b b).Hold) :
    (AbstractBasis.ofReflexive rel htrans hrefl).rel = rel := rfl
/-- If `b : ab.Carrier` is reflexive (`b ≺ b`), then `b ∈ I` iff `principalIdeal ab b ≤ I`. -/
theorem mem_iff_principalIdeal_le {b : ab.Carrier} (hb : (ab.rel b b).Hold)
    (I : RoundedIdeal.{v} ab) : (I.subset b).Hold ↔ principalIdeal ab b ≤ I :=
  ⟨principalIdeal_le_of_mem, fun h ↦ h b hb⟩
/-- If `b : ab.Carrier` is reflexive (`b ≺ b`), then `principalIdeal ab b` is `v`-compact. -/
theorem isVCompact_principalIdeal {b : ab.Carrier} (hb : (ab.rel b b).Hold) :
    IsVCompact.{v} (principalIdeal ab b) := fun _ ℐ hℐ hle ↦
  let ⟨s, hbs⟩ :=
    (RoundedIdeal.hold_dirSup_subset ℐ hℐ b).mp ((mem_iff_principalIdeal_le hb _).mpr hle)
  ⟨s, (mem_iff_principalIdeal_le hb (ℐ s)).mp hbs⟩
/-- When `ab.rel` is reflexive, `principalIdeal ab` yields a small compact basis for
`RoundedIdeal.{v} ab`. -/
noncomputable def idlSmallCompactBasis (ab : AbstractBasis.{v})
    (hrefl : ∀ b : ab.Carrier, (ab.rel b b).Hold) :
    SmallCompactBasis.{v, v + 1} (RoundedIdeal.{v} ab) :=
  (idlSmallBasis ab).toSmallCompactBasis fun b ↦ isVCompact_principalIdeal (hrefl b)
@[simp] theorem idlSmallCompactBasis_carrier (ab : AbstractBasis.{v})
    (hrefl : ∀ b : ab.Carrier, (ab.rel b b).Hold) :
    (idlSmallCompactBasis ab hrefl).Carrier = ab.Carrier := rfl
@[simp] theorem idlSmallCompactBasis_map (ab : AbstractBasis.{v})
    (hrefl : ∀ b : ab.Carrier, (ab.rel b b).Hold) :
    (idlSmallCompactBasis ab hrefl).map = principalIdeal ab := rfl
/-- When `ab.rel` is reflexive, `RoundedIdeal.{v} ab` is structurally algebraic. -/
noncomputable def idlStructurallyAlgebraic (ab : AbstractBasis.{v})
    (hrefl : ∀ b : ab.Carrier, (ab.rel b b).Hold) :
    StructurallyAlgebraic.{v, v + 1} (RoundedIdeal.{v} ab) :=
  (idlSmallCompactBasis ab hrefl).toStructurallyAlgebraic
/-- When `ab.rel` is reflexive, `RoundedIdeal.{v} ab` is an algebraic `v`-dcpo. -/
theorem isAlgebraicVdcpo_roundedIdeal (ab : AbstractBasis.{v})
    (hrefl : ∀ b : ab.Carrier, (ab.rel b b).Hold) :
    IsAlgebraicVdcpo.{v, v + 1} (RoundedIdeal.{v} ab) :=
  (idlStructurallyAlgebraic ab hrefl).isAlgebraicVdcpo
end RoundedIdealBasic

section MediatingMap
universe v u
/-- Canonical `Type v`-indexed family `{ b // b ∈ I } → D` evaluating `f` on elements of `I`. -/
def RoundedIdeal.mapFam {ab : AbstractBasis.{v}} {D : Type u} (I : RoundedIdeal.{v} ab)
    (f : ab.Carrier → D) (w : { b : ab.Carrier // (I.subset b).Hold }) : D := f w.1
@[simp] theorem RoundedIdeal.mapFam_apply {ab : AbstractBasis.{v}} {D : Type u}
    (I : RoundedIdeal.{v} ab) (f : ab.Carrier → D)
    (w : { b : ab.Carrier // (I.subset b).Hold }) : I.mapFam f w = f w.1 := rfl
/-- If `f : ab.Carrier → D` is monotone with respect to `ab.rel`, then `I.mapFam f` is directed. -/
theorem RoundedIdeal.isDirectedFamily_mapFam {ab : AbstractBasis.{v}} {D : Type u} [Preorder D]
    (I : RoundedIdeal.{v} ab) {f : ab.Carrier → D}
    (hf : ∀ a b : ab.Carrier, (ab.rel a b).Hold → f a ≤ f b) :
    IsDirectedFamily (I.mapFam f) :=
  ⟨let ⟨b, hb⟩ := I.nonempty_mem; ⟨⟨b, hb⟩⟩, fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ ↦
    let ⟨b, hb, hr₁, hr₂⟩ := I.semidirected_mem h₁ h₂; ⟨⟨b, hb⟩, hf a₁ b hr₁, hf a₂ b hr₂⟩⟩

variable {D : Type u} [PartialOrder D] [IsVdcpo.{v} D]
/-- Underlying function `I ↦ ⨆_{b ∈ I} f(b)` of the mediating map from `RoundedIdeal ab` to `D`. -/
noncomputable def idlMediatingFun (ab : AbstractBasis.{v}) (f : ab.Carrier → D)
    (hf : ∀ a b : ab.Carrier, (ab.rel a b).Hold → f a ≤ f b) (I : RoundedIdeal.{v} ab) : D :=
  dirSup (I.mapFam f) (I.isDirectedFamily_mapFam hf)
theorem isVdcpoContinuous_idlMediatingFun (ab : AbstractBasis.{v}) (f : ab.Carrier → D)
    (hf : ∀ a b : ab.Carrier, (ab.rel a b).Hold → f a ≤ f b) :
    IsVdcpoContinuous.{v} (idlMediatingFun ab f hf) := fun ℐ hℐ ↦
  ⟨fun s ↦ dirSup_le ((ℐ s).mapFam f) ((ℐ s).isDirectedFamily_mapFam hf) fun ⟨b, hbs⟩ ↦
      le_dirSup ((dirSup ℐ hℐ).mapFam f) ((dirSup ℐ hℐ).isDirectedFamily_mapFam hf)
        ⟨b, le_dirSup ℐ hℐ s b hbs⟩,
   fun _ hy ↦ dirSup_le ((dirSup ℐ hℐ).mapFam f) ((dirSup ℐ hℐ).isDirectedFamily_mapFam hf)
      fun ⟨b, hb⟩ ↦ let ⟨s, hbs⟩ := (RoundedIdeal.hold_dirSup_subset ℐ hℐ b).mp hb
        (le_dirSup ((ℐ s).mapFam f) ((ℐ s).isDirectedFamily_mapFam hf) ⟨b, hbs⟩).trans (hy s)⟩
/-- Scott continuous mediating map `f̄ : RoundedIdeal.{v} ab → D` induced by a `≺`-monotone map
`f : ab.Carrier → D`, sending an ideal `I` to the directed supremum of `f` over `{ b // b ∈ I }`. -/
noncomputable def idlMediatingMap (ab : AbstractBasis.{v}) (f : ab.Carrier → D)
    (hf : ∀ a b : ab.Carrier, (ab.rel a b).Hold → f a ≤ f b) :
    VScottHom.{v} (RoundedIdeal.{v} ab) D :=
  ⟨idlMediatingFun ab f hf, isVdcpoContinuous_idlMediatingFun ab f hf⟩
theorem idlMediatingMap_apply (ab : AbstractBasis.{v}) (f : ab.Carrier → D)
    (hf : ∀ a b : ab.Carrier, (ab.rel a b).Hold → f a ≤ f b) (I : RoundedIdeal.{v} ab) :
    idlMediatingMap ab f hf I = dirSup (I.mapFam f) (I.isDirectedFamily_mapFam hf) := rfl
theorem le_idlMediatingMap_of_mem {ab : AbstractBasis.{v}} {f : ab.Carrier → D}
    {hf : ∀ a b : ab.Carrier, (ab.rel a b).Hold → f a ≤ f b} {I : RoundedIdeal.{v} ab}
    {b : ab.Carrier} (hb : (I.subset b).Hold) : f b ≤ idlMediatingMap ab f hf I :=
  le_dirSup (I.mapFam f) (I.isDirectedFamily_mapFam hf) ⟨b, hb⟩
@[simp] theorem idlMediatingMap_le_iff {ab : AbstractBasis.{v}} {f : ab.Carrier → D}
    {hf : ∀ a b : ab.Carrier, (ab.rel a b).Hold → f a ≤ f b} {I : RoundedIdeal.{v} ab} {y : D} :
    idlMediatingMap ab f hf I ≤ y ↔ ∀ b : ab.Carrier, (I.subset b).Hold → f b ≤ y :=
  (dirSup_le_iff (I.mapFam f) (I.isDirectedFamily_mapFam hf)).trans
    ⟨fun h b hb ↦ h ⟨b, hb⟩, fun h ⟨b, hb⟩ ↦ h b hb⟩
/-- At any reflexive basis element `b` (`b ≺ b`), `idlMediatingMap` recovers `f b` on `↓b`. -/
theorem idlMediatingMap_principalIdeal_of_refl {ab : AbstractBasis.{v}} (f : ab.Carrier → D)
    (hf : ∀ a b : ab.Carrier, (ab.rel a b).Hold → f a ≤ f b) {b : ab.Carrier}
    (hb : (ab.rel b b).Hold) : idlMediatingMap ab f hf (principalIdeal ab b) = f b :=
  le_antisymm (idlMediatingMap_le_iff.mpr fun c hcb ↦ hf c b hcb) (le_idlMediatingMap_of_mem hb)
/-- When `ab.rel` is reflexive, `idlMediatingMap` makes `f̄ (principalIdeal ab b) = f b` commute. -/
theorem idlMediatingMap_principalIdeal {ab : AbstractBasis.{v}} (f : ab.Carrier → D)
    (hf : ∀ a b : ab.Carrier, (ab.rel a b).Hold → f a ≤ f b)
    (hrefl : ∀ b : ab.Carrier, (ab.rel b b).Hold) (b : ab.Carrier) :
    idlMediatingMap ab f hf (principalIdeal ab b) = f b :=
  idlMediatingMap_principalIdeal_of_refl f hf (hrefl b)
end MediatingMap

/-! ## Example: the ideal completion of dyadics -/

/-- Inductive type `𝔻 : Type` of dyadics in `(-1, 1)`, generated from `0` (`middle`) via
`x ↦ (x - 1) / 2` (`left`) and `x ↦ (x + 1) / 2` (`right`). -/
inductive Dyadic : Type where
  /-- Midpoint `0` of `(-1, 1)`. -/
  | middle : Dyadic
  /-- Left binary subdivision map `x ↦ (x - 1) / 2`. -/
  | left : Dyadic → Dyadic
  /-- Right binary subdivision map `x ↦ (x + 1) / 2`. -/
  | right : Dyadic → Dyadic

/-- Structural decidable equality on `Dyadic`. -/
instance instDecidableEqDyadic : DecidableEq Dyadic
  | .middle, .middle => isTrue rfl
  | .middle, .left _ | .middle, .right _ | .left _, .middle | .left _, .right _
  | .right _, .middle | .right _, .left _ => isFalse fun h ↦ nomatch h
  | .left x, .left y => match instDecidableEqDyadic x y with
    | isTrue h => isTrue (congrArg Dyadic.left h)
    | isFalse h => isFalse fun heq ↦ h (Dyadic.left.inj heq)
  | .right x, .right y => match instDecidableEqDyadic x y with
    | isTrue h => isTrue (congrArg Dyadic.right h)
    | isFalse h => isFalse fun heq ↦ h (Dyadic.right.inj heq)

/-- Constructive `HasDecidableEqType` witness on `Dyadic`. -/
def hasDecidableEqType_dyadic : HasDecidableEqType Dyadic :=
  (hasDecidableEqTypeEquivDecidableEq Dyadic).symm inferInstance
/-- `Dyadic` is a set (`IsHSet`), deduced from decidable equality via Hedberg's Theorem. -/
theorem isHSet_dyadic : IsHSet Dyadic := hedberg_theorem hasDecidableEqType_dyadic

/-- Strict dyadic order `≺ : Dyadic → Dyadic → Prop` defined over all nine constructor pairs. -/
def dyadicLt : Dyadic → Dyadic → Prop
  | .middle, .middle => False | .left _, .middle => True | .right _, .middle => False
  | .middle, .left _ => False | .left x, .left y => dyadicLt x y | .right _, .left _ => False
  | .middle, .right _ => True | .left _, .right _ => True | .right x, .right y => dyadicLt x y

/-- Decidability of the strict dyadic order `dyadicLt`. -/
instance instDecidableRelDyadicLt : DecidableRel dyadicLt
  | .middle, .middle | .right _, .middle | .middle, .left _ | .right _, .left _ => isFalse id
  | .left _, .middle | .middle, .right _ | .left _, .right _ => isTrue trivial
  | .left x, .left y | .right x, .right y => instDecidableRelDyadicLt x y

/-- A binary relation `r` on `X` is trichotomous if for every `x, y : X`, exactly one of `r x y`,
`x = y`, or `r y x` holds. -/
def IsTrichotomousRel.{u} {X : Type u} (r : X → X → Prop) : Prop :=
  ∀ x y : X, (r x y ∧ x ≠ y ∧ ¬ r y x) ∨ (¬ r x y ∧ x = y ∧ ¬ r y x) ∨ (¬ r x y ∧ x ≠ y ∧ r y x)
/-- A binary relation `r` on `X` is dense if `r x y` implies `∃ z : X, r x z ∧ r z y`. -/
def IsDenseRel.{u} {X : Type u} (r : X → X → Prop) : Prop :=
  ∀ x y : X, r x y → ∃ z : X, r x z ∧ r z y
/-- A binary relation `r` on `X` has no endpoints if `∀ x : X, ∃ y z : X, r y x ∧ r x z`. -/
def HasNoEndpointsRel.{u} {X : Type u} (r : X → X → Prop) : Prop :=
  ∀ x : X, ∃ y z : X, r y x ∧ r x z

theorem IsTrichotomousRel.trichotomous.{u} {X : Type u} {r : X → X → Prop}
    (hr : IsTrichotomousRel r) (x y : X) : r x y ∨ x = y ∨ r y x := by
  rcases hr x y with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]

/-- Irreflexivity of the strict dyadic order `dyadicLt`. -/
theorem dyadicLt_irrefl : ∀ x : Dyadic, ¬ dyadicLt x x
  | .middle => id | .left x => dyadicLt_irrefl x | .right x => dyadicLt_irrefl x

private theorem dyadicLt_trans_aux :
    ∀ (x y z : Dyadic), dyadicLt x y → dyadicLt y z → dyadicLt x z
  | .left _, .middle, .right _, _, _ | .left _, .left _, .middle, _, _
  | .left _, .left _, .right _, _, _ | .middle, .right _, .right _, _, _
  | .left _, .right _, .right _, _, _ => trivial
  | .left x, .left y, .left z, hxy, hyz => dyadicLt_trans_aux x y z hxy hyz
  | .right x, .right y, .right z, hxy, hyz => dyadicLt_trans_aux x y z hxy hyz
/-- Transitivity of the strict dyadic order `dyadicLt`. -/
theorem dyadicLt_trans {x y z : Dyadic} (hxy : dyadicLt x y) (hyz : dyadicLt y z) :
    dyadicLt x z := dyadicLt_trans_aux x y z hxy hyz

theorem dyadicLt_asymm {x y : Dyadic} (h : dyadicLt x y) : ¬ dyadicLt y x :=
  fun hyx ↦ dyadicLt_irrefl x (dyadicLt_trans h hyx)
theorem dyadicLt_ne {x y : Dyadic} (h : dyadicLt x y) : x ≠ y :=
  fun heq ↦ dyadicLt_irrefl x (heq ▸ h)

/-- Disjunctive trichotomy `dyadicLt x y ∨ x = y ∨ dyadicLt y x` on `Dyadic`. -/
theorem dyadicLt_trichotomous_or : ∀ x y : Dyadic, dyadicLt x y ∨ x = y ∨ dyadicLt y x
  | .middle, .middle => Or.inr (Or.inl rfl)
  | .left _, .middle | .middle, .right _ | .left _, .right _ => Or.inl trivial
  | .right _, .middle | .middle, .left _ | .right _, .left _ => Or.inr (Or.inr trivial)
  | .left x, .left y =>
    (dyadicLt_trichotomous_or x y).imp id (Or.imp (congrArg Dyadic.left) id)
  | .right x, .right y =>
    (dyadicLt_trichotomous_or x y).imp id (Or.imp (congrArg Dyadic.right) id)

/-- Exact trichotomy of `dyadicLt`. -/
theorem isTrichotomousRel_dyadicLt : IsTrichotomousRel dyadicLt := fun x y ↦ by
  rcases dyadicLt_trichotomous_or x y with hxy | rfl | hyx
  · exact Or.inl ⟨hxy, dyadicLt_ne hxy, dyadicLt_asymm hxy⟩
  · exact Or.inr (Or.inl ⟨dyadicLt_irrefl x, rfl, dyadicLt_irrefl x⟩)
  · exact Or.inr (Or.inr ⟨dyadicLt_asymm hyx, (dyadicLt_ne hyx).symm, hyx⟩)

/-- Every `x : Dyadic` satisfies `Dyadic.left x ≺ x`. -/
theorem dyadicLt_left_self : ∀ x : Dyadic, dyadicLt (.left x) x
  | .middle => trivial | .left x => dyadicLt_left_self x | .right _ => trivial
/-- Every `x : Dyadic` satisfies `x ≺ Dyadic.right x`. -/
theorem dyadicLt_self_right : ∀ x : Dyadic, dyadicLt x (.right x)
  | .middle => trivial | .left _ => trivial | .right x => dyadicLt_self_right x
/-- The dyadic order `dyadicLt` has no endpoints (`left x ≺ x ≺ right x`). -/
theorem hasNoEndpointsRel_dyadicLt : HasNoEndpointsRel dyadicLt :=
  fun x ↦ ⟨.left x, .right x, dyadicLt_left_self x, dyadicLt_self_right x⟩

/-- Density of the strict dyadic order `dyadicLt`. -/
theorem isDenseRel_dyadicLt : IsDenseRel dyadicLt
  | .middle, .right y, _ => ⟨.right (.left y), trivial, dyadicLt_left_self y⟩
  | .left x, .middle, _ => ⟨.left (.right x), dyadicLt_self_right x, trivial⟩
  | .left _, .right _, _ => ⟨.middle, trivial, trivial⟩
  | .right x, .right y, h =>
    let ⟨z, hxz, hzy⟩ := isDenseRel_dyadicLt x y h; ⟨.right z, hxz, hzy⟩
  | .left x, .left y, h =>
    let ⟨z, hxz, hzy⟩ := isDenseRel_dyadicLt x y h; ⟨.left z, hxz, hzy⟩
/-- Summary of the strict linear dense unbounded order properties of `dyadicLt`. -/
theorem dyadics_order_properties :
    (∀ x : Dyadic, ¬ dyadicLt x x) ∧
      (∀ {x y z : Dyadic}, dyadicLt x y → dyadicLt y z → dyadicLt x z) ∧
      IsTrichotomousRel dyadicLt ∧ IsDenseRel dyadicLt ∧ HasNoEndpointsRel dyadicLt :=
  ⟨dyadicLt_irrefl, @dyadicLt_trans, isTrichotomousRel_dyadicLt,
   isDenseRel_dyadicLt, hasNoEndpointsRel_dyadicLt⟩

/-- The dyadics `(Dyadic, dyadicLt)` form an abstract `0`-basis. -/
def dyadicAbstractBasis : AbstractBasis.{0} where
  Carrier := Dyadic
  rel x y := Omega.mkProp.{0} (dyadicLt x y)
  trans := @dyadicLt_trans
  nullary_interp x := ⟨.left x, dyadicLt_left_self x⟩
  binary_interp {x y z} hxz hyz := by
    rcases dyadicLt_trichotomous_or x y with hxy | rfl | hyx
    · obtain ⟨d, hyd, hdz⟩ := isDenseRel_dyadicLt y z hyz
      exact ⟨d, dyadicLt_trans hxy hyd, hyd, hdz⟩
    · obtain ⟨d, hxd, hdz⟩ := isDenseRel_dyadicLt x z hxz; exact ⟨d, hxd, hxd, hdz⟩
    · obtain ⟨d, hxd, hdz⟩ := isDenseRel_dyadicLt x z hxz
      exact ⟨d, hxd, dyadicLt_trans hyx hxd, hdz⟩
@[simp] theorem dyadicAbstractBasis_carrier : dyadicAbstractBasis.Carrier = Dyadic := rfl
@[simp] theorem hold_dyadicAbstractBasis_rel (x y : Dyadic) :
    (dyadicAbstractBasis.rel x y).Hold ↔ dyadicLt x y := Iff.rfl
/-- Small basis of principal ideals on `RoundedIdeal.{0} dyadicAbstractBasis`. -/
noncomputable def dyadicIdealSmallBasis :
    SmallBasis.{0, 1} (RoundedIdeal.{0} dyadicAbstractBasis) := idlSmallBasis dyadicAbstractBasis
/-- Structural continuity of `RoundedIdeal.{0} dyadicAbstractBasis`. -/
noncomputable def dyadicIdealStructurallyContinuous :
    StructurallyContinuous.{0, 1} (RoundedIdeal.{0} dyadicAbstractBasis) :=
  idlStructurallyContinuous dyadicAbstractBasis
/-- The dyadic ideal completion `RoundedIdeal.{0} dyadicAbstractBasis` has no compact elements. -/
theorem not_isVCompact_dyadicIdeal (I : RoundedIdeal.{0} dyadicAbstractBasis) :
    ¬ IsVCompact.{0} I := fun hI ↦
  let ⟨x, hxI, hIx⟩ := idl_vWayBelow_iff_exists_mem.mp hI
  dyadicLt_irrefl x (hIx x hxI)
/-- The dyadic ideal completion `RoundedIdeal.{0} dyadicAbstractBasis` is not algebraic. -/
theorem not_isAlgebraicVdcpo_dyadicIdeal :
    ¬ IsAlgebraicVdcpo.{0, 1} (RoundedIdeal.{0} dyadicAbstractBasis) := fun ha ↦
  let ⟨sa⟩ := isAlgebraicVdcpo_iff_nonempty.mp ha
  let I₀ : RoundedIdeal.{0} dyadicAbstractBasis := principalIdeal dyadicAbstractBasis .middle
  let ⟨i₀⟩ := (sa.approx I₀).directed.nonempty
  not_isVCompact_dyadicIdeal ((sa.approx I₀).fam i₀) (sa.isCompact I₀ i₀)

/-! ## Ideal completions of small bases -/

section SmallBasisIdealCompletion
universe v u
variable {D : Type u} [PartialOrder D] [IsVdcpo.{v} D]

/-- Scott continuity of `sb.ddsetPowerset : D → Powerset.{v, v} sb.Carrier`. -/
theorem isVdcpoContinuous_ddsetPowerset (sb : SmallBasis.{v, u} D) :
    IsVdcpoContinuous.{v} sb.ddsetPowerset := by
  rw [isVdcpoContinuous_of_monotone_iff sb.ddsetPowerset_monotone]; intro I α hα
  rw [IsSupFamily.dirSup_eq (hα.comp_monotone sb.ddsetPowerset_monotone)
    (isSupFamily_powersetSup (sb.ddsetPowerset ∘ α))]; intro b hb
  obtain ⟨c, hbc, hc⟩ := sb.exists_vWayBelow_between ((sb.hold_ddsetPowerset _ b).mp hb)
  obtain ⟨i, hci⟩ := hc α hα le_rfl
  exact ⟨i, (sb.hold_ddsetPowerset (α i) b).mpr (hbc.trans_le hci)⟩
/-- Bundled `VScottHom` sending `x : D` to its way-below basis subset `sb.ddsetPowerset x`. -/
def ddsetScottHom (sb : SmallBasis.{v, u} D) : VScottHom.{v} D (Powerset.{v, v} sb.Carrier) :=
  ⟨sb.ddsetPowerset, isVdcpoContinuous_ddsetPowerset sb⟩
@[simp] theorem ddsetScottHom_apply (sb : SmallBasis.{v, u} D) (x : D) :
    ddsetScottHom sb x = sb.ddsetPowerset x := rfl
/-- Canonical `Type v`-indexed family `{ b : sb.Carrier // (I b).Hold } → D` for a subset `I`. -/
def basisSubsetFam (sb : SmallBasis.{v, u} D) (I : Powerset.{v, v} sb.Carrier)
    (w : { b : sb.Carrier // (I b).Hold }) : D := sb.map w.1
@[simp] theorem basisSubsetFam_apply (sb : SmallBasis.{v, u} D) (I : Powerset.{v, v} sb.Carrier)
    (w : { b : sb.Carrier // (I b).Hold }) : basisSubsetFam sb I w = sb.map w.1 := rfl
/-- Deflation criterion for `sb.ddsetPowerset ∘ dirSup`: if `I` is a lower set wrt `≤` on `sb.map`,
then `sb.ddsetPowerset (dirSup (basisSubsetFam sb I) hI) ≤ I`. -/
theorem ddsetPowerset_dirSup_le_of_isLower (sb : SmallBasis.{v, u} D)
    {I : Powerset.{v, v} sb.Carrier} (hI : IsDirectedFamily (basisSubsetFam sb I))
    (hlow : ∀ {b c : sb.Carrier}, sb.map b ≤ sb.map c → (I c).Hold → (I b).Hold) :
    sb.ddsetPowerset (dirSup (basisSubsetFam sb I) hI) ≤ I := fun b hb ↦
  let ⟨⟨_, hcI⟩, hbc⟩ := (sb.hold_ddsetPowerset _ b).mp hb (basisSubsetFam sb I) hI le_rfl
  hlow hbc hcI
/-- Inflation criterion for `sb.ddsetPowerset ∘ dirSup`: if `I` is rounded wrt `VWayBelow` on
`sb.map`, then `I ≤ sb.ddsetPowerset (dirSup (basisSubsetFam sb I) hI)`. -/
theorem le_ddsetPowerset_dirSup_of_rounded (sb : SmallBasis.{v, u} D)
    {I : Powerset.{v, v} sb.Carrier} (hI : IsDirectedFamily (basisSubsetFam sb I))
    (hround : ∀ {b : sb.Carrier}, (I b).Hold →
      ∃ c : sb.Carrier, (I c).Hold ∧ VWayBelow.{v} (sb.map b) (sb.map c)) :
    I ≤ sb.ddsetPowerset (dirSup (basisSubsetFam sb I) hI) := fun b hb ↦
  let ⟨c, hcI, hbc⟩ := hround hb
  (sb.hold_ddsetPowerset _ b).mpr (hbc.trans_le (le_dirSup (basisSubsetFam sb I) hI ⟨c, hcI⟩))
/-- Equality criterion `sb.ddsetPowerset (dirSup (basisSubsetFam sb I) hI) = I` when `I` is both
lower wrt `≤` and rounded wrt `VWayBelow`. -/
theorem ddsetPowerset_dirSup_eq (sb : SmallBasis.{v, u} D)
    {I : Powerset.{v, v} sb.Carrier} (hI : IsDirectedFamily (basisSubsetFam sb I))
    (hlow : ∀ {b c : sb.Carrier}, sb.map b ≤ sb.map c → (I c).Hold → (I b).Hold)
    (hround : ∀ {b : sb.Carrier}, (I b).Hold →
      ∃ c : sb.Carrier, (I c).Hold ∧ VWayBelow.{v} (sb.map b) (sb.map c)) :
    sb.ddsetPowerset (dirSup (basisSubsetFam sb I) hI) = I :=
  le_antisymm (ddsetPowerset_dirSup_le_of_isLower sb hI hlow)
    (le_ddsetPowerset_dirSup_of_rounded sb hI hround)
/-- Lower-set criterion for `sb.ddsetPowerset x` wrt `r` when `r b c → sb.map b ≤ sb.map c`. -/
theorem ddsetPowerset_isLower (sb : SmallBasis.{v, u} D) {r : sb.Carrier → sb.Carrier → Prop}
    (hrel : ∀ {b c : sb.Carrier}, r b c → sb.map b ≤ sb.map c) (x : D) {b c : sb.Carrier}
    (hc : (sb.ddsetPowerset x c).Hold) (hbc : r b c) : (sb.ddsetPowerset x b).Hold :=
  (sb.hold_ddsetPowerset x b).mpr
    (le_trans_vWayBelow (hrel hbc) ((sb.hold_ddsetPowerset x c).mp hc))
/-- Semidirectedness criterion for `sb.ddsetPowerset x` wrt `r` when
`VWayBelow (sb.map b) (sb.map c) → r b c`. -/
theorem ddsetPowerset_semidirected (sb : SmallBasis.{v, u} D) {r : sb.Carrier → sb.Carrier → Prop}
    (hwb : ∀ {b c : sb.Carrier}, VWayBelow.{v} (sb.map b) (sb.map c) → r b c) (x : D)
    {b₁ b₂ : sb.Carrier} (h₁ : (sb.ddsetPowerset x b₁).Hold) (h₂ : (sb.ddsetPowerset x b₂).Hold) :
    ∃ c : sb.Carrier, (sb.ddsetPowerset x c).Hold ∧ r b₁ c ∧ r b₂ c :=
  let ⟨c, hb₁c, hb₂c, hcx⟩ := sb.exists_vWayBelow_binary
    ((sb.hold_ddsetPowerset x b₁).mp h₁) ((sb.hold_ddsetPowerset x b₂).mp h₂)
  ⟨c, (sb.hold_ddsetPowerset x c).mpr hcx, hwb hb₁c, hwb hb₂c⟩

/-! ### Ideal completion with respect to the way-below relation -/

/-- Abstract `v`-basis `(sb.Carrier, ≪_β)` restricting `VWayBelow` to a small basis `sb`. -/
def wayBelowAbstractBasis (sb : SmallBasis.{v, u} D) : AbstractBasis.{v} where
  Carrier := sb.Carrier
  rel b c := sb.ddsetPowerset (sb.map c) b
  trans hab hbc := (sb.hold_ddsetPowerset _ _).mpr
    (((sb.hold_ddsetPowerset _ _).mp hab).trans ((sb.hold_ddsetPowerset _ _).mp hbc))
  nullary_interp a :=
    let ⟨b, hba⟩ := sb.exists_vWayBelow (sb.map a)
    ⟨b, (sb.hold_ddsetPowerset (sb.map a) b).mpr hba⟩
  binary_interp {a₁ a₂ b} h₁ h₂ :=
    let ⟨a, ha₁, ha₂, hab⟩ := sb.exists_vWayBelow_binary
      ((sb.hold_ddsetPowerset (sb.map b) a₁).mp h₁) ((sb.hold_ddsetPowerset (sb.map b) a₂).mp h₂)
    ⟨a, (sb.hold_ddsetPowerset (sb.map a) a₁).mpr ha₁,
      (sb.hold_ddsetPowerset (sb.map a) a₂).mpr ha₂, (sb.hold_ddsetPowerset (sb.map b) a).mpr hab⟩
@[simp] theorem wayBelowAbstractBasis_carrier (sb : SmallBasis.{v, u} D) :
    (wayBelowAbstractBasis sb).Carrier = sb.Carrier := rfl
@[simp] theorem hold_wayBelowAbstractBasis_rel (sb : SmallBasis.{v, u} D) (b c : sb.Carrier) :
    ((wayBelowAbstractBasis sb).rel b c).Hold ↔ VWayBelow.{v} (sb.map b) (sb.map c) :=
  sb.hold_ddsetPowerset (sb.map c) b
theorem wayBelowMapMono (sb : SmallBasis.{v, u} D) (a b : (wayBelowAbstractBasis sb).Carrier)
    (h : ((wayBelowAbstractBasis sb).rel a b).Hold) : sb.map a ≤ sb.map b :=
  ((hold_wayBelowAbstractBasis_rel sb a b).mp h).le
/-- Rounded ideal of `wayBelowAbstractBasis sb` cut out by `sb.ddsetPowerset x`. -/
def ddsetWayBelowIdeal (sb : SmallBasis.{v, u} D) (x : D) :
    RoundedIdeal.{v} (wayBelowAbstractBasis sb) where
  subset := sb.ddsetPowerset x
  isLower hc hbc := ddsetPowerset_isLower sb (fun h ↦ wayBelowMapMono sb _ _ h) x hc hbc
  nonempty_mem := let ⟨b, hb⟩ := sb.exists_vWayBelow x; ⟨b, (sb.hold_ddsetPowerset x b).mpr hb⟩
  semidirected_mem h₁ h₂ := ddsetPowerset_semidirected sb
    (fun h ↦ (hold_wayBelowAbstractBasis_rel sb _ _).mpr h) x h₁ h₂
@[simp] theorem ddsetWayBelowIdeal_subset (sb : SmallBasis.{v, u} D) (x : D) :
    (ddsetWayBelowIdeal sb x).subset = sb.ddsetPowerset x := rfl
/-- Bundled Scott continuous map `x ↦ ddsetWayBelowIdeal sb x`. -/
def ddsetWayBelowScottHom (sb : SmallBasis.{v, u} D) :
    VScottHom.{v} D (RoundedIdeal.{v} (wayBelowAbstractBasis sb)) where
  toFun := ddsetWayBelowIdeal sb
  continuous' α hα :=
    let hcont := isVdcpoContinuous_ddsetPowerset sb α hα
    ⟨fun i ↦ hcont.1 i, fun J hJ ↦ hcont.2 J.subset hJ⟩
@[simp] theorem ddsetWayBelowScottHom_apply (sb : SmallBasis.{v, u} D) (x : D) :
    ddsetWayBelowScottHom sb x = ddsetWayBelowIdeal sb x := rfl
/-- Presentation isomorphism `D ≅ RoundedIdeal (wayBelowAbstractBasis sb)` for any `v`-dcpo `D`
equipped with a small basis `sb`. -/
noncomputable def idlWayBelowIso (sb : SmallBasis.{v, u} D) :
    VdcpoIso.{v} D (RoundedIdeal.{v} (wayBelowAbstractBasis sb)) where
  toHom := ddsetWayBelowScottHom sb
  invHom := idlMediatingMap (wayBelowAbstractBasis sb) sb.map (wayBelowMapMono sb)
  left_inv x := le_antisymm
    (idlMediatingMap_le_iff.mpr fun b hb ↦ ((sb.hold_ddsetPowerset x b).mp hb).le)
    ((sb.sup_approx x).2 _ fun w ↦
      le_idlMediatingMap_of_mem (I := ddsetWayBelowIdeal sb x) (b := w.1)
        ((sb.hold_ddsetPowerset x w.1).mpr (sb.vWayBelow_of_carrier w.2)))
  right_inv I := RoundedIdeal.subset_injective <| by
    refine ddsetPowerset_dirSup_eq sb (I.isDirectedFamily_mapFam (wayBelowMapMono sb))
      (fun {b c} hbc hcI ↦ ?_) (fun {b} hbI ↦ ?_)
    · obtain ⟨c', hc'I, hcc'⟩ := I.rounded hcI
      exact I.isLower hc'I ((hold_wayBelowAbstractBasis_rel sb b c').mpr
        (le_trans_vWayBelow hbc ((hold_wayBelowAbstractBasis_rel sb c c').mp hcc')))
    · obtain ⟨c, hcI, hbc⟩ := I.rounded hbI
      exact ⟨c, hcI, (hold_wayBelowAbstractBasis_rel sb b c).mp hbc⟩
@[simp] theorem idlWayBelowIso_apply (sb : SmallBasis.{v, u} D) (x : D) :
    idlWayBelowIso sb x = ddsetWayBelowIdeal sb x := rfl

/-! ### Ideal completion with respect to the order relation -/

/-- Reflexive abstract `v`-basis `(sb.Carrier, ≤_β)` restricting `≤` to a small basis `sb` via
`sb.locallySmallOrderData`. -/
def belowAbstractBasis (sb : SmallBasis.{v, u} D) : AbstractBasis.{v} :=
  let ls := sb.locallySmallOrderData
  AbstractBasis.ofReflexive
    (fun b c ↦ Omega.ofSubsingleton (ls (sb.map b) (sb.map c)).1)
    (fun {a _ c} ⟨rab⟩ ⟨rbc⟩ ↦
      ⟨(ls (sb.map a) (sb.map c)).2.symm ⟨((ls _ _).2 rab).down.trans ((ls _ _).2 rbc).down⟩⟩)
    (fun b ↦ ⟨(ls (sb.map b) (sb.map b)).2.symm ⟨le_rfl⟩⟩)
@[simp] theorem belowAbstractBasis_carrier (sb : SmallBasis.{v, u} D) :
    (belowAbstractBasis sb).Carrier = sb.Carrier := rfl
@[simp] theorem hold_belowAbstractBasis_rel (sb : SmallBasis.{v, u} D) (b c : sb.Carrier) :
    ((belowAbstractBasis sb).rel b c).Hold ↔ sb.map b ≤ sb.map c :=
  ((sb.locallySmallOrderData (sb.map b) (sb.map c)).2).nonempty_congr.trans
    ⟨fun ⟨⟨h⟩⟩ ↦ h, fun h ↦ ⟨⟨h⟩⟩⟩
/-- Reflexivity of `belowAbstractBasis sb`. -/
theorem refl_belowAbstractBasis (sb : SmallBasis.{v, u} D) (b : sb.Carrier) :
    ((belowAbstractBasis sb).rel b b).Hold := (hold_belowAbstractBasis_rel sb b b).mpr le_rfl
theorem belowMapMono (sb : SmallBasis.{v, u} D) (a b : (belowAbstractBasis sb).Carrier)
    (h : ((belowAbstractBasis sb).rel a b).Hold) : sb.map a ≤ sb.map b :=
  (hold_belowAbstractBasis_rel sb a b).mp h
/-- Rounded ideal of `belowAbstractBasis sb` cut out by `sb.ddsetPowerset x`. -/
def ddsetBelowIdeal (sb : SmallBasis.{v, u} D) (x : D) :
    RoundedIdeal.{v} (belowAbstractBasis sb) where
  subset := sb.ddsetPowerset x
  isLower hc hbc := ddsetPowerset_isLower sb (fun h ↦ belowMapMono sb _ _ h) x hc hbc
  nonempty_mem := let ⟨b, hb⟩ := sb.exists_vWayBelow x; ⟨b, (sb.hold_ddsetPowerset x b).mpr hb⟩
  semidirected_mem h₁ h₂ := ddsetPowerset_semidirected sb
    (fun h ↦ (hold_belowAbstractBasis_rel sb _ _).mpr h.le) x h₁ h₂
@[simp] theorem ddsetBelowIdeal_subset (sb : SmallBasis.{v, u} D) (x : D) :
    (ddsetBelowIdeal sb x).subset = sb.ddsetPowerset x := rfl
/-- Bundled Scott continuous map `x ↦ ddsetBelowIdeal sb x`. -/
def ddsetBelowScottHom (sb : SmallBasis.{v, u} D) :
    VScottHom.{v} D (RoundedIdeal.{v} (belowAbstractBasis sb)) where
  toFun := ddsetBelowIdeal sb
  continuous' α hα :=
    let hcont := isVdcpoContinuous_ddsetPowerset sb α hα
    ⟨fun i ↦ hcont.1 i, fun J hJ ↦ hcont.2 J.subset hJ⟩
@[simp] theorem ddsetBelowScottHom_apply (sb : SmallBasis.{v, u} D) (x : D) :
    ddsetBelowScottHom sb x = ddsetBelowIdeal sb x := rfl
/-- Embedding-projection pair embedding `D` into the algebraic ideal completion
`RoundedIdeal (belowAbstractBasis sb)` via `ddsetBelowScottHom sb` and `idlMediatingMap`. -/
noncomputable def idlBelowEpPair (sb : SmallBasis.{v, u} D) :
    EpPair.{v} D (RoundedIdeal.{v} (belowAbstractBasis sb)) where
  emb := ddsetBelowScottHom sb
  proj := idlMediatingMap (belowAbstractBasis sb) sb.map (belowMapMono sb)
  proj_emb x := le_antisymm
    (idlMediatingMap_le_iff.mpr fun b hb ↦ ((sb.hold_ddsetPowerset x b).mp hb).le)
    ((sb.sup_approx x).2 _ fun w ↦
      le_idlMediatingMap_of_mem (I := ddsetBelowIdeal sb x) (b := w.1)
        ((sb.hold_ddsetPowerset x w.1).mpr (sb.vWayBelow_of_carrier w.2)))
  emb_proj_le I := ddsetPowerset_dirSup_le_of_isLower sb
    (I.isDirectedFamily_mapFam (belowMapMono sb))
    fun {b c} hbc hcI ↦ I.isLower hcI ((hold_belowAbstractBasis_rel sb b c).mpr hbc)
@[simp] theorem idlBelowEpPair_emb (sb : SmallBasis.{v, u} D) :
    (idlBelowEpPair sb).emb = ddsetBelowScottHom sb := rfl
@[simp] theorem idlBelowEpPair_proj (sb : SmallBasis.{v, u} D) :
    (idlBelowEpPair sb).proj = idlMediatingMap (belowAbstractBasis sb) sb.map (belowMapMono sb) :=
  rfl
/-- Every `v`-dcpo `D` with a small basis `sb` is a Scott continuous retract of the algebraic dcpo
`RoundedIdeal (belowAbstractBasis sb)`. -/
noncomputable def idlBelowScottRetract (sb : SmallBasis.{v, u} D) :
    VScottRetract.{v} D (RoundedIdeal.{v} (belowAbstractBasis sb)) :=
  (idlBelowEpPair sb).isScottRetract
@[simp] theorem idlBelowScottRetract_sec (sb : SmallBasis.{v, u} D) :
    (idlBelowScottRetract sb).sec = ddsetBelowScottHom sb := rfl
@[simp] theorem idlBelowScottRetract_ret (sb : SmallBasis.{v, u} D) :
    (idlBelowScottRetract sb).ret =
      idlMediatingMap (belowAbstractBasis sb) sb.map (belowMapMono sb) := rfl
/-- When `scb` is a small compact basis for `D`, `ddsetBelowScottHom` and `idlMediatingMap` form an
isomorphism `D ≅ RoundedIdeal (belowAbstractBasis scb.toSmallBasis)`. -/
noncomputable def idlBelowIsoOfCompact (scb : SmallCompactBasis.{v, u} D) :
    VdcpoIso.{v} D (RoundedIdeal.{v} (belowAbstractBasis scb.toSmallBasis)) where
  toHom := (idlBelowEpPair scb.toSmallBasis).emb
  invHom := (idlBelowEpPair scb.toSmallBasis).proj
  left_inv := (idlBelowEpPair scb.toSmallBasis).proj_emb
  right_inv I := le_antisymm ((idlBelowEpPair scb.toSmallBasis).emb_proj_le I) <|
    RoundedIdeal.subset_le_subset_iff.mp <|
      le_ddsetPowerset_dirSup_of_rounded scb.toSmallBasis
        (I.isDirectedFamily_mapFam (belowMapMono scb.toSmallBasis))
        fun {b} hbI ↦ ⟨b, hbI, scb.compact_map b⟩

/-! ### Presentation corollaries (`mainmatter/continuous-and-algebraic.tex`, line 2288) -/

/-- A `v`-dcpo `D` has a small basis if and only if `D` is isomorphic to `RoundedIdeal.{v} ab` for
some abstract `v`-basis `ab`. -/
theorem nonempty_smallBasis_iff_exists_iso_roundedIdeal :
    Nonempty (SmallBasis.{v, u} D) ↔
      ∃ ab : AbstractBasis.{v}, Nonempty (VdcpoIso.{v} D (RoundedIdeal.{v} ab)) :=
  ⟨fun ⟨sb⟩ ↦ ⟨wayBelowAbstractBasis sb, ⟨idlWayBelowIso sb⟩⟩,
   fun ⟨ab, ⟨e⟩⟩ ↦ ⟨(idlSmallBasis ab).retract e.toEpPair.isScottRetract⟩⟩
/-- Unspecified small-basis formulation of the rounded-ideal presentation equivalence. -/
theorem hasUnspecifiedSmallBasis_iff_exists_iso_roundedIdeal :
    HasUnspecifiedSmallBasis.{v, u} D ↔
      ∃ ab : AbstractBasis.{v}, Nonempty (VdcpoIso.{v} D (RoundedIdeal.{v} ab)) :=
  hasUnspecifiedSmallBasis_iff_nonempty.trans nonempty_smallBasis_iff_exists_iso_roundedIdeal
/-- A `v`-dcpo `D` has a small compact basis if and only if `D` is isomorphic to
`RoundedIdeal.{v} ab` for some abstract `v`-basis `ab` whose relation is reflexive. -/
theorem nonempty_smallCompactBasis_iff_exists_refl_iso_roundedIdeal :
    Nonempty (SmallCompactBasis.{v, u} D) ↔
      ∃ ab : AbstractBasis.{v}, (∀ b : ab.Carrier, (ab.rel b b).Hold) ∧
        Nonempty (VdcpoIso.{v} D (RoundedIdeal.{v} ab)) := by
  refine ⟨fun ⟨scb⟩ ↦ ⟨belowAbstractBasis scb.toSmallBasis,
      refl_belowAbstractBasis scb.toSmallBasis, ⟨idlBelowIsoOfCompact scb⟩⟩, ?_⟩
  rintro ⟨ab, hrefl, ⟨e⟩⟩
  let sbD : SmallBasis.{v, u} D := (idlSmallBasis ab).retract e.toEpPair.isScottRetract
  exact ⟨sbD.toSmallCompactBasis fun b ↦
    e.symm.toEpPair.isVCompact_emb_iff.mpr (isVCompact_principalIdeal (hrefl b))⟩
/-- Unspecified small-compact-basis formulation of the reflexive rounded-ideal presentation. -/
theorem hasUnspecifiedSmallCompactBasis_iff_exists_refl_iso_roundedIdeal :
    HasUnspecifiedSmallCompactBasis.{v, u} D ↔
      ∃ ab : AbstractBasis.{v}, (∀ b : ab.Carrier, (ab.rel b b).Hold) ∧
        Nonempty (VdcpoIso.{v} D (RoundedIdeal.{v} ab)) :=
  hasUnspecifiedSmallCompactBasis_iff_nonempty.trans
    nonempty_smallCompactBasis_iff_exists_refl_iso_roundedIdeal
/-- Every `v`-dcpo `D` with a small basis is isomorphic to a `v`-dcpo with carrier in `Type (v + 1)`
and locally `v`-small order. -/
theorem exists_iso_vdcpo_locally_small_of_smallBasis (hD : HasUnspecifiedSmallBasis.{v, u} D) :
    ∃ E : BundledVdcpo.{v, v + 1},
      IsLocallySmallOrder.{v, v + 1} E ∧ Nonempty (VdcpoIso.{v} D E) := by
  obtain ⟨ab, ⟨e⟩⟩ := hasUnspecifiedSmallBasis_iff_exists_iso_roundedIdeal.mp hD
  exact ⟨⟨RoundedIdeal.{v} ab⟩, isLocallySmallOrder_roundedIdeal ab, ⟨e⟩⟩
end SmallBasisIdealCompletion

end Papers.arxiv_2301_12405
