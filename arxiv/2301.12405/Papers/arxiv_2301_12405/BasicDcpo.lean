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

public import Papers.arxiv_2301_12405.FoundationsBasic
public import PaperLib.Topology.Order.ScottLawson
public import PaperLib.Order.Domain.Algebraic
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Logic.Small.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.OmegaCompletePartialOrder
public import Mathlib.Order.ScottContinuity

/-!
# Basic Domain Theory: Directed Complete Posets, Exponentials, and Least Fixed Points

Chapter 3, Sections 3.2–3.3 and 3.5 (`mainmatter/basic-domain-theory.tex`) of Tom de Jong,
*Domain Theory in Constructive and Predicative Univalent Foundations* (`arXiv:2301.12405v8`),
formalized under standard Lean axioms (`posets-are-sets`, `def:supremum`, `def:local-smallness`,
`local-smallness-alt`, `Omega-as-pointed-dcpo`, `powersets-as-pointed-dcpos`,
`dcpo-has-sups-of-chains`, `continuous-implies-monotone`, `image-is-directed`,
`continuity-criterion`, `pointed-dcpos-sups`, `continuity-closure`, `isomorphism-is-strict`,
`def:continuous-retract`, `locally-small-retract`, `binary-product-universal-property`,
`continuous-in-both-arguments`, `exponential-universal-property`, `least-fixed-point`).
-/

@[expose] public section
namespace Papers.arxiv_2301_12405

/-! ## Posets, (semi)directed families, suprema, and `V`-dcpos -/

theorem poset_isHSet.{u} (P : Type u) [PartialOrder P] : IsHSet P :=
  let pairLe : ∀ p q : P, (p = q) → (p ≤ q ∧ q ≤ p) :=
    fun p _ e ↦ ⟨e ▸ le_refl p, e.symm ▸ le_refl p⟩
  isHSet_of_constant_endo (fun p q e ↦ le_antisymm (pairLe p q e).1 (pairLe p q e).2)
    (fun p q e₁ e₂ ↦ congrArg (fun h : p ≤ q ∧ q ≤ p ↦ le_antisymm h.1 h.2)
      (Subsingleton.elim (pairLe p q e₁) (pairLe p q e₂)))
/-- An indexed family `α : I → P` is semidirected if any two indices admit a common upper index. -/
def IsSemidirected.{v, u} {I : Type v} {P : Type u} [Preorder P] (α : I → P) : Prop :=
  ∀ i j : I, ∃ k : I, α i ≤ α k ∧ α j ≤ α k
/-- Propositional-truncation witness type for semidirectedness of `α : I → P`. -/
def IsSemidirectedType.{v, u} {I : Type v} {P : Type u} [Preorder P] (α : I → P) : Type v :=
  ∀ i j : I, Trunc { k : I // α i ≤ α k ∧ α j ≤ α k }
/-- An indexed family `α : I → P` is directed if `I` is nonempty and `α` is semidirected. -/
def IsDirectedFamily.{v, u} {I : Type v} {P : Type u} [Preorder P] (α : I → P) : Prop :=
  Nonempty I ∧ IsSemidirected α
/-- `x : P` is an upper bound of the indexed family `α : I → P`. -/
def IsUpperBoundFamily.{v, u} {I : Type v} {P : Type u} [Preorder P] (α : I → P) (x : P) : Prop :=
  ∀ i : I, α i ≤ x
/-- `x : P` is a least upper bound (supremum) of the indexed family `α : I → P`. -/
def IsSupFamily.{v, u} {I : Type v} {P : Type u} [Preorder P] (α : I → P) (x : P) : Prop :=
  IsUpperBoundFamily α x ∧ ∀ y : P, IsUpperBoundFamily α y → x ≤ y

section FamilyAPI
universe v u u₂
variable {I : Type v} {P : Type u}
section Preorder
variable [Preorder P]
instance instSubsingletonIsSemidirectedType (α : I → P) : Subsingleton (IsSemidirectedType α) :=
  @subsingleton_pi I _ fun _ ↦ @subsingleton_pi I _ fun _ ↦ inferInstance
theorem isSemidirected_iff_trunc {α : I → P} :
    Nonempty (∀ i j : I, Trunc { k : I // α i ≤ α k ∧ α j ≤ α k }) ↔ IsSemidirected α :=
  ⟨fun ⟨h⟩ i j ↦
     Trunc.ind (β := fun _ ↦ ∃ k, α i ≤ α k ∧ α j ≤ α k) (fun ⟨k, hk⟩ ↦ ⟨k, hk⟩) (h i j),
   fun h ↦ ⟨fun i j ↦ let ⟨k, hk⟩ := Classical.indefiniteDescription _ (h i j); Trunc.mk ⟨k, hk⟩⟩⟩
theorem isSemidirected_of_subsingleton [Subsingleton I] (α : I → P) : IsSemidirected α :=
  fun i j ↦ ⟨i, le_rfl, Subsingleton.elim j i ▸ le_rfl⟩
theorem IsDirectedFamily.nonempty {α : I → P} (hα : IsDirectedFamily α) : Nonempty I := hα.1
theorem IsDirectedFamily.semidirected {α : I → P} (hα : IsDirectedFamily α) :
    IsSemidirected α := hα.2
theorem isDirectedFamily_iff_trunc {α : I → P} :
    (Nonempty (Trunc I) ∧ Nonempty (∀ i j : I, Trunc { k : I // α i ≤ α k ∧ α j ≤ α k })) ↔
      IsDirectedFamily α := and_congr nonempty_trunc_iff isSemidirected_iff_trunc
theorem isDirectedFamily_iff_directedOn_range {α : I → P} :
    IsDirectedFamily α ↔ (Set.range α).Nonempty ∧ DirectedOn (· ≤ ·) (Set.range α) :=
  ⟨fun ⟨⟨i₀⟩, hdir⟩ ↦ ⟨⟨α i₀, i₀, rfl⟩, fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ ↦
      let ⟨k, hik, hjk⟩ := hdir i j; ⟨α k, ⟨k, rfl⟩, hi ▸ hik, hj ▸ hjk⟩⟩,
   fun ⟨⟨_, i₀, _⟩, hdir⟩ ↦ ⟨⟨i₀⟩, fun i j ↦
      let ⟨_, ⟨k, hk⟩, hik, hjk⟩ := hdir (α i) ⟨i, rfl⟩ (α j) ⟨j, rfl⟩; ⟨k, hk ▸ hik, hk ▸ hjk⟩⟩⟩
theorem isDirectedFamily_const [Nonempty I] (x : P) : IsDirectedFamily (fun _ : I ↦ x) :=
  ⟨‹Nonempty I›, fun i _ ↦ ⟨i, le_rfl, le_rfl⟩⟩
theorem isDirectedFamily_punit (x : P) : IsDirectedFamily (fun _ : PUnit.{v + 1} ↦ x) :=
  isDirectedFamily_const x
theorem isDirectedFamily_twoType {x y : P} (hxy : x ≤ y) : IsDirectedFamily
    (Sum.elim (fun _ : PUnit.{v + 1} ↦ x) (fun _ : PUnit.{v + 1} ↦ y) : TwoType.{v} → P) :=
  ⟨⟨twoZero⟩, fun i j ↦ ⟨twoOne, by rcases i with ⟨⟩ | ⟨⟩ <;> [exact hxy; exact le_rfl],
    by rcases j with ⟨⟩ | ⟨⟩ <;> [exact hxy; exact le_rfl]⟩⟩
theorem IsSemidirected.comp_monotone {E : Type u₂} [Preorder E] {α : I → P} (hα : IsSemidirected α)
    {f : P → E} (hf : Monotone f) : IsSemidirected (f ∘ α) :=
  fun i j ↦ let ⟨k, hik, hjk⟩ := hα i j; ⟨k, hf hik, hf hjk⟩
theorem IsDirectedFamily.comp_monotone {E : Type u₂} [Preorder E] {α : I → P}
    (hα : IsDirectedFamily α) {f : P → E} (hf : Monotone f) : IsDirectedFamily (f ∘ α) :=
  ⟨hα.1, hα.2.comp_monotone hf⟩
@[simp] theorem isUpperBoundFamily_iff_mem_upperBounds_range {α : I → P} {x : P} :
    IsUpperBoundFamily α x ↔ x ∈ upperBounds (Set.range α) := by
  simp [IsUpperBoundFamily, upperBounds]
@[simp] theorem isSupFamily_iff_isLUB_range {α : I → P} {x : P} :
    IsSupFamily α x ↔ IsLUB (Set.range α) x := by simp [IsSupFamily, IsLUB, IsLeast, lowerBounds]
end Preorder
theorem IsSupFamily.unique [PartialOrder P] {α : I → P} {x y : P} (hx : IsSupFamily α x)
    (hy : IsSupFamily α y) : x = y := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
instance instSubsingletonSupSubtype [PartialOrder P] (α : I → P) :
    Subsingleton { x : P // IsSupFamily α x } := ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ Subtype.ext (hx.unique hy)⟩
end FamilyAPI

section VdcpoSetup
universe v u
variable (D : Type u) [PartialOrder D]
/-- Data-level type witnessing `v`-directed completeness of a poset `D` via `Σ`-types. -/
def VdcpoData : Type (max (v + 1) u) :=
  ∀ {I : Type v} (α : I → D), IsDirectedFamily α → { x : D // IsSupFamily α x }
instance instSubsingletonVdcpoData : Subsingleton (VdcpoData.{v, u} D) :=
  ⟨fun d₁ d₂ ↦ funext fun _ ↦ funext fun α ↦ funext fun hα ↦ Subsingleton.elim (d₁ α hα) (d₂ α hα)⟩
/-- A poset `D : Type u` is a `v`-dcpo if every `Type v`-indexed directed family has a supremum. -/
@[univ_out_params u] class IsVdcpo : Prop where
  /-- Every `Type v`-indexed directed family in `D` has a least upper bound. -/
  exists_sup_of_directed : ∀ {I : Type v} (α : I → D), IsDirectedFamily α → ∃ x : D, IsSupFamily α x
theorem nonempty_vdcpoData_iff_isVdcpo : Nonempty (VdcpoData.{v, u} D) ↔ IsVdcpo.{v, u} D :=
  ⟨fun ⟨d⟩ ↦ ⟨fun α hα ↦ ⟨(d α hα).1, (d α hα).2⟩⟩,
   fun ⟨h⟩ ↦ ⟨fun α hα ↦ Classical.indefiniteDescription _ (h α hα)⟩⟩
end VdcpoSetup

section DirSupAPI
universe v u
variable {D : Type u} [PartialOrder D] [IsVdcpo.{v} D] {I : Type v}
/-- The supremum `⨆ α` in `D` of a `Type v`-indexed directed family `α : I → D`. -/
noncomputable def dirSup (α : I → D) (hα : IsDirectedFamily α) : D :=
  (IsVdcpo.exists_sup_of_directed α hα).choose
theorem isSupFamily_dirSup (α : I → D) (hα : IsDirectedFamily α) : IsSupFamily α (dirSup α hα) :=
  (IsVdcpo.exists_sup_of_directed α hα).choose_spec
theorem le_dirSup (α : I → D) (hα : IsDirectedFamily α) (i : I) : α i ≤ dirSup α hα :=
  (isSupFamily_dirSup α hα).1 i
theorem dirSup_le (α : I → D) (hα : IsDirectedFamily α) {y : D} (hy : ∀ i : I, α i ≤ y) :
    dirSup α hα ≤ y := (isSupFamily_dirSup α hα).2 y hy
@[simp] theorem dirSup_le_iff (α : I → D) (hα : IsDirectedFamily α) {y : D} :
    dirSup α hα ≤ y ↔ ∀ i : I, α i ≤ y := ⟨fun h i ↦ (le_dirSup α hα i).trans h, dirSup_le α hα⟩
theorem dirSup_eq_iff (α : I → D) (hα : IsDirectedFamily α) {x : D} :
    dirSup α hα = x ↔ IsSupFamily α x :=
  ⟨fun h ↦ h ▸ isSupFamily_dirSup α hα, fun hx ↦ (isSupFamily_dirSup α hα).unique hx⟩
theorem IsSupFamily.dirSup_eq {α : I → D} (hα : IsDirectedFamily α) {x : D} (hx : IsSupFamily α x) :
    dirSup α hα = x := (dirSup_eq_iff α hα).mpr hx
@[simp] theorem dirSup_const (x : D) (hα : IsDirectedFamily (fun _ : I ↦ x)) :
    dirSup (fun _ : I ↦ x) hα = x :=
  let ⟨i₀⟩ := hα.nonempty; le_antisymm (dirSup_le _ hα fun _ ↦ le_rfl) (le_dirSup _ hα i₀)
theorem dirSup_mono {α β : I → D} (hα : IsDirectedFamily α) (hβ : IsDirectedFamily β)
    (h : ∀ i, α i ≤ β i) : dirSup α hα ≤ dirSup β hβ :=
  dirSup_le α hα fun i ↦ (h i).trans (le_dirSup β hβ i)
end DirSupAPI

theorem dirSup_reindex.{v₁, v₂, u} {D : Type u} [PartialOrder D] [IsVdcpo.{v₁} D] [IsVdcpo.{v₂} D]
    {I : Type v₁} {J : Type v₂} (e : J ≃ I) (α : I → D) (hα : IsDirectedFamily α)
    (hαe : IsDirectedFamily (α ∘ e)) : dirSup (α ∘ e) hαe = dirSup α hα :=
  le_antisymm (dirSup_le _ hαe fun j ↦ le_dirSup α hα (e j))
    (dirSup_le α hα fun i ↦ by simpa [Function.comp] using le_dirSup (α ∘ e) hαe (e.symm i))
theorem isVdcpo_self_iff_isDirectedComplete.{u} (D : Type u) [PartialOrder D] :
    IsVdcpo.{u, u} D ↔ Order.IsDirectedComplete D := by
  refine ⟨fun h ↦ ⟨fun S hne hdir ↦ ?_⟩, fun h ↦ ⟨fun α hα ↦ ?_⟩⟩
  · obtain ⟨u, hu⟩ := h.exists_sup_of_directed (Subtype.val : { x : D // x ∈ S } → D)
      (by rw [isDirectedFamily_iff_directedOn_range, Subtype.range_coe]; exact ⟨hne, hdir⟩)
    exact ⟨u, by rwa [isSupFamily_iff_isLUB_range, Subtype.range_coe] at hu⟩
  · obtain ⟨hne, hdir⟩ := isDirectedFamily_iff_directedOn_range.mp hα
    exact let ⟨u, hu⟩ := h.exists_isLUB hne hdir; ⟨u, isSupFamily_iff_isLUB_range.mpr hu⟩

/-- Bundled `v`-dcpo with carrier in `Type u`. -/
structure BundledVdcpo.{v, u} : Type (u + 1) where
  /-- Underlying carrier type of the `v`-dcpo. -/
  carrier : Type u
  /-- Partial order instance on `carrier`. -/
  [instPartialOrder : PartialOrder carrier]
  /-- `v`-directed completeness instance on `carrier`. -/
  [instIsVdcpo : IsVdcpo.{v, u} carrier]
attribute [instance] BundledVdcpo.instPartialOrder BundledVdcpo.instIsVdcpo
instance instCoeSortBundledVdcpo.{v, u} : CoeSort BundledVdcpo.{v, u} (Type u) := ⟨(·.carrier)⟩
/-- Bundled pointed `v`-dcpo with carrier in `Type u` and least element `⊥`. -/
structure BundledPointedVdcpo.{v, u} extends BundledVdcpo.{v, u} where
  /-- Least-element instance on `carrier`. -/
  [instOrderBot : OrderBot carrier]
attribute [instance] BundledPointedVdcpo.instOrderBot
instance instCoeSortBundledPointedVdcpo.{v, u} :
    CoeSort BundledPointedVdcpo.{v, u} (Type u) := ⟨(·.carrier)⟩

/-! ## Local smallness, `Omega`, powersets, and `ω`-completeness -/

section LocalSmallness
universe v u
variable (D : Type u) [LE D]
/-- An ordered type `D` is locally `v`-small if every `PLift (x ≤ y)` is `v`-small. -/
def IsLocallySmallOrder : Prop := ∀ x y : D, Small.{v} (PLift (x ≤ y))
/-- Constructive data witnessing that every `PLift (x ≤ y)` in `D` has a `Type v` equivalent. -/
def LocallySmallOrderData : Type (max (v + 1) u) := ∀ x y : D, Σ T : Type v, T ≃ PLift (x ≤ y)
theorem nonempty_locallySmallOrderData_iff :
    Nonempty (LocallySmallOrderData.{v, u} D) ↔ IsLocallySmallOrder.{v, u} D :=
  ⟨fun ⟨d⟩ x y ↦ ⟨⟨(d x y).1, ⟨(d x y).2.symm⟩⟩⟩,
   fun h ↦ ⟨fun x y ↦ let _ := h x y; ⟨Shrink (PLift (x ≤ y)), (equivShrink _).symm⟩⟩⟩
/-- Equivalence characterizing `LocallySmallOrderData.{v, u} D` via a `Type v`-valued relation. -/
def locallySmallOrderDataEquiv :
    LocallySmallOrderData.{v, u} D ≃ (Σ R : D → D → Type v, ∀ x y : D, R x y ≃ PLift (x ≤ y)) :=
  (Equiv.piCongrRight fun _ ↦ piSigmaDistrEquiv).trans piSigmaDistrEquiv
theorem isLocallySmallOrder_iff_exists_equiv : IsLocallySmallOrder.{v, u} D ↔
    ∃ R : D → D → Type v, ∀ x y : D, Nonempty (R x y ≃ PLift (x ≤ y)) := by
  rw [← nonempty_locallySmallOrderData_iff, (locallySmallOrderDataEquiv D).nonempty_congr]
  exact ⟨fun ⟨⟨R, hR⟩⟩ ↦ ⟨R, fun x y ↦ ⟨hR x y⟩⟩,
         fun ⟨R, hR⟩ ↦ ⟨⟨R, fun x y ↦ Classical.choice (hR x y)⟩⟩⟩
end LocalSmallness

section OmegaAndPi
universe v u₁ u₂
variable {I : Type v} {X : Type u₁}
/-- Supremum of an arbitrary `Type v`-indexed family in `Omega.{v}`. -/
def omegaSup (α : I → Omega.{v}) : Omega.{v} := ⟨∃ i : I, (α i).Hold⟩
@[simp] theorem hold_omegaSup (α : I → Omega.{v}) : (omegaSup α).Hold ↔ ∃ i : I, (α i).Hold :=
  Iff.rfl
theorem isSupFamily_omegaSup (α : I → Omega.{v}) : IsSupFamily α (omegaSup α) :=
  ⟨fun i h ↦ ⟨i, h⟩, fun _ hy ⟨i, hi⟩ ↦ hy i hi⟩
instance instIsVdcpoOmega : IsVdcpo.{v, v + 1} Omega.{v} :=
  ⟨fun α _ ↦ ⟨omegaSup α, isSupFamily_omegaSup α⟩⟩
/-- Explicit `Type v` local-smallness witness `(P.El → Q.El) ≃ PLift (P ≤ Q)` for `Omega.{v}`. -/
def locallySmallOrderData_omega : LocallySmallOrderData.{v, v + 1} Omega.{v} :=
  fun P Q ↦ ⟨P.El → Q.El, ⟨fun f ↦ ⟨fun hP ↦ (f (ULift.up ⟨hP⟩)).down.down⟩,
    fun h p ↦ ULift.up ⟨h.down p.down.down⟩, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩⟩
theorem isLocallySmallOrder_omega : IsLocallySmallOrder.{v, v + 1} Omega.{v} :=
  (nonempty_locallySmallOrderData_iff Omega.{v}).mp ⟨locallySmallOrderData_omega⟩
/-- Pointwise union supremum of an arbitrary `Type v`-indexed family `α : I → X → Omega.{v}`. -/
def powersetSup (α : I → X → Omega.{v}) (x : X) : Omega.{v} := omegaSup (fun i ↦ α i x)
@[simp] theorem hold_powersetSup (α : I → X → Omega.{v}) (x : X) :
    (powersetSup α x).Hold ↔ ∃ i : I, (α i x).Hold := Iff.rfl
theorem isSupFamily_powersetSup (α : I → X → Omega.{v}) : IsSupFamily α (powersetSup α) :=
  ⟨fun i _ h ↦ ⟨i, h⟩, fun _ hB x ⟨i, hi⟩ ↦ hB i x hi⟩
instance instIsVdcpoPi {D : X → Type u₂} [∀ x, PartialOrder (D x)] [∀ x, IsVdcpo.{v} (D x)] :
    IsVdcpo.{v, max u₁ u₂} (∀ x : X, D x) where
  exists_sup_of_directed α hα :=
    let hαx : ∀ x : X, IsDirectedFamily (fun i ↦ α i x) := fun x ↦
      ⟨hα.1, fun i j ↦ let ⟨k, hik, hjk⟩ := hα.2 i j; ⟨k, hik x, hjk x⟩⟩
    ⟨fun x ↦ dirSup (fun i ↦ α i x) (hαx x), ⟨fun i x ↦ le_dirSup (fun j ↦ α j x) (hαx x) i,
      fun _ hg x ↦ dirSup_le (fun j ↦ α j x) (hαx x) fun i ↦ hg i x⟩⟩
/-- Explicit local `v`-smallness witness for `(Y → Omega.{v})` over `Y : Type v`. -/
def locallySmallOrderData_fun_omega (Y : Type v) :
    LocallySmallOrderData.{v, v + 1} (Y → Omega.{v}) :=
  fun A B ↦ ⟨∀ x : Y, (A x).El → (B x).El, ⟨fun f ↦ ⟨fun x hAx ↦ (f x (ULift.up ⟨hAx⟩)).down.down⟩,
    fun h x p ↦ ULift.up ⟨h.down x p.down.down⟩, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩⟩
theorem isLocallySmallOrder_fun_omega (Y : Type v) :
    IsLocallySmallOrder.{v, v + 1} (Y → Omega.{v}) :=
  (nonempty_locallySmallOrderData_iff (Y → Omega.{v})).mp ⟨locallySmallOrderData_fun_omega Y⟩
end OmegaAndPi

section NatChainAPI
universe v u
variable {D : Type u}
/-- Lift a sequence `c : ℕ → D` along `univLiftEquiv.{0, v} ℕ` to a `Type v`-indexed family. -/
def liftNatChain (c : ℕ → D) : univLift.{0, v} ℕ → D := fun p ↦ c ((univLiftEquiv.{0, v} ℕ).symm p)
@[simp] theorem liftNatChain_apply (c : ℕ → D) (p : univLift.{0, v} ℕ) :
    liftNatChain.{v} c p = c p.1 := rfl
theorem isDirectedFamily_liftNatChain [Preorder D] {c : ℕ → D} (hc : Monotone c) :
    IsDirectedFamily (liftNatChain.{v} c) :=
  ⟨⟨(0, PUnit.unit)⟩, fun ⟨m, _⟩ ⟨n, _⟩ ↦
    ⟨(max m n, PUnit.unit), hc (Nat.le_max_left m n), hc (Nat.le_max_right m n)⟩⟩
section VdcpoChain
variable [PartialOrder D] [IsVdcpo.{v} D] (c : ℕ → D) (hc : Monotone c)
/-- Chosen supremum of a monotone sequence `c : ℕ → D` in a `v`-dcpo `D`. -/
noncomputable def natChainSup : D := dirSup (liftNatChain.{v} c) (isDirectedFamily_liftNatChain hc)
theorem isSupFamily_natChainSup : IsSupFamily c (natChainSup.{v} c hc) :=
  ⟨fun n ↦ le_dirSup (liftNatChain.{v} c) (isDirectedFamily_liftNatChain hc) (n, PUnit.unit),
   fun _ hy ↦ dirSup_le (liftNatChain.{v} c) (isDirectedFamily_liftNatChain hc) fun ⟨n, _⟩ ↦ hy n⟩
theorem exists_sup_nat_chain (hc : Monotone c) : ∃ x : D, IsSupFamily c x :=
  ⟨natChainSup.{v} c hc, isSupFamily_natChainSup c hc⟩
theorem le_natChainSup (n : ℕ) : c n ≤ natChainSup.{v} c hc := (isSupFamily_natChainSup c hc).1 n
theorem natChainSup_le {y : D} (hy : ∀ n : ℕ, c n ≤ y) : natChainSup.{v} c hc ≤ y :=
  (isSupFamily_natChainSup c hc).2 y hy
@[simp] theorem natChainSup_le_iff {y : D} : natChainSup.{v} c hc ≤ y ↔ ∀ n : ℕ, c n ≤ y :=
  ⟨fun h n ↦ (le_natChainSup c hc n).trans h, natChainSup_le c hc⟩
/-- Canonical `OmegaCompletePartialOrder` structure induced by any `IsVdcpo.{v} D` instance. -/
@[instance_reducible] noncomputable def toOmegaCompletePartialOrder : OmegaCompletePartialOrder D :=
  { ‹PartialOrder D› with ωSup c := natChainSup.{v} c c.monotone
                          le_ωSup c := le_natChainSup c c.monotone
                          ωSup_le c _ := natChainSup_le c c.monotone }
end VdcpoChain
end NatChainAPI

/-! ## Scott continuous maps, strictness, semidirected suprema, isomorphisms, and retracts -/

section ContinuityAPI
universe v u₁ u₂ u₃
variable {D : Type u₁} {E : Type u₂} {E' : Type u₃}
  [PartialOrder D] [PartialOrder E] [PartialOrder E'] [IsVdcpo.{v} D]
/-- A function `f : D → E` is `v`-Scott continuous if it preserves `Type v`-indexed `dirSup`. -/
def IsVdcpoContinuous (f : D → E) : Prop :=
  ∀ {I : Type v} (α : I → D) (hα : IsDirectedFamily α), IsSupFamily (f ∘ α) (f (dirSup α hα))
/-- Data-level witness type for `IsVdcpoContinuous.{v} f`, which is a subsingleton. -/
def VdcpoContinuousData (f : D → E) : Type (max (v + 1) u₁) :=
  ∀ {I : Type v} (α : I → D) (hα : IsDirectedFamily α),
    PLift (IsSupFamily (f ∘ α) (f (dirSup α hα)))
instance instSubsingletonVdcpoContinuousData (f : D → E) :
    Subsingleton (VdcpoContinuousData.{v} f) :=
  ⟨fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _⟩
theorem IsVdcpoContinuous.monotone {f : D → E} (hf : IsVdcpoContinuous.{v} f) : Monotone f := by
  intro x y hxy; let α : TwoType.{v} → D := Sum.elim (fun _ ↦ x) (fun _ ↦ y)
  have hα := isDirectedFamily_twoType hxy
  have hsup : dirSup α hα = y := IsSupFamily.dirSup_eq hα
    ⟨fun i ↦ by rcases i with ⟨⟩ | ⟨⟩ <;> [exact hxy; exact le_rfl], fun _ hz ↦ hz twoOne⟩
  exact hsup ▸ ((hf α hα).1 twoZero : f (α twoZero) ≤ f (dirSup α hα))
theorem IsVdcpoContinuous.id : IsVdcpoContinuous.{v} (id : D → D) := isSupFamily_dirSup
theorem IsVdcpoContinuous.const (y : E) : IsVdcpoContinuous.{v} (fun _ : D ↦ y) :=
  fun _ hα ↦ let ⟨i₀⟩ := hα.nonempty; ⟨fun _ ↦ le_rfl, fun _ hz ↦ hz i₀⟩
section CodomainVdcpo
variable [IsVdcpo.{v} E]
theorem isVdcpoContinuous_of_monotone_iff {f : D → E} (hf : Monotone f) :
    IsVdcpoContinuous.{v} f ↔ ∀ {I : Type v} (α : I → D) (hα : IsDirectedFamily α),
      f (dirSup α hα) ≤ dirSup (f ∘ α) (hα.comp_monotone hf) :=
  ⟨fun hcont _ α hα ↦ (hcont α hα).2 _ (le_dirSup (f ∘ α) (hα.comp_monotone hf)),
   fun hle _ α hα ↦ ⟨fun i ↦ hf (le_dirSup α hα i),
     fun _ hy ↦ (hle α hα).trans (dirSup_le (f ∘ α) (hα.comp_monotone hf) hy)⟩⟩
theorem isVdcpoContinuous_iff_monotone_and_le {f : D → E} :
    IsVdcpoContinuous.{v} f ↔ ∃ hf : Monotone f, ∀ {I : Type v} (α : I → D)
      (hα : IsDirectedFamily α), f (dirSup α hα) ≤ dirSup (f ∘ α) (hα.comp_monotone hf) :=
  ⟨fun h ↦ ⟨IsVdcpoContinuous.monotone h,
      (isVdcpoContinuous_of_monotone_iff (IsVdcpoContinuous.monotone h)).mp h⟩,
   fun ⟨hf, hle⟩ ↦ (isVdcpoContinuous_of_monotone_iff hf).mpr hle⟩
theorem IsVdcpoContinuous.comp {g : E → E'} {f : D → E} (hg : IsVdcpoContinuous.{v} g)
    (hf : IsVdcpoContinuous.{v} f) : IsVdcpoContinuous.{v} (g ∘ f) := fun α hα ↦ by
  have hm := IsVdcpoContinuous.monotone hf
  have hfeq := (IsSupFamily.dirSup_eq (hα.comp_monotone hm) (hf α hα)).symm
  simpa [Function.comp_def, hfeq] using hg (f ∘ α) (hα.comp_monotone hm)
end CodomainVdcpo
end ContinuityAPI

theorem isVdcpoContinuous_self_iff_scottContinuous.{u₁, u₂} {D : Type u₁} {E : Type u₂}
    [PartialOrder D] [PartialOrder E] [IsVdcpo.{u₁} D] {f : D → E} :
    IsVdcpoContinuous.{u₁} f ↔ ScottContinuous f := by
  refine ⟨fun hf S hne hdir a ha ↦ ?_, fun hf I α hα ↦ ?_⟩
  · have hα : IsDirectedFamily (Subtype.val : { x : D // x ∈ S } → D) := by
      rw [isDirectedFamily_iff_directedOn_range, Subtype.range_coe]; exact ⟨hne, hdir⟩
    have hsup := IsSupFamily.dirSup_eq hα (by simpa [Subtype.range_coe] using ha)
    simpa [hsup, Set.range_comp, Subtype.range_coe] using isSupFamily_iff_isLUB_range.mp (hf _ hα)
  · obtain ⟨hne, hdir⟩ := isDirectedFamily_iff_directedOn_range.mp hα
    simpa [Set.range_comp] using
      hf hne hdir (isSupFamily_iff_isLUB_range.mp (isSupFamily_dirSup α hα))
/-- Negation `P ↦ ¬ P` on `Omega.{v}`, which is neither monotone nor Scott continuous. -/
def omegaNot.{v} (P : Omega.{v}) : Omega.{v} := ⟨¬ P.Hold⟩
theorem not_monotone_omegaNot.{v} : ¬ Monotone omegaNot.{v} :=
  fun hm ↦ hm (bot_le : (⊥ : Omega.{v}) ≤ ⊤) Omega.not_hold_bot Omega.hold_top
theorem not_isVdcpoContinuous_omegaNot.{v} : ¬ IsVdcpoContinuous.{v} omegaNot.{v} :=
  fun hc ↦ not_monotone_omegaNot (IsVdcpoContinuous.monotone hc)

/-- Bundled `v`-Scott continuous morphism between `v`-dcpos `D` and `E`. -/
structure VScottHom.{v, u₁, u₂} (D : Type u₁) (E : Type u₂)
    [PartialOrder D] [PartialOrder E] [IsVdcpo.{v} D] [IsVdcpo.{v} E] where
  /-- Underlying function of a `v`-Scott continuous morphism. -/
  toFun : D → E
  /-- Proof that `toFun` preserves `Type v`-indexed directed suprema. -/
  continuous' : IsVdcpoContinuous.{v} toFun

section VScottHomAPI
universe v u₁ u₂ u₃ u₄
variable {D : Type u₁} {E : Type u₂} {E' : Type u₃} {F : Type u₄}
  [PartialOrder D] [PartialOrder E] [PartialOrder E'] [PartialOrder F]
  [IsVdcpo.{v} D] [IsVdcpo.{v} E] [IsVdcpo.{v} E'] [IsVdcpo.{v} F]
instance instFunLikeVScottHom : FunLike (VScottHom.{v} D E) D E :=
  ⟨VScottHom.toFun, fun | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl⟩
/-- Identity `VScottHom` on a `v`-dcpo `D`. -/
def VScottHom.id : VScottHom.{v} D D := ⟨_root_.id, IsVdcpoContinuous.id⟩
/-- Constant `VScottHom` taking every element of `D` to `y : E`. -/
def VScottHom.const (y : E) : VScottHom.{v} D E := ⟨fun _ ↦ y, IsVdcpoContinuous.const y⟩
/-- Composition of bundled `VScottHom` morphisms. -/
def VScottHom.comp (g : VScottHom.{v} E E') (f : VScottHom.{v} D E) : VScottHom.{v} D E' :=
  ⟨g ∘ f, IsVdcpoContinuous.comp.{v} g.continuous' f.continuous'⟩
@[ext] theorem VScottHom.ext {f g : VScottHom.{v} D E} (h : ∀ x : D, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp] theorem VScottHom.coe_mk (f : D → E) (hf : IsVdcpoContinuous.{v} f) :
    ⇑(VScottHom.mk f hf : VScottHom.{v} D E) = f := rfl
@[simp] theorem VScottHom.mk_apply (f : D → E) (hf : IsVdcpoContinuous.{v} f) (x : D) :
    (VScottHom.mk f hf : VScottHom.{v} D E) x = f x := rfl
theorem VScottHom.continuous (f : VScottHom.{v} D E) : IsVdcpoContinuous.{v} f := f.continuous'
theorem VScottHom.monotone (f : VScottHom.{v} D E) : Monotone f :=
  IsVdcpoContinuous.monotone f.continuous
/-- Forgetful conversion from `VScottHom.{v} D E` to a bundled monotone `OrderHom`. -/
def VScottHom.toOrderHom (f : VScottHom.{v} D E) : D →o E := ⟨f, f.monotone⟩
theorem VScottHom.map_dirSup (f : VScottHom.{v} D E) {I : Type v} (α : I → D)
    (hα : IsDirectedFamily α) : f (dirSup α hα) = dirSup (f ∘ α) (hα.comp_monotone f.monotone) :=
  (IsSupFamily.dirSup_eq (hα.comp_monotone f.monotone) (f.continuous α hα)).symm
theorem VScottHom.map_natChainSup (f : VScottHom.{v} D E) (c : ℕ → D) (hc : Monotone c) :
    f (natChainSup.{v} c hc) = natChainSup.{v} (f ∘ c) (f.monotone.comp hc) :=
  f.map_dirSup (liftNatChain.{v} c) (isDirectedFamily_liftNatChain hc)
@[simp] theorem VScottHom.id_apply (x : D) : (VScottHom.id : VScottHom.{v} D D) x = x := rfl
@[simp] theorem VScottHom.const_apply (y : E) (x : D) :
    (VScottHom.const y : VScottHom.{v} D E) x = y := rfl
@[simp] theorem VScottHom.comp_apply (g : VScottHom.{v} E E') (f : VScottHom.{v} D E) (x : D) :
    (g.comp f) x = g (f x) := by rfl
@[simp] theorem VScottHom.comp_id (f : VScottHom.{v} D E) : f.comp VScottHom.id = f := by ext; rfl
@[simp] theorem VScottHom.id_comp (f : VScottHom.{v} D E) : VScottHom.id.comp f = f := by ext; rfl
theorem VScottHom.comp_assoc (h : VScottHom.{v} E' F) (g : VScottHom.{v} E E')
    (f : VScottHom.{v} D E) : (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl
end VScottHomAPI

section StrictAPI
universe u₁ u₂ u₃
variable {D : Type u₁} {E : Type u₂} {E' : Type u₃}
  [PartialOrder D] [PartialOrder E] [PartialOrder E'] [OrderBot D] [OrderBot E] [OrderBot E']
/-- A map between posets with least elements is strict if it preserves `⊥`. -/
def IsStrictMap (f : D → E) : Prop := f ⊥ = ⊥
@[simp] theorem isStrictMap_iff {f : D → E} : IsStrictMap f ↔ f ⊥ = ⊥ := Iff.rfl
theorem isStrictMap_id : IsStrictMap (id : D → D) := rfl
theorem IsStrictMap.comp {g : E → E'} {f : D → E} (hg : IsStrictMap g) (hf : IsStrictMap f) :
    IsStrictMap (g ∘ f) := by simp only [IsStrictMap, Function.comp_apply] at hg hf ⊢; rw [hf, hg]
end StrictAPI

/-- Extend an indexed family `α : I → D` in a pointed poset by adjoining `⊥` over `PUnit`. -/
def hatFamily.{v, u} {D : Type u} [LE D] [OrderBot D] {I : Type v} (α : I → D) :
    I ⊕ PUnit.{v + 1} → D := Sum.elim α (fun _ ↦ ⊥)
theorem isDirectedFamily_hatFamily.{v, u} {D : Type u} [PartialOrder D] [OrderBot D] {I : Type v}
    {α : I → D} (hα : IsSemidirected α) : IsDirectedFamily (hatFamily α) :=
  ⟨⟨Sum.inr PUnit.unit⟩, fun
    | Sum.inl i, Sum.inl j => let ⟨k, h₁, h₂⟩ := hα i j; ⟨Sum.inl k, h₁, h₂⟩
    | Sum.inl i, Sum.inr _ => ⟨Sum.inl i, le_rfl, bot_le⟩
    | Sum.inr _, Sum.inl j => ⟨Sum.inl j, bot_le, le_rfl⟩
    | Sum.inr _, Sum.inr _ => ⟨Sum.inr PUnit.unit, le_rfl, le_rfl⟩⟩

section SemidirSupAPI
universe v u u₂
variable {D : Type u} {E : Type u₂} [PartialOrder D] [PartialOrder E]
  [IsVdcpo.{v} D] [IsVdcpo.{v} E] [OrderBot D] [OrderBot E] {I : Type v}
/-- Supremum `⋁ α` of a `Type v`-indexed semidirected family in a pointed `v`-dcpo `D`. -/
noncomputable def semidirSup (α : I → D) (hα : IsSemidirected α) : D :=
  dirSup (hatFamily α) (isDirectedFamily_hatFamily hα)
/-- Supremum of a family indexed by a subsingleton `P : Type v` in a pointed `v`-dcpo `D`. -/
noncomputable def subsingletonSup {P : Type v} [Subsingleton P] (α : P → D) : D :=
  semidirSup α (isSemidirected_of_subsingleton α)
theorem isSupFamily_semidirSup (α : I → D) (hα : IsSemidirected α) :
    IsSupFamily α (semidirSup α hα) :=
  ⟨fun i ↦ le_dirSup (hatFamily α) (isDirectedFamily_hatFamily hα) (Sum.inl i),
   fun _ hy ↦ dirSup_le (hatFamily α) (isDirectedFamily_hatFamily hα) fun
     | Sum.inl i => hy i | Sum.inr _ => bot_le⟩
theorem le_semidirSup (α : I → D) (hα : IsSemidirected α) (i : I) : α i ≤ semidirSup α hα :=
  (isSupFamily_semidirSup α hα).1 i
theorem semidirSup_le (α : I → D) (hα : IsSemidirected α) {y : D} (hy : ∀ i : I, α i ≤ y) :
    semidirSup α hα ≤ y := (isSupFamily_semidirSup α hα).2 y hy
@[simp] theorem semidirSup_le_iff (α : I → D) (hα : IsSemidirected α) {y : D} :
    semidirSup α hα ≤ y ↔ ∀ i : I, α i ≤ y :=
  ⟨fun h i ↦ (le_semidirSup α hα i).trans h, semidirSup_le α hα⟩
theorem semidirSup_eq_iff (α : I → D) (hα : IsSemidirected α) {x : D} :
    semidirSup α hα = x ↔ IsSupFamily α x :=
  ⟨fun h ↦ h ▸ isSupFamily_semidirSup α hα, fun hx ↦ (isSupFamily_semidirSup α hα).unique hx⟩
@[simp] theorem semidirSup_empty [IsEmpty I] (α : I → D) (hα : IsSemidirected α) :
    semidirSup α hα = ⊥ := le_antisymm (semidirSup_le α hα isEmptyElim) bot_le
theorem isSupFamily_subsingletonSup {P : Type v} [Subsingleton P] (α : P → D) :
    IsSupFamily α (subsingletonSup α) := isSupFamily_semidirSup α (isSemidirected_of_subsingleton α)
theorem le_subsingletonSup {P : Type v} [Subsingleton P] (α : P → D) (p : P) :
    α p ≤ subsingletonSup α := le_semidirSup α (isSemidirected_of_subsingleton α) p
theorem subsingletonSup_le {P : Type v} [Subsingleton P] (α : P → D) {y : D}
    (hy : ∀ p : P, α p ≤ y) : subsingletonSup α ≤ y :=
  semidirSup_le α (isSemidirected_of_subsingleton α) hy
@[simp] theorem subsingletonSup_le_iff {P : Type v} [Subsingleton P] (α : P → D) {y : D} :
    subsingletonSup α ≤ y ↔ ∀ p : P, α p ≤ y :=
  semidirSup_le_iff α (isSemidirected_of_subsingleton α)
theorem subsingletonSup_eq_of_inh {P : Type v} [Subsingleton P] (α : P → D) (p : P) :
    subsingletonSup α = α p :=
  le_antisymm (subsingletonSup_le α fun q ↦ Subsingleton.elim q p ▸ le_rfl) (le_subsingletonSup α p)
@[simp] theorem subsingletonSup_eq_bot_of_isEmpty {P : Type v} [Subsingleton P] [IsEmpty P]
    (α : P → D) : subsingletonSup α = ⊥ := semidirSup_empty α (isSemidirected_of_subsingleton α)
theorem IsVdcpoContinuous.map_semidirSup {f : D → E} (hf : IsVdcpoContinuous.{v} f)
    (hstrict : IsStrictMap f) (α : I → D) (hα : IsSemidirected α) :
    f (semidirSup α hα) =
      semidirSup (f ∘ α) (hα.comp_monotone (IsVdcpoContinuous.monotone hf)) := by
  have hhat : f ∘ hatFamily α = hatFamily (f ∘ α) :=
    funext fun | Sum.inl _ => rfl | Sum.inr _ => hstrict
  have hsup := hf (hatFamily α) (isDirectedFamily_hatFamily hα); rw [hhat] at hsup
  exact (IsSupFamily.dirSup_eq
    (isDirectedFamily_hatFamily (hα.comp_monotone (IsVdcpoContinuous.monotone hf))) hsup).symm
theorem IsVdcpoContinuous.map_subsingletonSup {f : D → E} (hf : IsVdcpoContinuous.{v} f)
    (hstrict : IsStrictMap f) {P : Type v} [Subsingleton P] (α : P → D) :
    f (subsingletonSup α) = subsingletonSup (f ∘ α) := by
  simpa [subsingletonSup] using
    IsVdcpoContinuous.map_semidirSup hf hstrict α (isSemidirected_of_subsingleton α)
theorem VScottHom.map_semidirSup (f : VScottHom.{v} D E) (hstrict : IsStrictMap f) (α : I → D)
    (hα : IsSemidirected α) :
    f (semidirSup α hα) = semidirSup (f ∘ α) (hα.comp_monotone f.monotone) :=
  IsVdcpoContinuous.map_semidirSup f.continuous hstrict α hα
theorem VScottHom.map_subsingletonSup (f : VScottHom.{v} D E) (hstrict : IsStrictMap f)
    {P : Type v} [Subsingleton P] (α : P → D) : f (subsingletonSup α) = subsingletonSup (f ∘ α) :=
  IsVdcpoContinuous.map_subsingletonSup f.continuous hstrict α
end SemidirSupAPI

theorem pointed_isVdcpo_iff_forall_semidirected_sup.{v, u} (D : Type u) [PartialOrder D] :
    (Nonempty (OrderBot D) ∧ IsVdcpo.{v, u} D) ↔
      ∀ {I : Type v} (α : I → D), IsSemidirected α → ∃ x : D, IsSupFamily α x :=
  ⟨fun ⟨⟨_⟩, _⟩ _ α hα ↦ ⟨semidirSup α hα, isSupFamily_semidirSup α hα⟩, fun h ↦
    let ⟨b, hb⟩ := h (I := PEmpty.{v + 1}) PEmpty.elim isEmptyElim
    ⟨⟨{ bot := b, bot_le := fun y ↦ hb.2 y isEmptyElim }⟩, ⟨fun α hα ↦ h α hα.2⟩⟩⟩

/-- Isomorphism between two `v`-dcpos given by mutually inverse `VScottHom` morphisms. -/
structure VdcpoIso.{v, u₁, u₂} (D : Type u₁) (E : Type u₂)
    [PartialOrder D] [PartialOrder E] [IsVdcpo.{v} D] [IsVdcpo.{v} E] where
  /-- Forward `VScottHom` morphism. -/
  toHom : VScottHom.{v} D E
  /-- Inverse `VScottHom` morphism. -/
  invHom : VScottHom.{v} E D
  /-- Left-inverse identity `invHom (toHom x) = x`. -/
  left_inv : ∀ x : D, invHom (toHom x) = x
  /-- Right-inverse identity `toHom (invHom y) = y`. -/
  right_inv : ∀ y : E, toHom (invHom y) = y
/-- Scott continuous section-retraction data witnessing that `D` is a `v`-Scott retract of `E`. -/
structure VScottRetract.{v, u₁, u₂} (D : Type u₁) (E : Type u₂)
    [PartialOrder D] [PartialOrder E] [IsVdcpo.{v} D] [IsVdcpo.{v} E] where
  /-- Scott continuous section `D → E`. -/
  sec : VScottHom.{v} D E
  /-- Scott continuous retraction `E → D`. -/
  ret : VScottHom.{v} E D
  /-- Retraction identity `ret (sec x) = x`. -/
  ret_sec : ∀ x : D, ret (sec x) = x

/-- Reflexive `VdcpoIso` on a `v`-dcpo `D`. -/
def VdcpoIso.refl.{v, u} (D : Type u) [PartialOrder D] [IsVdcpo.{v} D] : VdcpoIso.{v} D D :=
  ⟨VScottHom.id, VScottHom.id, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Reflexivity of `VScottRetract`. -/
def VScottRetract.refl.{v, u} (D : Type u) [PartialOrder D] [IsVdcpo.{v} D] :
    VScottRetract.{v} D D := ⟨VScottHom.id, VScottHom.id, fun _ ↦ rfl⟩

section IsoAndRetractAPI
universe v u₁ u₂ u₃
variable {D : Type u₁} {E : Type u₂} {F : Type u₃}
  [PartialOrder D] [PartialOrder E] [PartialOrder F] [IsVdcpo.{v} D] [IsVdcpo.{v} E] [IsVdcpo.{v} F]
instance instFunLikeVdcpoIso : FunLike (VdcpoIso.{v} D E) D E where
  coe e := e.toHom
  coe_injective e₁ e₂ h := by
    have hto : e₁.toHom = e₂.toHom := DFunLike.coe_injective h
    have hinv : e₁.invHom = e₂.invHom := VScottHom.ext fun y ↦ by
      rw [← e₁.left_inv (e₂.invHom y), congrArg (· (e₂.invHom y)) hto, e₂.right_inv]
    cases e₁; cases e₂; cases hto; cases hinv; rfl
@[ext] theorem VdcpoIso.ext {e₁ e₂ : VdcpoIso.{v} D E} (h : ∀ x : D, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Inverse of a `VdcpoIso`. -/
def VdcpoIso.symm (e : VdcpoIso.{v} D E) : VdcpoIso.{v} E D :=
  ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩
/-- Composition of `VdcpoIso` isomorphisms. -/
def VdcpoIso.trans (e₁ : VdcpoIso.{v} D E) (e₂ : VdcpoIso.{v} E F) : VdcpoIso.{v} D F :=
  ⟨e₂.toHom.comp e₁.toHom, e₁.invHom.comp e₂.invHom,
   fun x ↦ by simp [e₂.left_inv, e₁.left_inv], fun z ↦ by simp [e₁.right_inv, e₂.right_inv]⟩
@[simp] theorem VdcpoIso.symm_apply_apply (e : VdcpoIso.{v} D E) (x : D) : e.symm (e x) = x :=
  e.left_inv x
@[simp] theorem VdcpoIso.apply_symm_apply (e : VdcpoIso.{v} D E) (y : E) : e (e.symm y) = y :=
  e.right_inv y
@[simp] theorem VdcpoIso.map_le_map_iff (e : VdcpoIso.{v} D E) {x y : D} : e x ≤ e y ↔ x ≤ y :=
  ⟨fun h ↦ e.left_inv x ▸ e.left_inv y ▸ e.invHom.monotone h, fun h ↦ e.toHom.monotone h⟩
/-- Convert a `VdcpoIso.{v} D E` into an `OrderIso` (`D ≃o E`). -/
def VdcpoIso.toOrderIso (e : VdcpoIso.{v} D E) : D ≃o E :=
  ⟨⟨e, e.symm, e.left_inv, e.right_inv⟩, e.map_le_map_iff⟩
omit [IsVdcpo.{v} E] in
theorem OrderIso.isVdcpoContinuous (e : D ≃o E) : IsVdcpoContinuous.{v} e :=
  fun α hα ↦ ⟨fun i ↦ e.monotone (le_dirSup α hα i),
    fun _ hy ↦ e.le_symm_apply.mp (dirSup_le α hα fun i ↦ e.le_symm_apply.mpr (hy i))⟩
/-- Promote any `OrderIso` between `v`-dcpos to a `VdcpoIso.{v} D E`. -/
def VdcpoIso.ofOrderIso (e : D ≃o E) : VdcpoIso.{v} D E :=
  ⟨⟨e, OrderIso.isVdcpoContinuous e⟩, ⟨e.symm, OrderIso.isVdcpoContinuous e.symm⟩,
   e.left_inv, e.right_inv⟩
@[simp] theorem VdcpoIso.map_bot [OrderBot D] [OrderBot E] (e : VdcpoIso.{v} D E) : e ⊥ = ⊥ :=
  le_antisymm (e.apply_symm_apply ⊥ ▸ e.toHom.monotone bot_le) bot_le
theorem VdcpoIso.isStrictMap [OrderBot D] [OrderBot E] (e : VdcpoIso.{v} D E) : IsStrictMap e :=
  e.map_bot
@[simp] theorem VScottRetract.ret_sec_apply (sr : VScottRetract.{v} D E) (x : D) :
    sr.ret (sr.sec x) = x := sr.ret_sec x
/-- Underlying type-level `SectionRetract D E` of a `VScottRetract`. -/
def VScottRetract.toSectionRetract (sr : VScottRetract.{v} D E) : SectionRetract D E :=
  ⟨sr.sec, sr.ret, sr.ret_sec⟩
/-- Transitivity of `VScottRetract`. -/
def VScottRetract.trans (sr₁ : VScottRetract.{v} D E) (sr₂ : VScottRetract.{v} E F) :
    VScottRetract.{v} D F := ⟨sr₂.sec.comp sr₁.sec, sr₁.ret.comp sr₂.ret, fun x ↦ by simp⟩
@[simp] theorem VScottRetract.sec_le_sec_iff (sr : VScottRetract.{v} D E) {x y : D} :
    sr.sec x ≤ sr.sec y ↔ x ≤ y :=
  ⟨fun h ↦ by simpa using sr.ret.monotone h, fun h ↦ sr.sec.monotone h⟩
theorem VScottRetract.sec_injective (sr : VScottRetract.{v} D E) : Function.Injective sr.sec :=
  Function.LeftInverse.injective sr.ret_sec
/-- Constructive transfer of `LocallySmallOrderData.{v}` from `E` to any `VScottRetract` `D`. -/
def locallySmallOrderData_of_scottRetract (sr : VScottRetract.{v} D E)
    (hE : LocallySmallOrderData.{v} E) : LocallySmallOrderData.{v} D :=
  fun x y ↦ ⟨(hE (sr.sec x) (sr.sec y)).1, (hE (sr.sec x) (sr.sec y)).2.trans
    ⟨fun h ↦ ⟨sr.sec_le_sec_iff.mp h.down⟩, fun h ↦ ⟨sr.sec_le_sec_iff.mpr h.down⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
theorem isLocallySmallOrder_of_scottRetract (sr : VScottRetract.{v} D E)
    (hE : IsLocallySmallOrder.{v} E) : IsLocallySmallOrder.{v} D :=
  (nonempty_locallySmallOrderData_iff D).mp
    ⟨locallySmallOrderData_of_scottRetract sr ((nonempty_locallySmallOrderData_iff E).mpr hE).some⟩
end IsoAndRetractAPI

theorem nonempty_vScottRetract_self_iff_isScottRetract.{u} (D E : Type u)
    [PartialOrder D] [PartialOrder E] [IsVdcpo.{u} D] [IsVdcpo.{u} E] :
    Nonempty (VScottRetract.{u} D E) ↔ Order.IsScottRetract D E := by
  rw [Order.isScottRetract_iff]; exact ⟨fun ⟨sr⟩ ↦ ⟨sr.ret, sr.sec,
      isVdcpoContinuous_self_iff_scottContinuous.mp sr.ret.continuous,
      isVdcpoContinuous_self_iff_scottContinuous.mp sr.sec.continuous, funext sr.ret_sec⟩,
    fun ⟨r, s, hr, hs, hrs⟩ ↦ ⟨⟨⟨s, isVdcpoContinuous_self_iff_scottContinuous.mpr hs⟩,
      ⟨r, isVdcpoContinuous_self_iff_scottContinuous.mpr hr⟩, congrFun hrs⟩⟩⟩

/-! ## Binary products, exponentials, and Kleene's Least Fixed Point Theorem -/

section ProdAPI
universe v u₁ u₂ u₃ u₄
variable {D₁ : Type u₁} {D₂ : Type u₂} {E : Type u₃} {E₂ : Type u₄}
  [PartialOrder D₁] [PartialOrder D₂] [PartialOrder E] [PartialOrder E₂]
  [IsVdcpo.{v} D₁] [IsVdcpo.{v} D₂] [IsVdcpo.{v} E] [IsVdcpo.{v} E₂]
private theorem isSupFamily_prodPair {I : Type v} (α : I → D₁ × D₂) (hα : IsDirectedFamily α) :
    IsSupFamily α (dirSup (Prod.fst ∘ α) (hα.comp_monotone monotone_fst),
      dirSup (Prod.snd ∘ α) (hα.comp_monotone monotone_snd)) :=
  let h₁ := hα.comp_monotone monotone_fst; let h₂ := hα.comp_monotone monotone_snd
  ⟨fun i ↦ ⟨le_dirSup _ h₁ i, le_dirSup _ h₂ i⟩,
   fun ⟨_, _⟩ hy ↦ ⟨dirSup_le _ h₁ fun i ↦ (hy i).1, dirSup_le _ h₂ fun i ↦ (hy i).2⟩⟩
instance instIsVdcpoProd : IsVdcpo.{v, max u₁ u₂} (D₁ × D₂) :=
  ⟨fun α hα ↦ ⟨_, isSupFamily_prodPair α hα⟩⟩
theorem prod_dirSup_eq {I : Type v} (α : I → D₁ × D₂) (hα : IsDirectedFamily α) :
    dirSup α hα = (dirSup (Prod.fst ∘ α) (hα.comp_monotone monotone_fst),
      dirSup (Prod.snd ∘ α) (hα.comp_monotone monotone_snd)) :=
  IsSupFamily.dirSup_eq hα (isSupFamily_prodPair α hα)
@[simp] theorem fst_dirSup {I : Type v} (α : I → D₁ × D₂) (hα : IsDirectedFamily α) :
    (dirSup α hα).1 = dirSup (Prod.fst ∘ α) (hα.comp_monotone monotone_fst) :=
  congrArg Prod.fst (prod_dirSup_eq α hα)
@[simp] theorem snd_dirSup {I : Type v} (α : I → D₁ × D₂) (hα : IsDirectedFamily α) :
    (dirSup α hα).2 = dirSup (Prod.snd ∘ α) (hα.comp_monotone monotone_snd) :=
  congrArg Prod.snd (prod_dirSup_eq α hα)
/-- First projection `D₁ × D₂ → D₁` as a `VScottHom`. -/
def VScottHom.fst : VScottHom.{v} (D₁ × D₂) D₁ :=
  ⟨Prod.fst,
    (isVdcpoContinuous_of_monotone_iff.{v} monotone_fst).mpr fun α hα ↦ (fst_dirSup α hα).le⟩
/-- Second projection `D₁ × D₂ → D₂` as a `VScottHom`. -/
def VScottHom.snd : VScottHom.{v} (D₁ × D₂) D₂ :=
  ⟨Prod.snd,
    (isVdcpoContinuous_of_monotone_iff.{v} monotone_snd).mpr fun α hα ↦ (snd_dirSup α hα).le⟩
/-- Pairing `e ↦ (f e, g e)` of two `VScottHom` morphisms into `D₁ × D₂`. -/
def VScottHom.prodMk (f : VScottHom.{v} E D₁) (g : VScottHom.{v} E D₂) :
    VScottHom.{v} E (D₁ × D₂) :=
  ⟨fun e ↦ (f e, g e), fun α hα ↦ ⟨fun i ↦ ⟨(f.continuous α hα).1 i, (g.continuous α hα).1 i⟩,
    fun ⟨y₁, y₂⟩ hy ↦ ⟨(f.continuous α hα).2 y₁ fun i ↦ (hy i).1,
      (g.continuous α hα).2 y₂ fun i ↦ (hy i).2⟩⟩⟩
/-- Componentwise product action `(x, y) ↦ (f₁ x, f₂ y)` of two `VScottHom` morphisms. -/
def VScottHom.prodMap (f₁ : VScottHom.{v} D₁ E) (f₂ : VScottHom.{v} D₂ E₂) :
    VScottHom.{v} (D₁ × D₂) (E × E₂) :=
  VScottHom.prodMk (f₁.comp VScottHom.fst) (f₂.comp VScottHom.snd)
@[simp] theorem VScottHom.fst_apply (p : D₁ × D₂) :
    (VScottHom.fst : VScottHom.{v} (D₁ × D₂) D₁) p = p.1 := rfl
@[simp] theorem VScottHom.snd_apply (p : D₁ × D₂) :
    (VScottHom.snd : VScottHom.{v} (D₁ × D₂) D₂) p = p.2 := rfl
@[simp] theorem VScottHom.prodMk_apply (f : VScottHom.{v} E D₁) (g : VScottHom.{v} E D₂) (e : E) :
    (VScottHom.prodMk f g) e = (f e, g e) := rfl
@[simp] theorem VScottHom.fst_comp_prodMk (f : VScottHom.{v} E D₁) (g : VScottHom.{v} E D₂) :
    VScottHom.fst.comp (VScottHom.prodMk f g) = f := by ext; rfl
@[simp] theorem VScottHom.snd_comp_prodMk (f : VScottHom.{v} E D₁) (g : VScottHom.{v} E D₂) :
    VScottHom.snd.comp (VScottHom.prodMk f g) = g := by ext; rfl
@[simp] theorem VScottHom.prodMap_apply (f₁ : VScottHom.{v} D₁ E) (f₂ : VScottHom.{v} D₂ E₂)
    (p : D₁ × D₂) : (VScottHom.prodMap f₁ f₂) p = (f₁ p.1, f₂ p.2) := by rfl
theorem prod_universal_property (f : VScottHom.{v} E D₁) (g : VScottHom.{v} E D₂) :
    ∃! k : VScottHom.{v} E (D₁ × D₂), VScottHom.fst.comp k = f ∧ VScottHom.snd.comp k = g :=
  ⟨VScottHom.prodMk f g, ⟨by ext; rfl, by ext; rfl⟩, fun k ⟨hf, hg⟩ ↦ VScottHom.ext fun e ↦
    Prod.ext (by simpa using congrArg (· e) hf) (by simpa using congrArg (· e) hg)⟩
omit [IsVdcpo.{v} E] in
theorem isVdcpoContinuous_prod_iff {f : D₁ × D₂ → E} :
    IsVdcpoContinuous.{v} f ↔ (∀ x : D₁, IsVdcpoContinuous.{v} (fun y : D₂ ↦ f (x, y))) ∧
      (∀ y : D₂, IsVdcpoContinuous.{v} (fun x : D₁ ↦ f (x, y))) := by
  refine ⟨fun hf ↦ ⟨fun x ↦ IsVdcpoContinuous.comp.{v} hf
      (VScottHom.prodMk (VScottHom.const x) VScottHom.id).continuous,
    fun y ↦ IsVdcpoContinuous.comp.{v} hf
      (VScottHom.prodMk VScottHom.id (VScottHom.const y)).continuous⟩, fun ⟨h₁, h₂⟩ I α hα ↦ ?_⟩
  let α₁ : I → D₁ := Prod.fst ∘ α; let α₂ : I → D₂ := Prod.snd ∘ α
  have hα₁ := hα.comp_monotone monotone_fst; have hα₂ := hα.comp_monotone monotone_snd
  rw [prod_dirSup_eq α hα]
  refine ⟨fun i ↦ ((IsVdcpoContinuous.monotone (h₁ (α₁ i))) (le_dirSup α₂ hα₂ i)).trans
      ((IsVdcpoContinuous.monotone (h₂ (dirSup α₂ hα₂))) (le_dirSup α₁ hα₁ i)),
    fun y hy ↦ (h₂ (dirSup α₂ hα₂) α₁ hα₁).2 y fun i ↦ (h₁ (α₁ i) α₂ hα₂).2 y fun j ↦ ?_⟩
  obtain ⟨k, hik, hjk⟩ := hα.2 i j
  exact (((IsVdcpoContinuous.monotone (h₁ (α₁ i))) hjk.2).trans
    ((IsVdcpoContinuous.monotone (h₂ (α₂ k))) hik.1)).trans (hy k)
end ProdAPI

section ExponentialAPI
universe v u₁ u₂ u₃
variable {D₁ : Type u₁} {D₂ : Type u₂} {E : Type u₃}
  [PartialOrder D₁] [PartialOrder D₂] [PartialOrder E]
  [IsVdcpo.{v} D₁] [IsVdcpo.{v} D₂] [IsVdcpo.{v} E]
instance instPartialOrderVScottHom : PartialOrder (VScottHom.{v} D₁ D₂) where
  le f g := ∀ x : D₁, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := VScottHom.ext fun x ↦ le_antisymm (h₁ x) (h₂ x)
@[simp] theorem VScottHom.le_def {f g : VScottHom.{v} D₁ D₂} : f ≤ g ↔ ∀ x : D₁, f x ≤ g x :=
  Iff.rfl
instance instOrderBotVScottHom [OrderBot D₂] : OrderBot (VScottHom.{v} D₁ D₂) where
  bot := VScottHom.const ⊥; bot_le _ _ := bot_le
@[simp] theorem VScottHom.bot_apply [OrderBot D₂] (x : D₁) : (⊥ : VScottHom.{v} D₁ D₂) x = ⊥ := rfl
theorem isDirectedFamily_apply {I : Type v} (α : I → VScottHom.{v} D₁ D₂) (hα : IsDirectedFamily α)
    (x : D₁) : IsDirectedFamily (fun i : I ↦ α i x) :=
  ⟨hα.1, fun i j ↦ let ⟨k, hik, hjk⟩ := hα.2 i j; ⟨k, hik x, hjk x⟩⟩
/-- Pointwise directed supremum of a directed family in `VScottHom.{v} D₁ D₂`. -/
noncomputable def vScottHomDirSup {I : Type v} (α : I → VScottHom.{v} D₁ D₂)
    (hα : IsDirectedFamily α) : VScottHom.{v} D₁ D₂ where
  toFun x := dirSup (fun i ↦ α i x) (isDirectedFamily_apply α hα x)
  continuous' := by
    have hmono : Monotone (fun x : D₁ ↦ dirSup (fun i ↦ α i x) (isDirectedFamily_apply α hα x)) :=
      fun _ _ hxy ↦ dirSup_mono _ _ fun i ↦ (α i).monotone hxy
    rw [isVdcpoContinuous_of_monotone_iff.{v} hmono]; intro _ β hβ
    refine dirSup_le _ _ fun i ↦ ?_; rw [(α i).map_dirSup β hβ]
    exact dirSup_mono _ _ fun j ↦
      le_dirSup (fun k ↦ α k (β j)) (isDirectedFamily_apply α hα (β j)) i
private theorem isSupFamily_vScottHomDirSup {I : Type v} (α : I → VScottHom.{v} D₁ D₂)
    (hα : IsDirectedFamily α) : IsSupFamily α (vScottHomDirSup α hα) :=
  ⟨fun i x ↦ le_dirSup (fun j ↦ α j x) (isDirectedFamily_apply α hα x) i,
   fun _ hg x ↦ dirSup_le (fun j ↦ α j x) (isDirectedFamily_apply α hα x) fun i ↦ hg i x⟩
instance instIsVdcpoVScottHom : IsVdcpo.{v, max u₁ u₂} (VScottHom.{v} D₁ D₂) :=
  ⟨fun α hα ↦ ⟨vScottHomDirSup α hα, isSupFamily_vScottHomDirSup α hα⟩⟩
@[simp] theorem VScottHom.dirSup_apply {I : Type v} (α : I → VScottHom.{v} D₁ D₂)
    (hα : IsDirectedFamily α) (x : D₁) :
    (dirSup α hα) x = dirSup (fun i ↦ α i x) (isDirectedFamily_apply α hα x) :=
  congrArg (· x) (IsSupFamily.dirSup_eq hα (isSupFamily_vScottHomDirSup α hα))
/-- Evaluation map `(g, x) ↦ g x` as a `VScottHom` morphism `VScottHom.{v} D₁ D₂ × D₁ → D₂`. -/
def evalScottHom : VScottHom.{v} (VScottHom.{v} D₁ D₂ × D₁) D₂ :=
  ⟨fun p ↦ p.1 p.2, isVdcpoContinuous_prod_iff.{v}.mpr ⟨fun g ↦ g.continuous, fun x ↦ by
    have hm : Monotone (fun g : VScottHom.{v} D₁ D₂ ↦ g x) := fun _ _ hfg ↦ hfg x
    rw [isVdcpoContinuous_of_monotone_iff.{v} hm]; intro _ α hα
    exact (VScottHom.dirSup_apply α hα x).le⟩⟩
/-- Point evaluation `g ↦ g x` at a fixed `x : D₁` as a `VScottHom` morphism. -/
def evalAtScottHom (x : D₁) : VScottHom.{v} (VScottHom.{v} D₁ D₂) D₂ :=
  evalScottHom.comp (VScottHom.prodMk VScottHom.id (VScottHom.const x))
/-- Currying of a binary `VScottHom` morphism `D₁ × D₂ → E` into `D₁ → VScottHom.{v} D₂ E`. -/
def curryScottHom (f : VScottHom.{v} (D₁ × D₂) E) : VScottHom.{v} D₁ (VScottHom.{v} D₂ E) where
  toFun y := ⟨fun x ↦ f (y, x), (isVdcpoContinuous_prod_iff.{v}.mp f.continuous).1 y⟩
  continuous' := by
    have hsep := isVdcpoContinuous_prod_iff.{v}.mp f.continuous
    have hm : Monotone (fun y : D₁ ↦ (⟨fun x ↦ f (y, x), hsep.1 y⟩ : VScottHom.{v} D₂ E)) :=
      fun _ _ hy x ↦ IsVdcpoContinuous.monotone (hsep.2 x) hy
    rw [isVdcpoContinuous_of_monotone_iff.{v} hm]; intro _ α hα x; rw [VScottHom.dirSup_apply]
    exact (hsep.2 x α hα).2 _ (le_dirSup (fun i ↦ f (α i, x))
      (isDirectedFamily_apply (fun i ↦ ⟨fun z ↦ f (α i, z), hsep.1 (α i)⟩) (hα.comp_monotone hm) x))
/-- Uncurrying of `VScottHom.{v} D₁ (VScottHom.{v} D₂ E)` into `VScottHom.{v} (D₁ × D₂) E`. -/
def uncurryScottHom (g : VScottHom.{v} D₁ (VScottHom.{v} D₂ E)) : VScottHom.{v} (D₁ × D₂) E :=
  evalScottHom.comp (VScottHom.prodMap g VScottHom.id)
@[simp] theorem evalScottHom_apply (p : VScottHom.{v} D₁ D₂ × D₁) : evalScottHom p = p.1 p.2 := rfl
@[simp] theorem evalAtScottHom_apply (x : D₁) (g : VScottHom.{v} D₁ D₂) :
    evalAtScottHom x g = g x := by rfl
@[simp] theorem curryScottHom_apply (f : VScottHom.{v} (D₁ × D₂) E) (x : D₁) (y : D₂) :
    curryScottHom f x y = f (x, y) := rfl
@[simp] theorem uncurryScottHom_apply (g : VScottHom.{v} D₁ (VScottHom.{v} D₂ E)) (p : D₁ × D₂) :
    uncurryScottHom g p = g p.1 p.2 := by rfl
theorem exponential_universal_property (f : VScottHom.{v} (D₁ × D₂) E) :
    ∃! fBar : VScottHom.{v} D₁ (VScottHom.{v} D₂ E),
      evalScottHom.comp (VScottHom.prodMap fBar VScottHom.id) = f :=
  ⟨curryScottHom f, by ext ⟨_, _⟩; rfl, fun g hg ↦
    VScottHom.ext fun y ↦ VScottHom.ext fun x ↦ by simpa using congrArg (· (y, x)) hg⟩
/-- Composition `(g, f) ↦ g.comp f` as a `VScottHom` morphism on exponentials. -/
def compScottHom : VScottHom.{v} (VScottHom.{v} D₂ E × VScottHom.{v} D₁ D₂) (VScottHom.{v} D₁ E) :=
  curryScottHom (evalScottHom.comp (VScottHom.prodMk (VScottHom.fst.comp VScottHom.fst)
    (evalScottHom.comp (VScottHom.prodMk (VScottHom.snd.comp VScottHom.fst) VScottHom.snd))))
@[simp] theorem compScottHom_apply (g : VScottHom.{v} D₂ E) (f : VScottHom.{v} D₁ D₂) :
    compScottHom (g, f) = g.comp f := by ext; rfl
end ExponentialAPI

/-- Currying/uncurrying isomorphism `VScottHom (D₁ × D₂) E ≅ VScottHom D₁ (VScottHom D₂ E)`. -/
def curryVdcpoIso.{v, u₁, u₂, u₃} (D₁ : Type u₁) (D₂ : Type u₂) (E : Type u₃)
    [PartialOrder D₁] [PartialOrder D₂] [PartialOrder E]
    [IsVdcpo.{v} D₁] [IsVdcpo.{v} D₂] [IsVdcpo.{v} E] :
    VdcpoIso.{v} (VScottHom.{v} (D₁ × D₂) E) (VScottHom.{v} D₁ (VScottHom.{v} D₂ E)) :=
  VdcpoIso.ofOrderIso ⟨⟨curryScottHom, uncurryScottHom, fun _ ↦ by ext ⟨_, _⟩; rfl,
    fun _ ↦ by ext; rfl⟩, ⟨fun h ⟨y, x⟩ ↦ h y x, fun h y x ↦ h (y, x)⟩⟩
@[simp] theorem curryVdcpoIso_apply.{v, u₁, u₂, u₃} {D₁ : Type u₁} {D₂ : Type u₂} {E : Type u₃}
    [PartialOrder D₁] [PartialOrder D₂] [PartialOrder E]
    [IsVdcpo.{v} D₁] [IsVdcpo.{v} D₂] [IsVdcpo.{v} E] (f : VScottHom.{v} (D₁ × D₂) E) :
    curryVdcpoIso D₁ D₂ E f = curryScottHom f := rfl
@[simp] theorem curryVdcpoIso_symm_apply.{v, u₁, u₂, u₃} {D₁ : Type u₁} {D₂ : Type u₂}
    {E : Type u₃} [PartialOrder D₁] [PartialOrder D₂] [PartialOrder E]
    [IsVdcpo.{v} D₁] [IsVdcpo.{v} D₂] [IsVdcpo.{v} E] (g : VScottHom.{v} D₁ (VScottHom.{v} D₂ E)) :
    (curryVdcpoIso D₁ D₂ E).symm g = uncurryScottHom g := rfl

section KleeneAPI
universe v u
variable {D : Type u} [PartialOrder D] [IsVdcpo.{v} D]
/-- `n`-fold self-composition `f ↦ f^n` as a `VScottHom` endomap on `VScottHom.{v} D D`. -/
def iterHomScottHom : ℕ → VScottHom.{v} (VScottHom.{v} D D) (VScottHom.{v} D D)
  | 0 => VScottHom.const VScottHom.id
  | n + 1 => compScottHom.comp (VScottHom.prodMk VScottHom.id (iterHomScottHom n))
section PointedKleene
variable [OrderBot D]
/-- The `n`-th Kleene iterate operator `f ↦ f^n(⊥)` as a `VScottHom` morphism `(D → D) → D`. -/
def iterBotScottHom (n : ℕ) : VScottHom.{v} (VScottHom.{v} D D) D :=
  (evalAtScottHom ⊥).comp (iterHomScottHom n)
/-- Kleene iteration `f^n(⊥)` of a Scott continuous endomap `f` on a pointed `v`-dcpo `D`. -/
def iterBot (f : VScottHom.{v} D D) : ℕ → D | 0 => ⊥ | n + 1 => f (iterBot f n)
@[simp] theorem iterBot_zero (f : VScottHom.{v} D D) : iterBot f 0 = ⊥ := rfl
@[simp] theorem iterBot_succ (f : VScottHom.{v} D D) (n : ℕ) :
    iterBot f (n + 1) = f (iterBot f n) := rfl
theorem iterBot_monotone (f : VScottHom.{v} D D) : Monotone (iterBot f) :=
  monotone_nat_of_le_succ fun n ↦ by induction n <;> [exact bot_le; exact f.monotone ‹_›]
theorem iterBot_mono_hom {f g : VScottHom.{v} D D} (hfg : f ≤ g) : ∀ n, iterBot f n ≤ iterBot g n
  | 0 => le_rfl | n + 1 => (f.monotone (iterBot_mono_hom hfg n)).trans (hfg (iterBot g n))
theorem iterBot_le_of_prefixpoint (f : VScottHom.{v} D D) {x : D} (hx : f x ≤ x) :
    ∀ n, iterBot f n ≤ x
  | 0 => bot_le | n + 1 => (f.monotone (iterBot_le_of_prefixpoint f hx n)).trans hx
@[simp] theorem iterBotScottHom_apply : ∀ (n : ℕ) (f : VScottHom.{v} D D),
    iterBotScottHom n f = iterBot f n
  | 0, _ => by simp [iterBotScottHom, iterHomScottHom]
  | n + 1, f => by
    simpa [iterBotScottHom, iterHomScottHom] using congrArg f (iterBotScottHom_apply n f)
theorem iterBotScottHom_monotone :
    Monotone (iterBotScottHom : ℕ → VScottHom.{v} (VScottHom.{v} D D) D) :=
  fun _ _ hmn f ↦ by simpa using iterBot_monotone f hmn
/-- Underlying Kleene least fixed point `μ(f) := ⨆_{n : ℕ} f^n(⊥)` on a pointed `v`-dcpo `D`. -/
noncomputable def leastFixedPointFun (f : VScottHom.{v} D D) : D :=
  natChainSup.{v} (iterBot f) (iterBot_monotone f)
theorem iterBot_le_leastFixedPointFun (f : VScottHom.{v} D D) (n : ℕ) :
    iterBot f n ≤ leastFixedPointFun f := le_natChainSup.{v} (iterBot f) (iterBot_monotone f) n
theorem leastFixedPointFun_le (f : VScottHom.{v} D D) {x : D} (hx : f x ≤ x) :
    leastFixedPointFun f ≤ x :=
  natChainSup_le.{v} (iterBot f) (iterBot_monotone f) (iterBot_le_of_prefixpoint f hx)
theorem map_leastFixedPointFun (f : VScottHom.{v} D D) :
    f (leastFixedPointFun f) = leastFixedPointFun f :=
  have hle : f (leastFixedPointFun f) ≤ leastFixedPointFun f := (f.map_natChainSup _ _).le.trans
    (natChainSup_le.{v} _ _ fun n ↦ iterBot_le_leastFixedPointFun f (n + 1))
  le_antisymm hle (leastFixedPointFun_le f (f.monotone hle))
/-- Kleene's Least Fixed Point Operator `μ : VScottHom.{v} (VScottHom.{v} D D) D`, bundled as a
`v`-Scott continuous morphism via the `ω`-supremum of `n ↦ iterBotScottHom n` in the exponential. -/
noncomputable def leastFixedPoint : VScottHom.{v} (VScottHom.{v} D D) D :=
  natChainSup.{v} iterBotScottHom iterBotScottHom_monotone
@[simp] theorem leastFixedPoint_apply (f : VScottHom.{v} D D) :
    leastFixedPoint f = leastFixedPointFun f := by
  rw [leastFixedPoint, natChainSup, VScottHom.dirSup_apply]
  refine le_antisymm (dirSup_le _ _ fun ⟨n, _⟩ ↦ ?_) (natChainSup_le.{v} _ _ fun n ↦ ?_)
  · change iterBotScottHom n f ≤ _; simpa using iterBot_le_leastFixedPointFun f n
  · have h := le_dirSup (fun p : univLift.{0, v} ℕ ↦ (liftNatChain.{v} iterBotScottHom p) f)
      (isDirectedFamily_apply (liftNatChain.{v} iterBotScottHom)
        (isDirectedFamily_liftNatChain iterBotScottHom_monotone) f) (n, PUnit.unit)
    change iterBotScottHom n f ≤ _ at h; simpa using h
theorem map_leastFixedPoint (f : VScottHom.{v} D D) : f (leastFixedPoint f) = leastFixedPoint f :=
  by simp [map_leastFixedPointFun]
theorem leastFixedPoint_le (f : VScottHom.{v} D D) {x : D} (hx : f x ≤ x) :
    leastFixedPoint f ≤ x := by simpa using leastFixedPointFun_le f hx
theorem iterBot_le_leastFixedPoint (f : VScottHom.{v} D D) (n : ℕ) :
    iterBot f n ≤ leastFixedPoint f := by
  rw [leastFixedPoint_apply]; exact iterBot_le_leastFixedPointFun f n
theorem isLeast_fixedPoints_leastFixedPoint (f : VScottHom.{v} D D) :
    IsLeast { x : D | f x = x } (leastFixedPoint f) :=
  ⟨map_leastFixedPoint f, fun _ hx ↦ leastFixedPoint_le f hx.le⟩
end PointedKleene
end KleeneAPI

end Papers.arxiv_2301_12405
