module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Trinity Vittadello, "Transformations
   on hypergraph families", arXiv:2309.13641 (v1), https://arxiv.org/abs/2309.13641v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13641.Transformations

/-!
# Upward Closure, Supports, and Support Reductions of Hypergraph Transformations

Formalizes Section 3.1 part 2 (`def:UpCl`, `prop:UpCl`, `def:Supp`, `lemma:EqualHT`,
`prop:HypTrUpCl`) of Sean Trinity Vittadello, *Transformations on hypergraph families*
(`arXiv:2309.13641v1`), proved under standard Lean axioms (`main.tex`, lines 488-541).

Main declarations: `IsUpwardClosed`, `isUpwardClosed_iff_sdiff`,
`eq_of_null_mem_of_isUpwardClosed`, `IsCompMax.of_isUpwardClosed`,
`compMaxSubset_of_isUpwardClosed`, `HypergraphTransform.support`, `IsSupportReduction`,
`IsSupportAugmentation`, `HypergraphTransform.partialMap_eq_of_dist`,
`HypergraphTransform.ext_of_dist`, `HypergraphTransform.supportReduction`,
`supportReduction_unique`, `existsUnique_supportReduction`, `D_supportReduction`,
`S_X_supportReduction`, `supportReduction_apply`, `supportReduction_support_subset`,
and `exists_nontrivial_supportReduction_witness`.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2309_13641

open scoped Finset

/-! ### Upward-Closed Subsets of Hypergraphs (`def:UpCl`, `prop:UpCl`) -/

section UpwardClosed

variable {V M : Type*} {loops : Bool}

/-- A subcollection `S'` is *upward closed* with respect to `S` if whenever `U ∈ S'`, `T ∈ S`,
and `U.components ⊆ T.components`, we have `T ∈ S'` (`def:UpCl`). -/
def IsUpwardClosed (S' S : Set (FinHypergraph V M loops)) : Prop :=
  ∀ ⦃U T⦄, U ∈ S' → T ∈ S → U.components ⊆ T.components → T ∈ S'

lemma isUpwardClosed_def (S' S : Set (FinHypergraph V M loops)) : IsUpwardClosed S' S ↔
    ∀ ⦃U T⦄, U ∈ S' → T ∈ S → U.components ⊆ T.components → T ∈ S' := Iff.rfl
@[simp, grind =] theorem isUpwardClosed_iff {S' S : Set (FinHypergraph V M loops)} :
    IsUpwardClosed S' S ↔
      ∀ ⦃U T⦄, U ∈ S' → T ∈ S → U.components ⊆ T.components → T ∈ S' := Iff.rfl
theorem IsUpwardClosed.mem {S' S : Set (FinHypergraph V M loops)} (hup : IsUpwardClosed S' S)
    {U T : FinHypergraph V M loops} (hU : U ∈ S') (hT : T ∈ S)
    (hsub : U.components ⊆ T.components) : T ∈ S' := hup hU hT hsub
theorem isUpwardClosed_empty (S : Set (FinHypergraph V M loops)) : IsUpwardClosed ∅ S :=
  fun _ _ hU ↦ False.elim hU
theorem isUpwardClosed_self (S : Set (FinHypergraph V M loops)) : IsUpwardClosed S S :=
  fun _ _ _ hT _ ↦ hT
theorem IsUpwardClosed.inter {S₁ S₂ S : Set (FinHypergraph V M loops)}
    (h₁ : IsUpwardClosed S₁ S) (h₂ : IsUpwardClosed S₂ S) : IsUpwardClosed (S₁ ∩ S₂) S :=
  fun _ _ hU hT hsub ↦ ⟨h₁ hU.1 hT hsub, h₂ hU.2 hT hsub⟩
theorem IsUpwardClosed.union {S₁ S₂ S : Set (FinHypergraph V M loops)}
    (h₁ : IsUpwardClosed S₁ S) (h₂ : IsUpwardClosed S₂ S) : IsUpwardClosed (S₁ ∪ S₂) S :=
  fun _ _ hU hT hsub ↦ hU.elim (fun h ↦ Or.inl (h₁ h hT hsub)) fun h ↦ Or.inr (h₂ h hT hsub)
theorem IsUpwardClosed.trans {S'' S' S : Set (FinHypergraph V M loops)} (hsub : S'' ⊆ S')
    (h₁ : IsUpwardClosed S'' S') (h₂ : IsUpwardClosed S' S) : IsUpwardClosed S'' S :=
  fun _ _ hU hT hcomp ↦ h₁ hU (h₂ (hsub hU) hT hcomp) hcomp

/-- Contrapositive characterization of upward closure via set difference (`prop:UpCl`, Part 1). -/
theorem isUpwardClosed_iff_sdiff {S' S : Set (FinHypergraph V M loops)} (hsub : S' ⊆ S) :
    IsUpwardClosed S' S ↔
      ∀ ⦃U T⦄, T ∈ S \ S' → U ∈ S → U.components ⊆ T.components → U ∈ S \ S' :=
  ⟨fun hup _ _ hT hU hcomp ↦ ⟨hU, fun hUS' ↦ hT.2 (hup hUS' hT.1 hcomp)⟩,
   fun hsdiff _ _ hU hT hcomp ↦ by_contra fun hTn ↦ (hsdiff ⟨hT, hTn⟩ (hsub hU) hcomp).2 hU⟩

/-- If `S'` is upward closed with respect to `S` and contains `null`, then `S ⊆ S'`. -/
theorem subset_of_null_mem_of_isUpwardClosed {S' S : Set (FinHypergraph V M loops)}
    (hup : IsUpwardClosed S' S) (h0 : FinHypergraph.null ∈ S') : S ⊆ S' := fun _ hT ↦
  hup h0 hT (by rw [FinHypergraph.null_components]; exact Finset.empty_subset _)

/-- If `S' ⊆ S` is upward closed with respect to `S` and `null ∈ S'`, then `S' = S`
(`prop:UpCl`, Part 2). -/
theorem eq_of_null_mem_of_isUpwardClosed {S' S : Set (FinHypergraph V M loops)} (hsub : S' ⊆ S)
    (hup : IsUpwardClosed S' S) (h0 : FinHypergraph.null ∈ S') : S' = S :=
  Set.Subset.antisymm hsub (subset_of_null_mem_of_isUpwardClosed hup h0)

/-- Filtering an `S`-maximal subset for `X` by an upward-closed `S' ⊆ S` yields an
`S'`-maximal subset for `X`. -/
theorem IsCompMaxSubset.filter_of_isUpwardClosed {S' S : Set (FinHypergraph V M loops)}
    {X : FinHypergraph V M loops} {D : Finset (FinHypergraph V M loops)}
    (hsub : S' ⊆ S) (hup : IsUpwardClosed S' S) (hD : IsCompMaxSubset S X D)
    [DecidablePred (· ∈ S')] : IsCompMaxSubset S' X (D.filter (· ∈ S')) :=
  ⟨fun _ hU ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hU)).2, fun _ hA _ hB hne ↦
    hD.2.1 (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).1) hne,
   fun h0 ↦ Finset.mem_filter.mpr ⟨hD.2.2.1 (hsub h0), h0⟩,
   fun U hU ↦ hD.2.2.2.1 U (Finset.mem_filter.mp hU).1, fun U hU hcomp ↦
     let ⟨T, hTD, hUT⟩ := hD.2.2.2.2 U (hsub hU) hcomp
     ⟨T, Finset.mem_filter.mpr ⟨hTD, hup hU (hD.1 (Finset.mem_coe.mpr hTD)) hUT⟩, hUT⟩⟩

/-- An upward-closed subset `S' ⊆ S` inherits component maximality from `S`
(`prop:UpCl`, Part 3). -/
theorem IsCompMax.of_isUpwardClosed {S' S 𝔛 : Set (FinHypergraph V M loops)}
    (hsub : S' ⊆ S) (hup : IsUpwardClosed S' S) (hmax : IsCompMax S 𝔛) : IsCompMax S' 𝔛 := by
  classical
  exact ⟨hsub.trans hmax.1, fun X hX ↦
    let ⟨D, hD⟩ := hmax.2 X hX; ⟨D.filter (· ∈ S'), hD.filter_of_isUpwardClosed hsub hup⟩⟩

/-- `S'`-maximal subsets equal the filtered `S`-maximal subsets (`prop:UpCl`, Part 3, Finset). -/
theorem compMaxSubset_eq_filter_of_isUpwardClosed {S' S 𝔛 : Set (FinHypergraph V M loops)}
    (hsub : S' ⊆ S) (hup : IsUpwardClosed S' S) (hmax : IsCompMax S 𝔛)
    (hmax' : IsCompMax S' 𝔛) {X : FinHypergraph V M loops} (hX : X ∈ 𝔛)
    [DecidablePred (· ∈ S')] :
    compMaxSubset S' 𝔛 X hmax' hX = (compMaxSubset S 𝔛 X hmax hX).filter (· ∈ S') :=
  compMaxSubset_eq hmax' hX ((compMaxSubset_spec hmax hX).filter_of_isUpwardClosed hsub hup)

/-- `S'`-maximal subsets equal `compMaxSubset S ... ∩ S'` (`prop:UpCl`, Part 3, Set). -/
theorem compMaxSubset_of_isUpwardClosed {S' S 𝔛 : Set (FinHypergraph V M loops)}
    (hsub : S' ⊆ S) (hup : IsUpwardClosed S' S) (hmax : IsCompMax S 𝔛)
    (hmax' : IsCompMax S' 𝔛) {X : FinHypergraph V M loops} (hX : X ∈ 𝔛) :
    (compMaxSubset S' 𝔛 X hmax' hX : Set (FinHypergraph V M loops)) =
      (compMaxSubset S 𝔛 X hmax hX : Set (FinHypergraph V M loops)) ∩ S' := by
  classical
  rw [compMaxSubset_eq_filter_of_isUpwardClosed hsub hup hmax hmax' hX, Finset.coe_filter]; rfl

theorem mem_compMaxSubset_of_isUpwardClosed_iff {S' S 𝔛 : Set (FinHypergraph V M loops)}
    (hsub : S' ⊆ S) (hup : IsUpwardClosed S' S) (hmax : IsCompMax S 𝔛)
    (hmax' : IsCompMax S' 𝔛) {X U : FinHypergraph V M loops} (hX : X ∈ 𝔛) :
    U ∈ compMaxSubset S' 𝔛 X hmax' hX ↔ U ∈ compMaxSubset S 𝔛 X hmax hX ∧ U ∈ S' := by
  rw [← Finset.mem_coe, compMaxSubset_of_isUpwardClosed hsub hup hmax hmax' hX,
    Set.mem_inter_iff, Finset.mem_coe]

end UpwardClosed

/-! ### Support, Support Reduction/Augmentation, and Equality (`def:Supp`, `lemma:EqualHT`) -/

section SupportAndEquality

variable {V M : Type*} {loops : Bool}

namespace HypergraphTransform

/-- The *support* `Supp(𝒯) := { X ∈ 𝔛 | π(X) ≠ X }` of a hypergraph transformation
(`def:Supp`). -/
def support (T : HypergraphTransform V M loops) : Set (FinHypergraph V M loops) :=
  { X | ∃ hX : X ∈ T.dom, T.apply X hX ≠ X }

lemma support_def (T : HypergraphTransform V M loops) :
    T.support = { X | ∃ hX : X ∈ T.dom, T.apply X hX ≠ X } := by rfl
@[simp, grind =] theorem mem_support_iff {T : HypergraphTransform V M loops}
    {X : FinHypergraph V M loops} : X ∈ T.support ↔ ∃ hX : X ∈ T.dom, T.apply X hX ≠ X := Iff.rfl
theorem support_subset_dom (T : HypergraphTransform V M loops) : T.support ⊆ T.dom :=
  fun _ hX ↦ hX.1
theorem mem_support_iff_apply_ne (T : HypergraphTransform V M loops)
    {X : FinHypergraph V M loops} (hX : X ∈ T.dom) : X ∈ T.support ↔ T.apply X hX ≠ X :=
  ⟨fun ⟨_, hne⟩ ↦ hne, fun hne ↦ ⟨hX, hne⟩⟩
theorem mem_support_iff_S_X_nonempty (T : HypergraphTransform V M loops)
    {X : FinHypergraph V M loops} (hX : X ∈ T.dom) : X ∈ T.support ↔ (T.S_X X hX).Nonempty := by
  rw [T.mem_support_iff_apply_ne hX, ne_eq, T.apply_eq_self_iff_distSet_eq_empty hX,
    Finset.nonempty_iff_ne_empty]
theorem dist_subset_support (T : HypergraphTransform V M loops) : T.dist ⊆ T.support :=
  fun S hS ↦ (T.mem_support_iff_S_X_nonempty (T.dist_subset_dom hS)).mpr
    (by rw [T.distSet_self hS]; exact Finset.singleton_nonempty S)

/-- `T.dom \ T.support` is the set of fixed points of `T` (Remark after `def:Supp`). -/
theorem mem_sdiff_support_iff {T : HypergraphTransform V M loops} {X : FinHypergraph V M loops} :
    X ∈ T.dom \ T.support ↔ ∃ hX : X ∈ T.dom, T.apply X hX = X := by
  rw [Set.mem_sdiff, mem_support_iff, not_exists]
  exact ⟨fun ⟨hX, h⟩ ↦ ⟨hX, not_not.mp (h hX)⟩, fun ⟨hX, heq⟩ ↦ ⟨hX, fun _ hne ↦ hne heq⟩⟩
theorem sdiff_support_eq (T : HypergraphTransform V M loops) :
    T.dom \ T.support = { X | ∃ hX : X ∈ T.dom, T.apply X hX = X } :=
  Set.ext fun _ ↦ T.mem_sdiff_support_iff
theorem support_eq_empty_iff (T : HypergraphTransform V M loops) :
    T.support = ∅ ↔ T.dist = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem, T.dist_eq_empty_iff]
  exact ⟨fun h X hX ↦ by_contra fun hne ↦ h X ⟨hX, hne⟩, fun h X ⟨hX, hne⟩ ↦ hne (h X hX)⟩

private lemma imageFinset_eq_of_apply {π₁ π₂ : PartialTransform V M loops}
    {ℱ : Finset (FinHypergraph V M loops)} (h₁ : (ℱ : Set (FinHypergraph V M loops)) ⊆ π₁.dom)
    (h₂ : (ℱ : Set (FinHypergraph V M loops)) ⊆ π₂.dom)
    (heq : ∀ S (hS : S ∈ ℱ), π₁.apply S (h₁ hS) = π₂.apply S (h₂ hS)) :
    π₁.imageFinset ℱ = π₂.imageFinset ℱ := by
  ext Y; simp only [PartialTransform.mem_imageFinset_iff]
  exact ⟨fun ⟨S, hS, _, hY⟩ ↦ ⟨S, hS, h₂ hS, hY ▸ (heq S hS).symm⟩,
    fun ⟨S, hS, _, hY⟩ ↦ ⟨S, hS, h₁ hS, hY ▸ heq S hS⟩⟩

theorem D_eq_of_dist_eq {T T' : HypergraphTransform V M loops} (hdist : T.dist = T'.dist)
    {X : FinHypergraph V M loops} (hX : X ∈ T.dom) (hX' : X ∈ T'.dom) :
    T.D X hX = T'.D X hX' :=
  isCompMaxSubset_unique (hdist.symm ▸ T'.D_spec hX') (T.D_spec hX)

theorem S_X_eq_of_dist {T T' : HypergraphTransform V M loops} (hdist : T.dist = T'.dist)
    (happly : ∀ S (hS : S ∈ T.dist),
      T.apply S (T.dist_subset_dom hS) = T'.apply S (T'.dist_subset_dom (hdist ▸ hS)))
    {X : FinHypergraph V M loops} (hX : X ∈ T.dom) (hX' : X ∈ T'.dom) :
    T.S_X X hX = T'.S_X X hX' := by
  ext S; rw [T.mem_S_X_iff hX, T'.mem_S_X_iff hX', D_eq_of_dist_eq hdist hX hX']
  refine and_congr_right fun hSD ↦ ?_; have hS' : S ∈ T'.dist := T'.D_subset_dist hX' hSD
  exact ⟨fun ⟨_, hd⟩ ↦ ⟨T'.dist_subset_dom hS', happly S (hdist ▸ hS') ▸ hd⟩,
    fun ⟨_, hd⟩ ↦ ⟨T.dist_subset_dom (hdist ▸ hS'), (happly S (hdist ▸ hS')).symm ▸ hd⟩⟩

theorem apply_eq_of_dist {T T' : HypergraphTransform V M loops} (hdist : T.dist = T'.dist)
    (happly : ∀ S (hS : S ∈ T.dist),
      T.apply S (T.dist_subset_dom hS) = T'.apply S (T'.dist_subset_dom (hdist ▸ hS)))
    {X : FinHypergraph V M loops} (hX : X ∈ T.dom) (hX' : X ∈ T'.dom) :
    T.apply X hX = T'.apply X hX' := by
  have hS_eq := S_X_eq_of_dist hdist happly hX hX'
  rw [T.apply_eq_resid_oplus_directSum hX, T'.apply_eq_resid_oplus_directSum hX',
    resid_def, resid_def, ← hS_eq, imageFinset_eq_of_apply (T.S_X_subset_dom hX)
      (hS_eq ▸ T'.S_X_subset_dom hX') fun S hS ↦ happly S (T.S_X_subset_dist hX hS)]

/-- Two hypergraph transformations with the same domain, same distinguished set, and equal
actions on the distinguished set have equal partial maps (`lemma:EqualHT`). -/
theorem partialMap_eq_of_dist {T T' : HypergraphTransform V M loops} (hdom : T.dom = T'.dom)
    (hdist : T.dist = T'.dist)
    (happly : ∀ S (hS : S ∈ T.dist),
      T.apply S (T.dist_subset_dom hS) = T'.apply S (T'.dist_subset_dom (hdist ▸ hS))) :
    T.partialMap = T'.partialMap :=
  PartialTransform.ext hdom fun _ h₁ h₂ ↦ apply_eq_of_dist hdist happly h₁ h₂

/-- Two hypergraph transformations with the same domain, same distinguished set, and equal
actions on the distinguished set are equal (`lemma:EqualHT`). -/
theorem ext_of_dist {T T' : HypergraphTransform V M loops} (hdom : T.dom = T'.dom)
    (hdist : T.dist = T'.dist)
    (happly : ∀ S (hS : S ∈ T.dist),
      T.apply S (T.dist_subset_dom hS) = T'.apply S (T'.dist_subset_dom (hdist ▸ hS))) :
    T = T' := HypergraphTransform.ext (partialMap_eq_of_dist hdom hdist happly) hdist

end HypergraphTransform

/-- `T'` is a *support reduction* of `T` if `T'.dom = T.dom`, `T'.dist ⊆ T.dist`, `T'.dist` is
upward closed with respect to `T.dist`, and `T'` agrees with `T` on `T'.dist` (`def:Supp`). -/
def IsSupportReduction (T' T : HypergraphTransform V M loops) : Prop :=
  T'.dom = T.dom ∧ T'.dist ⊆ T.dist ∧ IsUpwardClosed T'.dist T.dist ∧
    ∀ S (hS : S ∈ T'.dist) (hS' : S ∈ T.dist),
      T'.apply S (T'.dist_subset_dom hS) = T.apply S (T.dist_subset_dom hS')

lemma isSupportReduction_def (T' T : HypergraphTransform V M loops) :
    IsSupportReduction T' T ↔
      T'.dom = T.dom ∧ T'.dist ⊆ T.dist ∧ IsUpwardClosed T'.dist T.dist ∧
        ∀ S (hS : S ∈ T'.dist) (hS' : S ∈ T.dist),
          T'.apply S (T'.dist_subset_dom hS) = T.apply S (T.dist_subset_dom hS') := Iff.rfl
@[simp, grind =] theorem isSupportReduction_iff {T' T : HypergraphTransform V M loops} :
    IsSupportReduction T' T ↔
      T'.dom = T.dom ∧ T'.dist ⊆ T.dist ∧ IsUpwardClosed T'.dist T.dist ∧
        ∀ S (hS : S ∈ T'.dist) (hS' : S ∈ T.dist),
          T'.apply S (T'.dist_subset_dom hS) = T.apply S (T.dist_subset_dom hS') := Iff.rfl

theorem IsSupportReduction.apply_eq {T' T : HypergraphTransform V M loops}
    (h : IsSupportReduction T' T) {S : FinHypergraph V M loops} (hS : S ∈ T'.dist) :
    T'.apply S (T'.dist_subset_dom hS) =
      T.apply S (T.dist_subset_dom ((isSupportReduction_iff.mp h).2.1 hS)) :=
  (isSupportReduction_iff.mp h).2.2.2 S hS ((isSupportReduction_iff.mp h).2.1 hS)
theorem IsSupportReduction.refl (T : HypergraphTransform V M loops) : IsSupportReduction T T :=
  isSupportReduction_iff.mpr ⟨rfl, Set.Subset.refl _, isUpwardClosed_self _, fun _ _ _ ↦ rfl⟩
theorem IsSupportReduction.trans {T'' T' T : HypergraphTransform V M loops}
    (h₁ : IsSupportReduction T'' T') (h₂ : IsSupportReduction T' T) :
    IsSupportReduction T'' T := by
  rw [isSupportReduction_iff] at h₁ h₂ ⊢
  exact ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₁.2.1 h₂.2.2.1,
    fun S hS hST ↦ (h₁.2.2.2 S hS (h₁.2.1 hS)).trans (h₂.2.2.2 S (h₁.2.1 hS) hST)⟩
theorem IsSupportReduction.antisymm {T' T : HypergraphTransform V M loops}
    (h₁ : IsSupportReduction T' T) (h₂ : IsSupportReduction T T') : T' = T := by
  rw [isSupportReduction_iff] at h₁ h₂
  exact HypergraphTransform.ext_of_dist h₁.1 (Set.Subset.antisymm h₁.2.1 h₂.2.1)
    fun S hS ↦ h₁.2.2.2 S hS (h₁.2.1 hS)

/-- `T` is a *support augmentation* of `T'` iff `T'` is a support reduction of `T`
(`def:Supp`). -/
def IsSupportAugmentation (T T' : HypergraphTransform V M loops) : Prop :=
  IsSupportReduction T' T
lemma isSupportAugmentation_def (T T' : HypergraphTransform V M loops) :
    IsSupportAugmentation T T' ↔ IsSupportReduction T' T := Iff.rfl
@[simp, grind =] theorem isSupportAugmentation_iff {T T' : HypergraphTransform V M loops} :
    IsSupportAugmentation T T' ↔ IsSupportReduction T' T := Iff.rfl

end SupportAndEquality

/-! ### Construction and Properties of Support Reduction (`prop:HypTrUpCl`) -/

section SupportReductionConstruction

variable {V M : Type*} {loops : Bool}

namespace HypergraphTransform

private noncomputable def supportReductionS (T : HypergraphTransform V M loops)
    (S' : Set (FinHypergraph V M loops)) (X : FinHypergraph V M loops) (hX : X ∈ T.dom) :
    Finset (FinHypergraph V M loops) :=
  @Finset.filter _ (· ∈ S') (Classical.decPred _) (T.S_X X hX)

private lemma mem_supportReductionS_iff (T : HypergraphTransform V M loops)
    (S' : Set (FinHypergraph V M loops)) {X S : FinHypergraph V M loops} (hX : X ∈ T.dom) :
    S ∈ T.supportReductionS S' X hX ↔ S ∈ T.S_X X hX ∧ S ∈ S' := by
  classical
  dsimp [supportReductionS]
  rw [Subsingleton.elim (Classical.decPred (· ∈ S')) inferInstance, Finset.mem_filter]

private lemma supportReductionS_self (T : HypergraphTransform V M loops)
    {S' : Set (FinHypergraph V M loops)} (hsub : S' ⊆ T.dist) {S : FinHypergraph V M loops}
    (hS : S ∈ S') : T.supportReductionS S' S (T.dist_subset_dom (hsub hS)) = {S} := by
  ext U; rw [mem_supportReductionS_iff, T.distSet_self (hsub hS), Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hS⟩⟩

private noncomputable def supportReductionMap (T : HypergraphTransform V M loops)
    (S' : Set (FinHypergraph V M loops)) : PartialTransform V M loops where
  dom := T.dom
  toFun X := let ℱ := T.supportReductionS S' X.1 X.2
    (X.1.directDiff (FinHypergraph.directSum ℱ)).oplus
      (FinHypergraph.directSum (T.partialMap.imageFinset ℱ))

private lemma supportReductionMap_apply_of_mem (T : HypergraphTransform V M loops)
    {S' : Set (FinHypergraph V M loops)} (hsub : S' ⊆ T.dist) {S : FinHypergraph V M loops}
    (hS : S ∈ S') (hSdom : S ∈ (T.supportReductionMap S').dom) :
    (T.supportReductionMap S').apply S hSdom = T.apply S (T.dist_subset_dom (hsub hS)) := by
  change (S.directDiff _).oplus (FinHypergraph.directSum _) = _
  rw [T.supportReductionS_self hsub hS, FinHypergraph.directSum_singleton,
    FinHypergraph.directDiff_self, PartialTransform.imageFinset_singleton
      (T.dist_subset_dom (hsub hS)), FinHypergraph.directSum_singleton,
    FinHypergraph.oplus_eq_union, FinHypergraph.null_union]; rfl

private lemma supportReductionMap_isHT (T : HypergraphTransform V M loops)
    {S' : Set (FinHypergraph V M loops)} (hsub : S' ⊆ T.dist)
    (hup : IsUpwardClosed S' T.dist) : IsHypergraphTransform (T.supportReductionMap S') S' := by
  have hdomEq : (T.supportReductionMap S').dom = T.dom := rfl
  have hdom : S' ⊆ (T.supportReductionMap S').dom := hdomEq.symm ▸ hsub.trans T.dist_subset_dom
  have hmaxT := T.isCompMax.of_isUpwardClosed hsub hup
  have hmax' : IsCompMax S' (T.supportReductionMap S').dom := hdomEq.symm ▸ hmaxT
  refine ⟨hdom, ⟨fun S hS ↦ ?_, fun h0 ↦ ?_⟩, hmax', fun X hX ↦ ?_⟩
  · rw [supportReductionMap_apply_of_mem T hsub hS]
    exact T.compDisjoint_apply_of_mem_dist (hsub hS)
  · rw [supportReductionMap_apply_of_mem T hsub h0]; exact T.apply_null_ne_null (hsub h0)
  · have hXT : X ∈ T.dom := hdomEq ▸ hX
    have hS_eq : distSet (T.supportReductionMap S')
        (compMaxSubset S' (T.supportReductionMap S').dom X hmax' hX) X =
        T.supportReductionS S' X hXT := by
      ext S; rw [mem_distSet_iff, compMaxSubset_eq hmax' hX (compMaxSubset_spec hmaxT hXT),
        mem_supportReductionS_iff, T.mem_S_X_iff hXT,
        mem_compMaxSubset_of_isUpwardClosed_iff hsub hup T.isCompMax hmaxT hXT]
      refine ⟨fun ⟨⟨hSD, hSS'⟩, hSdom, hd⟩ ↦ ⟨⟨hSD, T.dist_subset_dom (hsub hSS'), ?_⟩, hSS'⟩,
        fun ⟨⟨hSD, _, hd⟩, hSS'⟩ ↦ ⟨⟨hSD, hSS'⟩, hdom hSS', ?_⟩⟩
      · rwa [supportReductionMap_apply_of_mem T hsub hSS' hSdom] at hd
      · rwa [supportReductionMap_apply_of_mem T hsub hSS' (hdom hSS')]
    have hsub_SX : T.supportReductionS S' X hXT ⊆ T.S_X X hXT := fun _ hS ↦
      ((mem_supportReductionS_iff T S' hXT).mp hS).1
    have hℱ_sub : (T.supportReductionS S' X hXT : Set _) ⊆ S' := fun _ hS ↦
      ((mem_supportReductionS_iff T S' hXT).mp (Finset.mem_coe.mp hS)).2
    have himg_eq := imageFinset_eq_of_apply (hℱ_sub.trans hdom)
      (hℱ_sub.trans (hsub.trans T.dist_subset_dom))
      fun _ hS ↦ supportReductionMap_apply_of_mem T hsub (hℱ_sub hS) (hdom (hℱ_sub hS))
    have hinj := PartialTransform.injOn_of_card_imageFinset_eq
      (T.S_X_subset_dom hXT) (T.card_imageFinset_S_X hXT)
    dsimp only; rw [hS_eq, himg_eq]
    exact ⟨(T.imageFinset_S_X_pairwise_vertDisjoint hXT).mono
        (Finset.coe_subset.mpr (PartialTransform.imageFinset_mono hsub_SX)),
      PartialTransform.card_imageFinset_eq_of_injOn
        ((Finset.coe_subset.mpr hsub_SX).trans (T.S_X_subset_dom hXT))
        (fun S₁ h₁ S₂ h₂ ↦ hinj S₁ (hsub_SX h₁) S₂ (hsub_SX h₂)), rfl⟩

/-- The unique support reduction `𝒯'` of `T` corresponding to an upward-closed subset
`S' ⊆ T.dist` (`prop:HypTrUpCl`). -/
noncomputable def supportReduction (T : HypergraphTransform V M loops)
    (S' : Set (FinHypergraph V M loops)) (hsub : S' ⊆ T.dist)
    (hup : IsUpwardClosed S' T.dist) : HypergraphTransform V M loops where
  partialMap := T.supportReductionMap S'
  dist := S'
  isHT := T.supportReductionMap_isHT hsub hup

@[simp, grind =] theorem supportReduction_dom (T : HypergraphTransform V M loops)
    (S' : Set (FinHypergraph V M loops)) (hsub : S' ⊆ T.dist) (hup : IsUpwardClosed S' T.dist) :
    (T.supportReduction S' hsub hup).dom = T.dom := by rfl
@[simp, grind =] theorem supportReduction_dist (T : HypergraphTransform V M loops)
    (S' : Set (FinHypergraph V M loops)) (hsub : S' ⊆ T.dist) (hup : IsUpwardClosed S' T.dist) :
    (T.supportReduction S' hsub hup).dist = S' := by rfl

section WithSubset

variable (T : HypergraphTransform V M loops) (S' : Set (FinHypergraph V M loops))
  (hsub : S' ⊆ T.dist) (hup : IsUpwardClosed S' T.dist)

/-- `D'_X = D_X ∩ S'` for the support reduction (`prop:HypTrUpCl`, Finset filter form). -/
theorem D_supportReduction_eq_filter {X : FinHypergraph V M loops}
    (hX' : X ∈ (T.supportReduction S' hsub hup).dom) (hX : X ∈ T.dom) [DecidablePred (· ∈ S')] :
    (T.supportReduction S' hsub hup).D X hX' = (T.D X hX).filter (· ∈ S') := by
  have hspec := (T.supportReduction S' hsub hup).D_spec hX'; rw [supportReduction_dist] at hspec
  exact isCompMaxSubset_unique ((T.D_spec hX).filter_of_isUpwardClosed hsub hup) hspec

/-- `D'_X = D_X ∩ S'` for the support reduction (`prop:HypTrUpCl`, Set form). -/
theorem D_supportReduction {X : FinHypergraph V M loops}
    (hX' : X ∈ (T.supportReduction S' hsub hup).dom) (hX : X ∈ T.dom) :
    ((T.supportReduction S' hsub hup).D X hX' : Set (FinHypergraph V M loops)) =
      (T.D X hX : Set (FinHypergraph V M loops)) ∩ S' := by
  classical
  rw [T.D_supportReduction_eq_filter S' hsub hup hX' hX, Finset.coe_filter]; rfl
theorem mem_D_supportReduction_iff {X S : FinHypergraph V M loops}
    (hX' : X ∈ (T.supportReduction S' hsub hup).dom) (hX : X ∈ T.dom) :
    S ∈ (T.supportReduction S' hsub hup).D X hX' ↔ S ∈ T.D X hX ∧ S ∈ S' := by
  rw [← Finset.mem_coe, T.D_supportReduction S' hsub hup hX' hX]; rfl
theorem supportReduction_apply_of_mem_dist {S : FinHypergraph V M loops} (hS : S ∈ S')
    (hS' : S ∈ (T.supportReduction S' hsub hup).dom) :
    (T.supportReduction S' hsub hup).apply S hS' = T.apply S (T.dist_subset_dom (hsub hS)) :=
  supportReductionMap_apply_of_mem T hsub hS hS'
theorem supportReduction_isSupportReduction :
    IsSupportReduction (T.supportReduction S' hsub hup) T :=
  isSupportReduction_iff.mpr ⟨supportReduction_dom T S' hsub hup, hsub, hup,
    fun _ hS _ ↦ T.supportReduction_apply_of_mem_dist S' hsub hup hS _⟩

/-- Uniqueness of the support reduction corresponding to `S'` (`prop:HypTrUpCl`). -/
theorem supportReduction_unique {T' : HypergraphTransform V M loops}
    (hred : IsSupportReduction T' T) (hdist : T'.dist = S') :
    T' = T.supportReduction S' hsub hup :=
  ext_of_dist ((isSupportReduction_iff.mp hred).1.trans (supportReduction_dom _ _ _ _).symm)
    (hdist.trans (supportReduction_dist _ _ _ _).symm) fun _ hS ↦ (hred.apply_eq hS).trans
      (T.supportReduction_apply_of_mem_dist S' hsub hup (hdist ▸ hS) _).symm

/-- `S ∈ 𝒮'_X ↔ S ∈ 𝒮_X ∧ S ∈ S'` (`prop:HypTrUpCl`). -/
theorem mem_S_X_supportReduction_iff {X S : FinHypergraph V M loops}
    (hX' : X ∈ (T.supportReduction S' hsub hup).dom) (hX : X ∈ T.dom) :
    S ∈ (T.supportReduction S' hsub hup).S_X X hX' ↔ S ∈ T.S_X X hX ∧ S ∈ S' := by
  rw [(T.supportReduction S' hsub hup).mem_S_X_iff hX', T.mem_S_X_iff hX,
    T.mem_D_supportReduction_iff S' hsub hup hX' hX]
  refine ⟨fun ⟨⟨hSD, hSS'⟩, hSdom, hd⟩ ↦ ⟨⟨hSD, T.dist_subset_dom (hsub hSS'), ?_⟩, hSS'⟩,
    fun ⟨⟨hSD, _, hd⟩, hSS'⟩ ↦ ⟨⟨hSD, hSS'⟩,
      (T.supportReduction S' hsub hup).dist_subset_dom hSS', ?_⟩⟩
  · rwa [T.supportReduction_apply_of_mem_dist S' hsub hup hSS' hSdom] at hd
  · rwa [T.supportReduction_apply_of_mem_dist S' hsub hup hSS' _]

/-- `𝒮'_X = 𝒮_X ∩ S'` for the support reduction (`prop:HypTrUpCl`, Finset form). -/
theorem S_X_supportReduction {X : FinHypergraph V M loops}
    (hX' : X ∈ (T.supportReduction S' hsub hup).dom) (hX : X ∈ T.dom) [DecidablePred (· ∈ S')] :
    (T.supportReduction S' hsub hup).S_X X hX' = (T.S_X X hX).filter (· ∈ S') := by
  ext S; simp [T.mem_S_X_supportReduction_iff S' hsub hup hX' hX]

/-- `𝒮'_X = 𝒮_X ∩ S'` for the support reduction (`prop:HypTrUpCl`, Set form). -/
theorem coe_S_X_supportReduction {X : FinHypergraph V M loops}
    (hX' : X ∈ (T.supportReduction S' hsub hup).dom) (hX : X ∈ T.dom) :
    ((T.supportReduction S' hsub hup).S_X X hX' : Set (FinHypergraph V M loops)) =
      (T.S_X X hX : Set (FinHypergraph V M loops)) ∩ S' := by
  classical
  rw [T.S_X_supportReduction S' hsub hup hX' hX, Finset.coe_filter]; rfl

/-- Direct-sum decomposition formula for the action of the support reduction
(`prop:HypTrUpCl`). -/
theorem supportReduction_apply {X : FinHypergraph V M loops}
    (hX' : X ∈ (T.supportReduction S' hsub hup).dom) :
    (T.supportReduction S' hsub hup).apply X hX' =
      (X.directDiff (FinHypergraph.directSum ((T.supportReduction S' hsub hup).S_X X hX'))).oplus
        (FinHypergraph.directSum (T.partialMap.imageFinset
          ((T.supportReduction S' hsub hup).S_X X hX'))) := by
  set T' := T.supportReduction S' hsub hup
  have hℱ : (T'.S_X X hX' : Set _) ⊆ S' := fun _ hS ↦
    ((T.mem_S_X_supportReduction_iff S' hsub hup hX' hX').mp (Finset.mem_coe.mp hS)).2
  rw [T'.apply_eq_resid_oplus_directSum hX', resid_def, imageFinset_eq_of_apply
    (hℱ.trans T'.dist_subset_dom) (hℱ.trans (hsub.trans T.dist_subset_dom))
    fun _ hS ↦ T.supportReduction_apply_of_mem_dist S' hsub hup (hℱ hS) _]

/-- The support of a support reduction is contained in the original support (`prop:HypTrUpCl`). -/
theorem supportReduction_support_subset :
    (T.supportReduction S' hsub hup).support ⊆ T.support := fun _ hX' ↦ by
  have hXdom' := (T.supportReduction S' hsub hup).support_subset_dom hX'
  obtain ⟨S, hS⟩ := ((T.supportReduction S' hsub hup).mem_support_iff_S_X_nonempty hXdom').mp hX'
  exact (T.mem_support_iff_S_X_nonempty (supportReduction_dom _ _ _ _ ▸ hXdom')).mpr
    ⟨S, ((T.mem_S_X_supportReduction_iff S' hsub hup hXdom' _).mp hS).1⟩
theorem supportReduction_eq_self_of_null_mem (h0 : FinHypergraph.null ∈ S') :
    T.supportReduction S' hsub hup = T :=
  (T.supportReduction_unique S' hsub hup (IsSupportReduction.refl T)
    (eq_of_null_mem_of_isUpwardClosed hsub hup h0).symm).symm

end WithSubset

/-- Existence and uniqueness of the support reduction corresponding to `S'` (`prop:HypTrUpCl`). -/
theorem existsUnique_supportReduction (T : HypergraphTransform V M loops)
    (S' : Set (FinHypergraph V M loops)) (hsub : S' ⊆ T.dist) (hup : IsUpwardClosed S' T.dist) :
    ∃! T' : HypergraphTransform V M loops, IsSupportReduction T' T ∧ T'.dist = S' :=
  ⟨T.supportReduction S' hsub hup, ⟨T.supportReduction_isSupportReduction S' hsub hup,
      T.supportReduction_dist S' hsub hup⟩,
    fun _ ⟨hred, hdist⟩ ↦ T.supportReduction_unique S' hsub hup hred hdist⟩
theorem supportReduction_dist_eq_self (T : HypergraphTransform V M loops) :
    T.supportReduction T.dist (Set.Subset.refl _) (isUpwardClosed_self _) = T :=
  (T.supportReduction_unique T.dist (Set.Subset.refl _) (isUpwardClosed_self _)
    (IsSupportReduction.refl T) rfl).symm

end HypergraphTransform

theorem IsSupportReduction.support_subset {T' T : HypergraphTransform V M loops}
    (hred : IsSupportReduction T' T) : T'.support ⊆ T.support := by
  have h := isSupportReduction_iff.mp hred
  rw [T.supportReduction_unique T'.dist h.2.1 h.2.2.1 hred rfl]
  exact T.supportReduction_support_subset T'.dist h.2.1 h.2.2.1

end SupportReductionConstruction

/-! ### Concrete Non-Vacuity and Sharpness Witness on `Fin 4` -/

section Witnesses

private def singleEdgeHG {V : Type*} (vs : Finset V) (hvs : 2 ≤ vs.card) :
    FinHypergraph V Unit false :=
  ⟨vs, {⟨vs, (), hvs⟩}, fun _ h ↦ by rw [Finset.mem_singleton.mp h]⟩
private lemma singleEdgeHG_components {V : Type*} (vs : Finset V) (hvs : 2 ≤ vs.card)
    (hne : vs.Nonempty) : (singleEdgeHG vs hvs).components = {singleEdgeHG vs hvs} :=
  FinHypergraph.IsConnected.components_eq_singleton
    ⟨FinHypergraph.ne_null_iff_verts_nonempty.mpr hne, fun _ hu _ hv ↦
      FinHypergraph.VertConnected.of_mem_edges (Finset.mem_singleton_self _) hu hv⟩
private def vertHG {V : Type*} (v : V) : FinHypergraph V Unit false :=
  ⟨{v}, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
private lemma compDisjoint_vertHG {V : Type*} {X : FinHypergraph V Unit false} (v : V)
    (hedges : ∀ C ∈ X.components, C.edges.Nonempty) : X.CompDisjoint (vertHG v) := by
  rw [FinHypergraph.compDisjoint_iff, Finset.disjoint_left]; intro C hCX hCv
  obtain ⟨e, he⟩ := hedges C hCX
  exact Finset.notMem_empty e ((FinHypergraph.mem_components_isStrongSub hCv).2 he)

private lemma witness_branch {V M : Type*} {loops : Bool}
    {π : PartialTransform V M loops} {S P X : FinHypergraph V M loops}
    (hdom : π.dom = Set.univ) (hcomp : S.components ⊆ X.components)
    (hπS : π.apply S (hdom ▸ Set.mem_univ S) = P) (hP : P.verts ⊆ S.verts)
    (hX : X ∈ π.dom) (hπX : π.apply X hX = (X.directDiff S).oplus P) :
    let S_X := distSet π {S} X
    (π.imageFinset S_X : Set (FinHypergraph V M loops)).Pairwise FinHypergraph.VertDisjoint ∧
      (π.imageFinset S_X).card = S_X.card ∧ π.apply X hX =
        (X.directDiff (FinHypergraph.directSum S_X)).oplus
          (FinHypergraph.directSum (π.imageFinset S_X)) := by
  have hS_X : distSet π {S} X = {S} := by
    ext U; simp only [mem_distSet_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hdom ▸ Set.mem_univ U, h ▸ hπS ▸
      Finset.disjoint_of_subset_left hP
        (FinHypergraph.directDiff_vertDisjoint_of_components_subset hcomp).symm⟩⟩
  dsimp only; rw [hS_X, PartialTransform.imageFinset_singleton (hdom ▸ Set.mem_univ S), hπS]
  exact ⟨by simp, by simp, by simp [FinHypergraph.directSum_singleton, hπX]⟩

/-- Concrete `Fin 4` non-vacuity and sharpness witness exhibiting a nontrivial hypergraph
transformation `T`, a nonempty strict upward-closed subset `S' ⊂ T.dist` (whose complement
`T.dist \ S'` is not upward closed), and its support reduction `T'` satisfying
`T'.support ⊂ T.support` with `T'.support.Nonempty`. -/
theorem exists_nontrivial_supportReduction_witness :
    ∃ (T T' : HypergraphTransform (Fin 4) Unit false)
      (S' : Set (FinHypergraph (Fin 4) Unit false)),
      S' ⊂ T.dist ∧ S'.Nonempty ∧ IsUpwardClosed S' T.dist ∧
        ¬ IsUpwardClosed (T.dist \ S') T.dist ∧ IsSupportReduction T' T ∧
        T'.dist = S' ∧ T'.support ⊂ T.support ∧ T'.support.Nonempty ∧ T.support ⊂ T.dom := by
  classical
  let C₁ := singleEdgeHG ({0, 1} : Finset (Fin 4)) (by decide)
  let C₂ := singleEdgeHG ({2, 3} : Finset (Fin 4)) (by decide)
  let C₁₂ := C₁.oplus C₂; let P₁ := vertHG (0 : Fin 4); let P₂ := vertHG (2 : Fin 4)
  have hC₁comp : C₁.components = {C₁} := singleEdgeHG_components {0, 1} (by decide) ⟨0, by decide⟩
  have hC₂comp : C₂.components = {C₂} := singleEdgeHG_components {2, 3} (by decide) ⟨2, by decide⟩
  have hC₁₂comp : C₁₂.components = {C₁, C₂} := by
    rw [show C₁₂ = C₁.union C₂ from rfl, FinHypergraph.components_union_of_vertDisjoint
        (by rw [FinHypergraph.vertDisjoint_iff]; decide), hC₁comp, hC₂comp]
    ext C; simp [Finset.mem_insert, Finset.mem_singleton]
  have hC₁_sub_C₁₂ : C₁.components ⊆ C₁₂.components := by simp [hC₁comp, hC₁₂comp]
  have hnot_C₁₂_sub_C₁ : ¬ C₁₂.components ⊆ C₁.components := fun h ↦
    absurd (Finset.mem_singleton.mp (hC₁comp ▸ h (by simp [hC₁₂comp] : C₂ ∈ C₁₂.components)) ▸
      (by decide : (0 : Fin 4) ∈ C₁.verts)) (by decide)
  have hC₁_ne_C₁₂ : C₁ ≠ C₁₂ := fun h ↦ hnot_C₁₂_sub_C₁ (h ▸ Finset.Subset.rfl)
  have h0not : FinHypergraph.null ∉ ({C₁, C₁₂} : Set (FinHypergraph (Fin 4) Unit false)) := by
    rintro (h | h)
    · exact absurd (h.symm ▸ (by decide : (0 : Fin 4) ∈ C₁.verts)) (by decide)
    · exact Finset.notMem_empty 0 ((Set.mem_singleton_iff.mp h).symm ▸ (by
        simp [C₁₂, C₁, singleEdgeHG, FinHypergraph.oplus_eq_union] : (0 : Fin 4) ∈ C₁₂.verts))
  have hC₁_disj_P₁ : C₁.CompDisjoint P₁ := compDisjoint_vertHG 0 fun C hC ↦ by
    rw [hC₁comp, Finset.mem_singleton] at hC; subst hC; exact ⟨_, Finset.mem_singleton_self _⟩
  have hC₁₂_disj_P₂ : C₁₂.CompDisjoint P₂ := compDisjoint_vertHG 2 fun C hC ↦ by
    rw [hC₁₂comp, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> exact ⟨_, Finset.mem_singleton_self _⟩
  have hP₂_verts : P₂.verts ⊆ C₁₂.verts := fun _ hv ↦ by
    simp only [C₁₂, FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_verts_iff]
    exact Or.inr ((by decide : P₂.verts ⊆ C₂.verts) hv)
  let D_fun : FinHypergraph (Fin 4) Unit false → Finset (FinHypergraph (Fin 4) Unit false) :=
    fun X ↦ if C₁₂.components ⊆ X.components then {C₁₂}
      else if C₁.components ⊆ X.components then {C₁} else ∅
  have hD_spec : ∀ X, IsCompMaxSubset ({C₁, C₁₂} : Set (FinHypergraph (Fin 4) Unit false)) X
      (D_fun X) := fun X ↦ by
    dsimp only [D_fun]; split_ifs with h12 h1
    · refine ⟨by simp, by simp, fun h0 ↦ absurd h0 h0not, by simp [h12], fun T hT _ ↦ hT.elim
        (fun h ↦ ⟨C₁₂, Finset.mem_singleton_self _, h ▸ hC₁_sub_C₁₂⟩) fun h ↦
        ⟨C₁₂, Finset.mem_singleton_self _, Set.mem_singleton_iff.mp h ▸ Finset.Subset.rfl⟩⟩
    · refine ⟨by simp, by simp, fun h0 ↦ absurd h0 h0not, by simp [h1], fun T hT hTX ↦ hT.elim
        (fun h ↦ ⟨C₁, Finset.mem_singleton_self _, h ▸ Finset.Subset.rfl⟩)
        fun h ↦ absurd (Set.mem_singleton_iff.mp h ▸ hTX) h12⟩
    · exact ⟨by simp, by simp, fun h0 ↦ absurd h0 h0not, by simp, fun T hT hTX ↦ hT.elim
        (fun h ↦ absurd (h ▸ hTX) h1) fun h ↦ absurd (Set.mem_singleton_iff.mp h ▸ hTX) h12⟩
  have hmax : IsCompMax ({C₁, C₁₂} : Set (FinHypergraph (Fin 4) Unit false)) Set.univ :=
    ⟨Set.subset_univ _, fun X _ ↦ ⟨D_fun X, hD_spec X⟩⟩
  let π : PartialTransform (Fin 4) Unit false :=
    { dom := Set.univ
      toFun := fun X ↦
        if C₁₂.components ⊆ X.1.components then (X.1.directDiff C₁₂).oplus P₂
        else if C₁.components ⊆ X.1.components then (X.1.directDiff C₁).oplus P₁ else X.1 }
  have hπ_C₁ : π.apply C₁ (Set.mem_univ _) = P₁ := by
    simp [PartialTransform.apply_def, π, hnot_C₁₂_sub_C₁, FinHypergraph.oplus_eq_union]
  have hπ_C₁₂ : π.apply C₁₂ (Set.mem_univ _) = P₂ := by
    simp [PartialTransform.apply_def, π, FinHypergraph.oplus_eq_union]
  have hIsHT : IsHypergraphTransform π {C₁, C₁₂} := by
    refine ⟨Set.subset_univ _, ⟨fun S hS ↦ ?_, fun h0 ↦ absurd h0 h0not⟩, hmax, fun X hX ↦ ?_⟩
    · rcases hS with rfl | hS
      · exact hπ_C₁ ▸ hC₁_disj_P₁
      · obtain rfl := Set.mem_singleton_iff.mp hS; exact hπ_C₁₂ ▸ hC₁₂_disj_P₂
    · dsimp only; rw [compMaxSubset_eq hmax hX (hD_spec X)]; dsimp only [D_fun]
      split_ifs with h12 h1
      · exact witness_branch rfl h12 hπ_C₁₂ hP₂_verts hX
          (by simp [PartialTransform.apply_def, π, h12])
      · exact witness_branch rfl h1 hπ_C₁ (by decide : P₁.verts ⊆ C₁.verts) hX
          (by simp [PartialTransform.apply_def, π, h12, h1])
      · have hS_eq : distSet π ∅ X = ∅ := by ext S; simp
        rw [hS_eq, PartialTransform.imageFinset_empty, FinHypergraph.directSum_empty,
          FinHypergraph.directDiff_null, FinHypergraph.oplus_eq_union, FinHypergraph.union_null]
        exact ⟨by simp, rfl, by simp [PartialTransform.apply_def, π, h12, h1]⟩
  let T : HypergraphTransform (Fin 4) Unit false := ⟨π, {C₁, C₁₂}, hIsHT⟩
  let S' : Set (FinHypergraph (Fin 4) Unit false) := {C₁₂}
  have hsub : S' ⊆ T.dist := fun _ hU ↦ Or.inr hU
  have hup : IsUpwardClosed S' T.dist := fun _ V hU hV hcomp ↦ by
    rw [Set.mem_singleton_iff.mp hU] at hcomp
    exact hV.elim (fun h ↦ absurd (h ▸ hcomp) hnot_C₁₂_sub_C₁) id
  let T' := T.supportReduction S' hsub hup
  have hC₁_not_T' : C₁ ∉ T'.support := fun hmem ↦ by
    obtain ⟨U, hU⟩ := (T'.mem_support_iff_S_X_nonempty (T'.support_subset_dom hmem)).mp hmem
    have hUT := (T.mem_S_X_supportReduction_iff S' hsub hup _ (Set.mem_univ _)).mp hU
    exact hnot_C₁₂_sub_C₁ ((T.D_spec (Set.mem_univ _)).2.2.2.1 C₁₂
      (T.S_X_subset_D _ ((Set.mem_singleton_iff.mp hUT.2) ▸ hUT.1)))
  have hnull_not_T : FinHypergraph.null ∉ T.support := fun hmem ↦ by
    obtain ⟨U, hU⟩ := (T.mem_support_iff_S_X_nonempty (T.support_subset_dom hmem)).mp hmem
    have hU0 := (T.D_spec (T.support_subset_dom hmem)).2.2.2.1 U (T.S_X_subset_D _ hU)
    rw [FinHypergraph.null_components, Finset.subset_empty,
      FinHypergraph.components_eq_empty_iff] at hU0
    exact h0not (hU0 ▸ T.S_X_subset_dist _ hU)
  refine ⟨T, T', S',
    ⟨hsub, fun h ↦ hC₁_ne_C₁₂ (Set.mem_singleton_iff.mp (h (Or.inl rfl)))⟩, ⟨C₁₂, rfl⟩, hup,
    fun h ↦ (h ⟨Or.inl rfl, hC₁_ne_C₁₂⟩ (Or.inr rfl) hC₁_sub_C₁₂).2 rfl,
    T.supportReduction_isSupportReduction S' hsub hup, rfl,
    ⟨T.supportReduction_support_subset S' hsub hup,
      fun h ↦ hC₁_not_T' (h (T.dist_subset_support (Or.inl rfl)))⟩,
    ⟨C₁₂, T'.dist_subset_support rfl⟩,
    ⟨T.support_subset_dom, fun h ↦ hnull_not_T (h (Set.mem_univ _))⟩⟩

end Witnesses

end Papers.arxiv_2309_13641
