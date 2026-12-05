module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salma Kuhlmann, Michele Serra,
   "Automorphisms of valued Hahn groups", arXiv:2302.06290 (v4),
   https://arxiv.org/abs/2302.06290v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Automorphism.HahnGroup.Defs
public import Mathlib.SetTheory.Cardinal.Regular
public import Papers.arxiv_2302_06290.Skeleton
public import Papers.arxiv_2302_06290.SkeletonLifting

/-!
# Rayner Groups and Canonical Skeleton Lifting

This module formalizes Section 3.3 (`sec:rayner-groups`) of Kuhlmann and Serra,
*Automorphisms of valued Hahn groups* (`arXiv:2302.06290`):

1. Group families `IsGroupFamily` and Rayner subgroups `raynerSubgroup A hℱ`
   (`prop:rayner-family-yield-groups`, `def:rayner-group`), together with the characterization
   `isHahnGroup_raynerSubgroup_iff` of when a Rayner subgroup is a Hahn group.
2. Characterization `prop_rayner_groups_canonical_stable` (`prop:rayner-groups-canonical-stable`)
   of the canonical skeleton lifting property for Rayner groups via stability of `ℱ` under
   `SkeletonAut Γ A`, together with the ordered companion
   `canonicalOrderSkeletonLifts_raynerSubgroup_iff` and an explicit counterexample
   (`raynerGroup_canonicalLifting_rank_image_ne_counterexample`) showing that the literal
   set-equality formulation `τ̄(T) = T` in the source fails.
3. The `κ`-bounded families `boundedFamily Γ κ` and `κ`-bounded subgroups
   `boundedRaynerSubgroup A hκ`, proving `cor_k_bdd_have_canonical_lifting`
   (`cor:k-bdd-have-canonical-lifting`) and recovering the Hahn sum (`κ = ℵ₀`) and Hahn product
   (`κ = |G|⁺` / `Order.succ (max ℵ₀ |G|)`) special cases.

## Source correspondence

- `paper_grp_2026-02-26.tex`:
  - Group families & , :
    `IsGroupFamily`, `IsGroupFamily.empty_mem`, `IsGroupFamily.wf`, `isPWO_iff_isWF_linearOrder`,
    `IsGroupFamily.isWF_iff`, `IsGroupFamily.finite_mem`, `raynerSubgroup`,
    `mem_raynerSubgroup_iff`, `isHahnGroup_raynerSubgroup`, `isHahnGroup_raynerSubgroup_iff`.
  - :
    `hasCanonicalSkeletonLiftingProperty_raynerSubgroup_of_stable`,
    `prop_rayner_groups_canonical_stable`, `hasSkeletonLiftingProperty_raynerSubgroup`,
    `canonicalOrderSkeletonLifts_raynerSubgroup_of_stable`,
    `canonicalOrderSkeletonLifts_raynerSubgroup_iff`, `shiftOneRatSkeletonAut`,
    `raynerGroup_canonicalLifting_rank_image_ne_counterexample`,
    `not_forall_rank_image_eq_of_canonicalLifting`, `shiftOneRatOrderSkeletonAut`,
    `raynerGroup_canonicalOrderLifting_rank_image_ne_counterexample`,
    `not_forall_rank_image_eq_of_canonicalOrderLifting`.
  - `κ`-bounded subgroups & :
    `boundedFamily`, `mem_boundedFamily_iff`, `isGroupFamily_boundedFamily`,
    `boundedRaynerSubgroup`, `mem_boundedRaynerSubgroup_iff`, `singleton_mem_boundedFamily`,
    `isHahnGroup_boundedRaynerSubgroup`, `cor_k_bdd_have_canonical_lifting`,
    `hasSkeletonLiftingProperty_boundedRaynerSubgroup`,
    `boundedRaynerSubgroup_aleph0_eq_hahnSumSubgroup`,
    `hasCanonicalSkeletonLiftingProperty_hahnSumSubgroup`,
    `boundedRaynerSubgroup_succ_max_rank_eq_top`, `boundedRaynerSubgroup_succ_max_card_eq_top`,
    `boundedRaynerSubgroup_succ_card_eq_top`.

## Formalization Notes

- `paper_grp_2026-02-26.tex` L792 (`prop:rayner-groups-canonical-stable`) writes `τ̄(T) = T`
  rather than `τ̄(T) ∈ ℱ`, contradicting its own proof (L795, L798) and Corollary 3.3.3 (L811);
  we formalize the setwise-invariance formulation `τ.rank '' T ∈ ℱ` and exhibit an explicit
  counterexample on `∐ ℤ, ℚ`.
- `paper_grp_2026-02-26.tex` L771–779 omits `ℱ.Nonempty` (needed for `∅ ∈ ℱ`, hence
  `0 ∈ G(ℱ)` in L784) and L797 tacitly assumes nontrivial fibers `Nontrivial (A γ)`; both
  hypotheses are made explicit here. See `Papers/arxiv_2302_06290/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2302_06290

open PaperLib HahnProduct
open scoped Cardinal PaperLib.OrderAddMonoidIso

section GroupFamiliesAndRaynerGroups

/-- A *group family* on a linearly ordered chain `Γ` is a nonempty family `ℱ` of partially
well-ordered subsets of `Γ` closed under finite unions and subsets
(`prop:rayner-family-yield-groups`). The field `nonempty` makes explicit the tacit assumption
needed so that `∅ ∈ ℱ` and `0 ∈ G(ℱ)`. -/
structure IsGroupFamily {Γ : Type*} [LinearOrder Γ] (ℱ : Set (Set Γ)) : Prop where
  /-- The family `ℱ` contains at least one set, ensuring `∅ ∈ ℱ`. -/
  nonempty : ℱ.Nonempty
  /-- Every member of `ℱ` is partially well-ordered. -/
  pwo : ∀ s ∈ ℱ, s.IsPWO
  /-- `ℱ` is closed under binary unions. -/
  union_mem : ∀ {s t}, s ∈ ℱ → t ∈ ℱ → s ∪ t ∈ ℱ
  /-- `ℱ` is downward closed under inclusion. -/
  subset_mem : ∀ {s t}, s ∈ ℱ → t ⊆ s → t ∈ ℱ

/-- Unfolding characterization of `IsGroupFamily`. -/
theorem isGroupFamily_iff {Γ : Type*} [LinearOrder Γ] (ℱ : Set (Set Γ)) :
    IsGroupFamily ℱ ↔
      ℱ.Nonempty ∧ (∀ s ∈ ℱ, s.IsPWO) ∧ (∀ {s t}, s ∈ ℱ → t ∈ ℱ → s ∪ t ∈ ℱ) ∧
        (∀ {s t}, s ∈ ℱ → t ⊆ s → t ∈ ℱ) :=
  ⟨fun h ↦ ⟨h.nonempty, h.pwo, h.union_mem, h.subset_mem⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Every group family contains the empty set. -/
theorem IsGroupFamily.empty_mem {Γ : Type*} [LinearOrder Γ] {ℱ : Set (Set Γ)}
    (hℱ : IsGroupFamily ℱ) : ∅ ∈ ℱ := by
  obtain ⟨s, hs⟩ := hℱ.nonempty
  exact hℱ.subset_mem hs (Set.empty_subset s)

/-- Every member of a group family on a linear order is well-founded (well-ordered). -/
theorem IsGroupFamily.wf {Γ : Type*} [LinearOrder Γ] {ℱ : Set (Set Γ)}
    (hℱ : IsGroupFamily ℱ) {s : Set Γ} (hs : s ∈ ℱ) : s.IsWF :=
  (hℱ.pwo s hs).isWF

/-- On a linear order, partially well-ordered subsets coincide with well-founded (well-ordered)
subsets (`Set.isPWO_iff_isWF`). -/
theorem isPWO_iff_isWF_linearOrder {Γ : Type*} [LinearOrder Γ] {s : Set Γ} :
    s.IsPWO ↔ s.IsWF :=
  Set.isPWO_iff_isWF

/-- Characterization of `IsGroupFamily` using well-founded (`Set.IsWF`) subsets in place of
partially well-ordered (`Set.IsPWO`) subsets. -/
theorem IsGroupFamily.isWF_iff {Γ : Type*} [LinearOrder Γ] (ℱ : Set (Set Γ)) :
    IsGroupFamily ℱ ↔
      ℱ.Nonempty ∧ (∀ s ∈ ℱ, s.IsWF) ∧ (∀ {s t}, s ∈ ℱ → t ∈ ℱ → s ∪ t ∈ ℱ) ∧
        (∀ {s t}, s ∈ ℱ → t ⊆ s → t ∈ ℱ) := by
  simp only [isGroupFamily_iff, isPWO_iff_isWF_linearOrder]

/-- If a group family contains every singleton `{γ}`, then it contains every finite subset of `Γ`.
-/
theorem IsGroupFamily.finite_mem {Γ : Type*} [LinearOrder Γ] {ℱ : Set (Set Γ)}
    (hℱ : IsGroupFamily ℱ) (hSingle : ∀ γ : Γ, {γ} ∈ ℱ) {s : Set Γ} (hs : s.Finite) :
    s ∈ ℱ := by
  have hfin : (hs.toFinset : Set Γ) ∈ ℱ := by
    induction hs.toFinset using Finset.induction with
    | empty => simpa using hℱ.empty_mem
    | insert γ t _ ih =>
      rw [Finset.coe_insert, Set.insert_eq]
      exact hℱ.union_mem (hSingle γ) ih
  simpa using hfin

/-- The family of finite subsets of `Γ` is a group family. -/
theorem isGroupFamily_finite (Γ : Type*) [LinearOrder Γ] :
    IsGroupFamily { T : Set Γ | T.Finite } where
  nonempty := ⟨∅, Set.finite_empty⟩
  pwo _ hs := hs.isPWO
  union_mem hs ht := hs.union ht
  subset_mem hs hsub := hs.subset hsub

/-- The *Rayner subgroup* `G(ℱ) ≤ HahnProduct Γ A` attached to a group family `ℱ`, consisting of
elements whose support belongs to `ℱ` (`prop:rayner-family-yield-groups`, `def:rayner-group`). -/
def raynerSubgroup {Γ : Type*} [LinearOrder Γ] (A : Γ → Type*) [∀ γ, AddCommGroup (A γ)]
    {ℱ : Set (Set Γ)} (hℱ : IsGroupFamily ℱ) : AddSubgroup (HahnProduct Γ A) where
  carrier := { g | g.support ∈ ℱ }
  zero_mem' := by simpa [support_zero] using hℱ.empty_mem
  add_mem' {g h} hg hh := hℱ.subset_mem (hℱ.union_mem hg hh) (support_add_subset g h)
  neg_mem' {g} hg := by simpa only [Set.mem_ofPred_eq, support_neg] using hg

@[simp, grind =]
theorem mem_raynerSubgroup_iff {Γ : Type*} [LinearOrder Γ] {A : Γ → Type*}
    [∀ γ, AddCommGroup (A γ)] {ℱ : Set (Set Γ)} {hℱ : IsGroupFamily ℱ}
    {g : HahnProduct Γ A} :
    g ∈ raynerSubgroup A hℱ ↔ g.support ∈ ℱ :=
  Iff.rfl

/-- The Rayner subgroup attached to the family of finite subsets equals `hahnSumSubgroup Γ A`. -/
theorem raynerSubgroup_finite_eq_hahnSumSubgroup {Γ : Type*} [LinearOrder Γ] (A : Γ → Type*)
    [∀ γ, AddCommGroup (A γ)] :
    raynerSubgroup A (isGroupFamily_finite Γ) = hahnSumSubgroup Γ A := by
  ext g
  simp

/-- If `ℱ` contains all singletons `{γ}`, then `raynerSubgroup A hℱ` is a Hahn group. -/
theorem isHahnGroup_raynerSubgroup {Γ : Type*} [LinearOrder Γ] (A : Γ → Type*)
    [∀ γ, AddCommGroup (A γ)] {ℱ : Set (Set Γ)} (hℱ : IsGroupFamily ℱ)
    (hSingle : ∀ γ : Γ, {γ} ∈ ℱ) :
    IsHahnGroup (raynerSubgroup A hℱ) := by
  intro g hg
  rw [mem_hahnSumSubgroup_iff] at hg
  exact mem_raynerSubgroup_iff.mpr (hℱ.finite_mem hSingle hg)

/-- Under nontrivial components, `raynerSubgroup A hℱ` is a Hahn group if and only if `ℱ`
contains every singleton `{γ}`. -/
theorem isHahnGroup_raynerSubgroup_iff {Γ : Type*} [LinearOrder Γ] (A : Γ → Type*)
    [∀ γ, AddCommGroup (A γ)] [∀ γ, Nontrivial (A γ)]
    {ℱ : Set (Set Γ)} (hℱ : IsGroupFamily ℱ) :
    IsHahnGroup (raynerSubgroup A hℱ) ↔ ∀ γ : Γ, {γ} ∈ ℱ := by
  refine ⟨fun hG γ ↦ ?_, isHahnGroup_raynerSubgroup A hℱ⟩
  obtain ⟨a, ha⟩ := exists_ne (0 : A γ)
  have hmem : single γ a ∈ raynerSubgroup A hℱ := hG.single_mem γ a
  rwa [mem_raynerSubgroup_iff, support_single_of_ne ha] at hmem

end GroupFamiliesAndRaynerGroups

section CanonicalLiftingRayner

/-- If a group family `ℱ` is stable under the rank action of `SkeletonAut Γ A`, then the Rayner
subgroup `raynerSubgroup A hℱ` has the canonical skeleton lifting property. -/
theorem hasCanonicalSkeletonLiftingProperty_raynerSubgroup_of_stable
    {Γ : Type*} [LinearOrder Γ] {A : Γ → Type*} [∀ γ, AddCommGroup (A γ)]
    {ℱ : Set (Set Γ)} (hℱ : IsGroupFamily ℱ)
    (hStab : ∀ (τ : SkeletonAut Γ A) (T : Set Γ), T ∈ ℱ → τ.rank '' T ∈ ℱ) :
    HasCanonicalSkeletonLiftingProperty (raynerSubgroup A hℱ) := by
  rw [hasCanonicalSkeletonLiftingProperty_iff]
  intro τ
  rw [canonicalSkeletonLifts_iff]
  intro g
  constructor
  · intro hg
    rw [mem_raynerSubgroup_iff] at hg ⊢
    rw [canonicalSkeletonLiftFun_support]
    exact hStab τ g.support hg
  · intro hτg
    rw [mem_raynerSubgroup_iff] at hτg ⊢
    rw [canonicalSkeletonLiftFun_support] at hτg
    have hinv := hStab τ⁻¹ (τ.rank '' g.support) hτg
    have himg : τ⁻¹.rank '' (τ.rank '' g.support) = g.support := by
      ext γ
      simp
    rwa [himg] at hinv

/-- Characterization of canonical skeleton lifting for Rayner subgroups
(`prop:rayner-groups-canonical-stable`, repaired from the literal `τ̄(T) = T` statement): under
nontrivial components, `raynerSubgroup A hℱ` has the canonical skeleton lifting property if and
only if `ℱ` is setwise invariant under `τ.rank` for all `τ : SkeletonAut Γ A`. -/
theorem prop_rayner_groups_canonical_stable {Γ : Type*} [LinearOrder Γ]
    {A : Γ → Type*} [∀ γ, AddCommGroup (A γ)] [∀ γ, Nontrivial (A γ)]
    {ℱ : Set (Set Γ)} (hℱ : IsGroupFamily ℱ) :
    HasCanonicalSkeletonLiftingProperty (raynerSubgroup A hℱ) ↔
      ∀ (τ : SkeletonAut Γ A) (T : Set Γ), T ∈ ℱ → τ.rank '' T ∈ ℱ := by
  refine ⟨fun hLift τ T hT ↦ ?_, hasCanonicalSkeletonLiftingProperty_raynerSubgroup_of_stable hℱ⟩
  classical
  let a : ∀ γ : Γ, A γ := fun γ ↦ Classical.choose (exists_ne (0 : A γ))
  have ha : ∀ γ : Γ, a γ ≠ 0 := fun γ ↦ Classical.choose_spec (exists_ne (0 : A γ))
  let f : ∀ γ : Γ, A γ := fun γ ↦ if γ ∈ T then a γ else 0
  have hsupp : { γ : Γ | f γ ≠ 0 } = T := by
    ext γ
    by_cases hγ : γ ∈ T <;> simp [f, hγ, ha γ]
  let g : HahnProduct Γ A := HahnProduct.mk f (hsupp.symm ▸ hℱ.pwo T hT)
  have hg_supp : g.support = T := hsupp
  have hg_mem : g ∈ raynerSubgroup A hℱ := by
    rw [mem_raynerSubgroup_iff, hg_supp]
    exact hT
  have hlift_mem : canonicalSkeletonLiftFun τ g ∈ raynerSubgroup A hℱ :=
    ((canonicalSkeletonLifts_iff _ _).mp ((hasCanonicalSkeletonLiftingProperty_iff _).mp hLift τ)
      g).mp hg_mem
  rw [mem_raynerSubgroup_iff, canonicalSkeletonLiftFun_support, hg_supp] at hlift_mem
  exact hlift_mem

/-- When `ℱ` contains all singletons and is stable under `SkeletonAut Γ A`, the Hahn group
`raynerSubgroup A hℱ` admits the canonical section `canonicalSkeletonSection`, hence has the
skeleton lifting property. -/
theorem hasSkeletonLiftingProperty_raynerSubgroup {Γ : Type*} [LinearOrder Γ]
    (A : Γ → Type*) [∀ γ, AddCommGroup (A γ)] [∀ γ, Nontrivial (A γ)]
    {ℱ : Set (Set Γ)} (hℱ : IsGroupFamily ℱ) (hSingle : ∀ γ : Γ, {γ} ∈ ℱ)
    (hStab : ∀ (τ : SkeletonAut Γ A) (T : Set Γ), T ∈ ℱ → τ.rank '' T ∈ ℱ) :
    HasSkeletonLiftingProperty (isHahnGroup_raynerSubgroup A hℱ hSingle) :=
  (hasSkeletonLiftingProperty_iff _).mpr
    ⟨canonicalSkeletonSection (isHahnGroup_raynerSubgroup A hℱ hSingle)
      (hasCanonicalSkeletonLiftingProperty_raynerSubgroup_of_stable hℱ hStab),
      isSkeletonSection_canonicalSkeletonSection _ _⟩

/-- Ordered stability implies that every `τ : OrderSkeletonAut Γ A` lifts canonically to
`raynerSubgroup A hℱ`. -/
theorem canonicalOrderSkeletonLifts_raynerSubgroup_of_stable
    {Γ : Type*} [LinearOrder Γ] {A : Γ → Type*} [∀ γ, AddCommGroup (A γ)]
    [∀ γ, LinearOrder (A γ)] {ℱ : Set (Set Γ)} (hℱ : IsGroupFamily ℱ)
    (hStab : ∀ (τ : OrderSkeletonAut Γ A) (T : Set Γ), T ∈ ℱ → τ.rank '' T ∈ ℱ) :
    ∀ τ : OrderSkeletonAut Γ A, CanonicalOrderSkeletonLifts (raynerSubgroup A hℱ) τ := by
  intro τ
  rw [canonicalOrderSkeletonLifts_iff]
  intro g
  constructor
  · intro hg
    rw [mem_raynerSubgroup_iff] at hg ⊢
    rw [canonicalSkeletonLiftFun_support, OrderSkeletonIso.toSkeletonIso_rank]
    exact hStab τ g.support hg
  · intro hτg
    rw [mem_raynerSubgroup_iff] at hτg ⊢
    rw [canonicalSkeletonLiftFun_support, OrderSkeletonIso.toSkeletonIso_rank] at hτg
    have hinv := hStab τ⁻¹ (τ.rank '' g.support) hτg
    have himg : τ⁻¹.rank '' (τ.rank '' g.support) = g.support := by
      ext γ
      simp
    rwa [himg] at hinv

/-- Characterization of canonical ordered skeleton lifting for `raynerSubgroup A hℱ` under
nontrivial linearly ordered components. -/
theorem canonicalOrderSkeletonLifts_raynerSubgroup_iff
    {Γ : Type*} [LinearOrder Γ] {A : Γ → Type*} [∀ γ, AddCommGroup (A γ)]
    [∀ γ, LinearOrder (A γ)] [∀ γ, Nontrivial (A γ)]
    {ℱ : Set (Set Γ)} (hℱ : IsGroupFamily ℱ) :
    (∀ τ : OrderSkeletonAut Γ A, CanonicalOrderSkeletonLifts (raynerSubgroup A hℱ) τ) ↔
      ∀ (τ : OrderSkeletonAut Γ A) (T : Set Γ), T ∈ ℱ → τ.rank '' T ∈ ℱ := by
  refine ⟨fun hLift τ T hT ↦ ?_, canonicalOrderSkeletonLifts_raynerSubgroup_of_stable hℱ⟩
  classical
  let a : ∀ γ : Γ, A γ := fun γ ↦ Classical.choose (exists_ne (0 : A γ))
  have ha : ∀ γ : Γ, a γ ≠ 0 := fun γ ↦ Classical.choose_spec (exists_ne (0 : A γ))
  let f : ∀ γ : Γ, A γ := fun γ ↦ if γ ∈ T then a γ else 0
  have hsupp : { γ : Γ | f γ ≠ 0 } = T := by
    ext γ
    by_cases hγ : γ ∈ T <;> simp [f, hγ, ha γ]
  let g : HahnProduct Γ A := HahnProduct.mk f (hsupp.symm ▸ hℱ.pwo T hT)
  have hg_supp : g.support = T := hsupp
  have hg_mem : g ∈ raynerSubgroup A hℱ := by
    rw [mem_raynerSubgroup_iff, hg_supp]
    exact hT
  have hlift_mem : canonicalSkeletonLiftFun τ.toSkeletonIso g ∈ raynerSubgroup A hℱ :=
    ((canonicalOrderSkeletonLifts_iff _ _).mp (hLift τ) g).mp hg_mem
  rw [mem_raynerSubgroup_iff, canonicalSkeletonLiftFun_support,
    OrderSkeletonIso.toSkeletonIso_rank, hg_supp] at hlift_mem
  exact hlift_mem

/-- Ordered section corollary for stable Rayner Hahn groups with Archimedean nontrivial
components. -/
theorem oAutOrderSkeletonAutHom_comp_canonicalOrderSkeletonSection_raynerSubgroup
    {Γ : Type*} [LinearOrder Γ] (A : Γ → Type*) [∀ γ, AddCommGroup (A γ)]
    [∀ γ, LinearOrder (A γ)] [∀ γ, IsOrderedAddMonoid (A γ)]
    [∀ γ, Archimedean (A γ)] [∀ γ, Nontrivial (A γ)]
    {ℱ : Set (Set Γ)} (hℱ : IsGroupFamily ℱ) (hSingle : ∀ γ : Γ, {γ} ∈ ℱ)
    (hStab : ∀ (τ : OrderSkeletonAut Γ A) (T : Set Γ), T ∈ ℱ → τ.rank '' T ∈ ℱ) :
    (oAutOrderSkeletonAutHom (isHahnGroup_raynerSubgroup A hℱ hSingle)).comp
        (canonicalOrderSkeletonSection
          (canonicalOrderSkeletonLifts_raynerSubgroup_of_stable hℱ hStab)) =
      MonoidHom.id (OrderSkeletonAut Γ A) :=
  oAutOrderSkeletonAutHom_comp_canonicalOrderSkeletonSection _ _

/-- The `+1` shift skeleton automorphism on `ℤ` with constant `ℚ` components. -/
def shiftOneRatSkeletonAut : SkeletonAut ℤ (fun _ ↦ ℚ) where
  rank := shiftOneOrderIso
  comp _ := AddEquiv.refl ℚ

@[simp]
theorem shiftOneRatSkeletonAut_rank : shiftOneRatSkeletonAut.rank = shiftOneOrderIso := by rfl

/-- Explicit counterexample to the literal equality `τ̄(T) = T` in
`prop:rayner-groups-canonical-stable` (L792): on `ℤ` with constant `ℚ` fibers and
`ℱ = { T : Set ℤ | T.Finite }`, `raynerSubgroup (fun _ ↦ ℚ) (isGroupFamily_finite ℤ)` has the
canonical lifting property, yet `{0} ∈ ℱ` and `shiftOneRatSkeletonAut.rank '' {0} ≠ {0}`. -/
theorem raynerGroup_canonicalLifting_rank_image_ne_counterexample :
    HasCanonicalSkeletonLiftingProperty
      (raynerSubgroup (fun _ : ℤ ↦ ℚ) (isGroupFamily_finite ℤ)) ∧
      ({0} : Set ℤ) ∈ { T : Set ℤ | T.Finite } ∧
      shiftOneRatSkeletonAut.rank '' ({0} : Set ℤ) ≠ ({0} : Set ℤ) := by
  refine ⟨hasCanonicalSkeletonLiftingProperty_raynerSubgroup_of_stable (isGroupFamily_finite ℤ)
    (fun τ T hT ↦ hT.image τ.rank), Set.finite_singleton 0, ?_⟩
  intro h
  have h1 : (1 : ℤ) ∈ shiftOneRatSkeletonAut.rank '' ({0} : Set ℤ) :=
    ⟨0, Set.mem_singleton 0, by simp⟩
  rw [h, Set.mem_singleton_iff] at h1
  omega

/-- Refutation of the universal literal equality statement `τ̄(T) = T` from L792. -/
theorem not_forall_rank_image_eq_of_canonicalLifting :
    ¬ ∀ (ℱ : Set (Set ℤ)) (hℱ : IsGroupFamily ℱ),
      HasCanonicalSkeletonLiftingProperty (raynerSubgroup (fun _ : ℤ ↦ ℚ) hℱ) →
        ∀ (τ : SkeletonAut ℤ (fun _ ↦ ℚ)) (T : Set ℤ), T ∈ ℱ → τ.rank '' T = T := by
  intro hall
  have h := raynerGroup_canonicalLifting_rank_image_ne_counterexample
  exact h.2.2 (hall { T : Set ℤ | T.Finite } (isGroupFamily_finite ℤ) h.1
    shiftOneRatSkeletonAut {0} h.2.1)

/-- The `+1` shift ordered skeleton automorphism on `ℤ` with constant `ℚ` components. -/
def shiftOneRatOrderSkeletonAut : OrderSkeletonAut ℤ (fun _ ↦ ℚ) where
  rank := shiftOneOrderIso
  comp _ := OrderAddMonoidIso.refl ℚ

@[simp]
theorem shiftOneRatOrderSkeletonAut_rank :
    shiftOneRatOrderSkeletonAut.rank = shiftOneOrderIso := by rfl

/-- Explicit ordered-skeleton counterexample to the literal equality `τ̄(T) = T` in
`prop:rayner-groups-canonical-stable` (L792): on `ℤ` with constant `ℚ` fibers and
`ℱ = { T : Set ℤ | T.Finite }`, every `τ : OrderSkeletonAut ℤ (fun _ ↦ ℚ)` lifts canonically
to `raynerSubgroup (fun _ ↦ ℚ) (isGroupFamily_finite ℤ)`, yet `{0} ∈ ℱ` and
`shiftOneRatOrderSkeletonAut.rank '' {0} ≠ {0}`. -/
theorem raynerGroup_canonicalOrderLifting_rank_image_ne_counterexample :
    (∀ τ : OrderSkeletonAut ℤ (fun _ : ℤ ↦ ℚ),
      CanonicalOrderSkeletonLifts
        (raynerSubgroup (fun _ : ℤ ↦ ℚ) (isGroupFamily_finite ℤ)) τ) ∧
      ({0} : Set ℤ) ∈ { T : Set ℤ | T.Finite } ∧
      shiftOneRatOrderSkeletonAut.rank '' ({0} : Set ℤ) ≠ ({0} : Set ℤ) := by
  refine ⟨canonicalOrderSkeletonLifts_raynerSubgroup_of_stable (isGroupFamily_finite ℤ)
    (fun τ T hT ↦ hT.image τ.rank), Set.finite_singleton 0, ?_⟩
  intro h
  have h1 : (1 : ℤ) ∈ shiftOneRatOrderSkeletonAut.rank '' ({0} : Set ℤ) :=
    ⟨0, Set.mem_singleton 0, by simp⟩
  rw [h, Set.mem_singleton_iff] at h1
  omega

/-- Refutation of the universal literal equality statement `τ̄(T) = T` from L792 for ordered
skeleton automorphisms. -/
theorem not_forall_rank_image_eq_of_canonicalOrderLifting :
    ¬ ∀ (ℱ : Set (Set ℤ)) (hℱ : IsGroupFamily ℱ),
      (∀ τ : OrderSkeletonAut ℤ (fun _ : ℤ ↦ ℚ),
        CanonicalOrderSkeletonLifts (raynerSubgroup (fun _ : ℤ ↦ ℚ) hℱ) τ) →
        ∀ (τ : OrderSkeletonAut ℤ (fun _ : ℤ ↦ ℚ)) (T : Set ℤ), T ∈ ℱ → τ.rank '' T = T := by
  intro hall
  have h := raynerGroup_canonicalOrderLifting_rank_image_ne_counterexample
  exact h.2.2 (hall { T : Set ℤ | T.Finite } (isGroupFamily_finite ℤ) h.1
    shiftOneRatOrderSkeletonAut {0} h.2.1)

end CanonicalLiftingRayner

section KappaBoundedSubgroups

universe u v

/-- The family `ℱ_κ` of partially well-ordered subsets of `Γ` of cardinality strictly less than
`κ` (`def` L801–805). -/
def boundedFamily (Γ : Type u) [Preorder Γ] (κ : Cardinal.{u}) : Set (Set Γ) :=
  { T : Set Γ | T.IsPWO ∧ #T < κ }

/-- Definitional characterization of `boundedFamily`. -/
theorem boundedFamily_def (Γ : Type u) [Preorder Γ] (κ : Cardinal.{u}) :
    boundedFamily Γ κ = { T : Set Γ | T.IsPWO ∧ #T < κ } := by
  rfl

@[simp, grind =]
theorem mem_boundedFamily_iff {Γ : Type u} [Preorder Γ] {κ : Cardinal.{u}} {T : Set Γ} :
    T ∈ boundedFamily Γ κ ↔ T.IsPWO ∧ #T < κ :=
  Iff.rfl

/-- For any infinite cardinal `κ ≥ ℵ₀`, `boundedFamily Γ κ` is a group family. -/
theorem isGroupFamily_boundedFamily (Γ : Type u) [LinearOrder Γ] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) :
    IsGroupFamily (boundedFamily Γ κ) where
  nonempty := ⟨∅, Set.isPWO_empty, by simp [lt_of_lt_of_le Cardinal.aleph0_pos hκ]⟩
  pwo _ hs := hs.1
  union_mem {s t} hs ht :=
    ⟨hs.1.union ht.1, (Cardinal.mk_union_le s t).trans_lt (Cardinal.add_lt_of_lt hκ hs.2 ht.2)⟩
  subset_mem {s t} hs hsub :=
    ⟨hs.1.mono hsub, (Cardinal.mk_le_mk_of_subset hsub).trans_lt hs.2⟩

/-- The `κ`-bounded Rayner subgroup `G_κ` of elements of `HahnProduct Γ A` whose support has
cardinality strictly less than `κ` (`def` L801–805). -/
def boundedRaynerSubgroup {Γ : Type u} [LinearOrder Γ] (A : Γ → Type v)
    [∀ γ, AddCommGroup (A γ)] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    AddSubgroup (HahnProduct Γ A) :=
  raynerSubgroup A (isGroupFamily_boundedFamily Γ hκ)

/-- Definitional characterization of `boundedRaynerSubgroup`. -/
theorem boundedRaynerSubgroup_def {Γ : Type u} [LinearOrder Γ] (A : Γ → Type v)
    [∀ γ, AddCommGroup (A γ)] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    boundedRaynerSubgroup A hκ = raynerSubgroup A (isGroupFamily_boundedFamily Γ hκ) := by
  rfl

@[simp, grind =]
theorem mem_boundedRaynerSubgroup_iff {Γ : Type u} [LinearOrder Γ] {A : Γ → Type v}
    [∀ γ, AddCommGroup (A γ)] {κ : Cardinal.{u}} {hκ : ℵ₀ ≤ κ} {g : HahnProduct Γ A} :
    g ∈ boundedRaynerSubgroup A hκ ↔ #g.support < κ := by
  rw [boundedRaynerSubgroup_def, mem_raynerSubgroup_iff, mem_boundedFamily_iff]
  exact and_iff_right g.isPWO_support

/-- Every singleton `{γ}` belongs to `boundedFamily Γ κ` whenever `ℵ₀ ≤ κ`. -/
theorem singleton_mem_boundedFamily {Γ : Type u} [Preorder Γ] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (γ : Γ) :
    ({γ} : Set Γ) ∈ boundedFamily Γ κ := by
  refine ⟨Set.isPWO_singleton γ, ?_⟩
  rw [Cardinal.mk_singleton]
  exact lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ

/-- Every `κ`-bounded Rayner subgroup (`ℵ₀ ≤ κ`) is a Hahn group. -/
theorem isHahnGroup_boundedRaynerSubgroup {Γ : Type u} [LinearOrder Γ] (A : Γ → Type v)
    [∀ γ, AddCommGroup (A γ)] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    IsHahnGroup (boundedRaynerSubgroup A hκ) :=
  isHahnGroup_raynerSubgroup A (isGroupFamily_boundedFamily Γ hκ) (singleton_mem_boundedFamily hκ)

/-- Every `κ`-bounded Rayner subgroup for an infinite regular cardinal `κ` has the canonical
skeleton lifting property (`cor:k-bdd-have-canonical-lifting`). -/
theorem cor_k_bdd_have_canonical_lifting {Γ : Type u} [LinearOrder Γ]
    (A : Γ → Type v) [∀ γ, AddCommGroup (A γ)]
    {κ : Cardinal.{u}} (hκreg : κ.IsRegular) :
    HasCanonicalSkeletonLiftingProperty (boundedRaynerSubgroup A hκreg.aleph0_le) := by
  refine hasCanonicalSkeletonLiftingProperty_raynerSubgroup_of_stable
    (isGroupFamily_boundedFamily Γ hκreg.aleph0_le) fun τ T hT ↦ ?_
  rw [mem_boundedFamily_iff] at hT ⊢
  refine ⟨hT.1.image_of_monotone τ.rank.monotone, ?_⟩
  rw [Cardinal.mk_image_eq τ.rank.injective]
  exact hT.2

/-- Under nontrivial components, every `κ`-bounded Rayner subgroup for a regular cardinal `κ`
admits the canonical section and hence has the skeleton lifting property
(`cor:k-bdd-have-canonical-lifting`). -/
theorem hasSkeletonLiftingProperty_boundedRaynerSubgroup {Γ : Type u} [LinearOrder Γ]
    (A : Γ → Type v) [∀ γ, AddCommGroup (A γ)] [∀ γ, Nontrivial (A γ)]
    {κ : Cardinal.{u}} (hκreg : κ.IsRegular) :
    HasSkeletonLiftingProperty (isHahnGroup_boundedRaynerSubgroup A hκreg.aleph0_le) :=
  (hasSkeletonLiftingProperty_iff _).mpr
    ⟨canonicalSkeletonSection (isHahnGroup_boundedRaynerSubgroup A hκreg.aleph0_le)
      (cor_k_bdd_have_canonical_lifting A hκreg),
      isSkeletonSection_canonicalSkeletonSection _ _⟩

/-- Every `τ : OrderSkeletonAut Γ A` lifts canonically to `boundedRaynerSubgroup A hκreg.aleph0_le`.
-/
theorem canonicalOrderSkeletonLifts_boundedRaynerSubgroup {Γ : Type u} [LinearOrder Γ]
    (A : Γ → Type v) [∀ γ, AddCommGroup (A γ)] [∀ γ, LinearOrder (A γ)]
    {κ : Cardinal.{u}} (hκreg : κ.IsRegular) :
    ∀ τ : OrderSkeletonAut Γ A,
      CanonicalOrderSkeletonLifts (boundedRaynerSubgroup A hκreg.aleph0_le) τ := by
  refine canonicalOrderSkeletonLifts_raynerSubgroup_of_stable
    (isGroupFamily_boundedFamily Γ hκreg.aleph0_le) fun τ T hT ↦ ?_
  rw [mem_boundedFamily_iff] at hT ⊢
  refine ⟨hT.1.image_of_monotone τ.rank.monotone, ?_⟩
  rw [Cardinal.mk_image_eq τ.rank.injective]
  exact hT.2

/-- The `ℵ₀`-bounded subgroup coincides with the Hahn sum `hahnSumSubgroup Γ A` (L804). -/
theorem boundedRaynerSubgroup_aleph0_eq_hahnSumSubgroup {Γ : Type u} [LinearOrder Γ]
    (A : Γ → Type v) [∀ γ, AddCommGroup (A γ)] :
    boundedRaynerSubgroup A (le_refl (ℵ₀ : Cardinal.{u})) = hahnSumSubgroup Γ A := by
  ext g
  rw [mem_boundedRaynerSubgroup_iff, mem_hahnSumSubgroup_iff, Cardinal.lt_aleph0_iff_set_finite]

/-- Special case `κ = ℵ₀` of `cor:k-bdd-have-canonical-lifting`: `hahnSumSubgroup Γ A` has the
canonical skeleton lifting property. -/
theorem hasCanonicalSkeletonLiftingProperty_hahnSumSubgroup {Γ : Type u} [LinearOrder Γ]
    (A : Γ → Type v) [∀ γ, AddCommGroup (A γ)] :
    HasCanonicalSkeletonLiftingProperty (hahnSumSubgroup Γ A) := by
  rw [← boundedRaynerSubgroup_aleph0_eq_hahnSumSubgroup A]
  exact cor_k_bdd_have_canonical_lifting A Cardinal.isRegular_aleph0

/-- Under nontrivial components, `hahnSumSubgroup Γ A` has the skeleton lifting property via
`canonicalSkeletonSection`. -/
theorem hasSkeletonLiftingProperty_hahnSumSubgroup {Γ : Type u} [LinearOrder Γ]
    (A : Γ → Type v) [∀ γ, AddCommGroup (A γ)] [∀ γ, Nontrivial (A γ)] :
    HasSkeletonLiftingProperty (isHahnGroup_hahnSumSubgroup (Γ := Γ) (A := A)) :=
  (hasSkeletonLiftingProperty_iff _).mpr
    ⟨canonicalSkeletonSection isHahnGroup_hahnSumSubgroup
      (hasCanonicalSkeletonLiftingProperty_hahnSumSubgroup A),
      isSkeletonSection_canonicalSkeletonSection _ _⟩

private noncomputable def supportToHahnProduct {Γ : Type*} {A : Γ → Type*}
    [PartialOrder Γ] [∀ γ, AddCommGroup (A γ)] (g : HahnProduct Γ A) :
    g.support ↪ HahnProduct Γ A where
  toFun γ := single γ.1 (g γ.1)
  inj' γ₁ γ₂ h := by
    have hne : g γ₁.1 ≠ 0 := (mem_support g γ₁.1).mp γ₁.2
    by_contra hne_idx
    have hcoe : γ₁.1 ≠ γ₂.1 := fun hcoe ↦ hne_idx (Subtype.ext hcoe)
    have h1 : single γ₁.1 (g γ₁.1) γ₁.1 = single γ₂.1 (g γ₂.1) γ₁.1 :=
      DFunLike.congr_fun h γ₁.1
    rw [single_apply_same, single_apply_of_ne hcoe] at h1
    exact hne h1

/-- The support of any element `g : HahnProduct Γ A` injects into `HahnProduct Γ A` via
`γ ↦ single γ (g γ)`, so `#g.support ≤ #(HahnProduct Γ A)` when `Γ` and `A γ` share universe `u`.
-/
theorem mk_support_le_mk_hahnProduct {Γ : Type u} [PartialOrder Γ] (A : Γ → Type u)
    [∀ γ, AddCommGroup (A γ)] (g : HahnProduct Γ A) :
    #g.support ≤ #(HahnProduct Γ A) :=
  Cardinal.mk_le_of_injective (supportToHahnProduct g).injective

/-- For `κ = Order.succ (max ℵ₀ #Γ)`, the `κ`-bounded Rayner subgroup equals the full Hahn
product `⊤` across arbitrary fiber universes. -/
theorem boundedRaynerSubgroup_succ_max_rank_eq_top {Γ : Type u} [LinearOrder Γ]
    (A : Γ → Type v) [∀ γ, AddCommGroup (A γ)] :
    boundedRaynerSubgroup A
      (Cardinal.isRegular_succ (le_max_left (ℵ₀ : Cardinal.{u}) #Γ)).aleph0_le = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_boundedRaynerSubgroup_iff]
  exact (Cardinal.mk_set_le g.support).trans_lt
    ((le_max_right ℵ₀ #Γ).trans_lt (Order.lt_succ _))

/-- Special case `⊤` of `cor:k-bdd-have-canonical-lifting` across arbitrary fiber universes via
`κ = Order.succ (max ℵ₀ #Γ)`. -/
theorem hasCanonicalSkeletonLiftingProperty_top_of_bounded {Γ : Type u} [LinearOrder Γ]
    (A : Γ → Type v) [∀ γ, AddCommGroup (A γ)] :
    HasCanonicalSkeletonLiftingProperty (⊤ : AddSubgroup (HahnProduct Γ A)) := by
  rw [← boundedRaynerSubgroup_succ_max_rank_eq_top A]
  exact cor_k_bdd_have_canonical_lifting A (Cardinal.isRegular_succ (le_max_left ℵ₀ #Γ))

/-- For same-universe fibers `A : Γ → Type u` and `κ = Order.succ (max ℵ₀ #(HahnProduct Γ A))`,
the `κ`-bounded Rayner subgroup equals `⊤` (L804). -/
theorem boundedRaynerSubgroup_succ_max_card_eq_top {Γ : Type u} [LinearOrder Γ]
    (A : Γ → Type u) [∀ γ, AddCommGroup (A γ)] :
    boundedRaynerSubgroup A
      (Cardinal.isRegular_succ
        (le_max_left (ℵ₀ : Cardinal.{u}) #(HahnProduct Γ A))).aleph0_le = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_boundedRaynerSubgroup_iff]
  exact (mk_support_le_mk_hahnProduct A g).trans_lt
    ((le_max_right ℵ₀ #(HahnProduct Γ A)).trans_lt (Order.lt_succ _))

/-- When `HahnProduct Γ A` is infinite and `A : Γ → Type u`, `κ = #(HahnProduct Γ A)⁺` is
already an infinite regular cardinal and `G_κ = ⊤` literally (L804). -/
theorem boundedRaynerSubgroup_succ_card_eq_top {Γ : Type u} [LinearOrder Γ]
    (A : Γ → Type u) [∀ γ, AddCommGroup (A γ)] [Infinite (HahnProduct Γ A)] :
    boundedRaynerSubgroup A
      (Cardinal.isRegular_succ (Cardinal.aleph0_le_mk (HahnProduct Γ A))).aleph0_le = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_boundedRaynerSubgroup_iff]
  exact (mk_support_le_mk_hahnProduct A g).trans_lt (Order.lt_succ _)

/-- Special case `κ = |G|⁺` of `cor:k-bdd-have-canonical-lifting` for same-universe fibers. -/
theorem hasCanonicalSkeletonLiftingProperty_top_via_succ_card {Γ : Type u} [LinearOrder Γ]
    (A : Γ → Type u) [∀ γ, AddCommGroup (A γ)] :
    HasCanonicalSkeletonLiftingProperty (⊤ : AddSubgroup (HahnProduct Γ A)) := by
  rw [← boundedRaynerSubgroup_succ_max_card_eq_top A]
  exact cor_k_bdd_have_canonical_lifting A
    (Cardinal.isRegular_succ (le_max_left ℵ₀ #(HahnProduct Γ A)))

/-- Under nontrivial components, the full Hahn product `⊤` has the skeleton lifting property via
`canonicalSkeletonLiftProduct`. -/
theorem hasSkeletonLiftingProperty_top {Γ : Type u} [LinearOrder Γ]
    (A : Γ → Type v) [∀ γ, AddCommGroup (A γ)] [∀ γ, Nontrivial (A γ)] :
    HasSkeletonLiftingProperty (isHahnGroup_top (Γ := Γ) (A := A)) :=
  (hasSkeletonLiftingProperty_iff _).mpr
    ⟨canonicalSkeletonLiftProduct Γ A, isSkeletonSection_canonicalSkeletonLiftProduct⟩

end KappaBoundedSubgroups

end Papers.arxiv_2302_06290
