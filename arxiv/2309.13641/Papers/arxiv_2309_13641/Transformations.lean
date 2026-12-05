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

public import Papers.arxiv_2309_13641.Hypergraph
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Hypergraph Transformations, Disjointness, and Commutativity

This module formalizes Section 3.1 (through `prop:DisTrans`) of Sean Trinity Vittadello,
*Transformations on hypergraph families* (`arXiv:2309.13641v1`), covering component-maximal sets,
partial and hypergraph transformations, disjointness, and commutativity on the coincidence set,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_13641.IsCompMaxSubset`, `IsCompMax`, `compMaxSubset`: component-maximal
  subsets and uniqueness/domain characterizations (`prop:CompMax`).
- `Papers.arxiv_2309_13641.PartialTransform`, `distSet`, `IsHypergraphTransform`,
  `HypergraphTransform`: partial and hypergraph transformations with basic properties
  (`prop:HTproperties`).
- `Papers.arxiv_2309_13641.DisjointTransforms`, `PartialTransform.compList`, `compPerm`,
  `coincidenceSet`: disjointness, permutation compositions, and commutativity (`lemma:DistHyper`,
  `prop:DisTransComm`, `cor:DisTransComm`, `prop:DisTrans`).

## Source correspondence

- `main.tex` (`arXiv:2309.13641v1`):
  - `\label{def:CompMax}`, `\label{prop:CompMax}`: `IsCompMaxSubset`, `IsCompMax`,
    `compMaxSubset`, `isCompMaxSubset_unique`, `compMaxSubset_singleton_of_null_notMem`,
    `compMaxSubset_pair_of_null_mem`, `compMaxSubset_null`,
    `compMaxSubset_eq_singleton_null_iff`, `compMaxSubset_eq_of_components_subset_iff`,
    `forall_not_components_subset_of_compMaxSubset_eq_empty`.
  - `\label{def:Ht}`, `\label{prop:HTproperties}`: `PartialTransform`, `distSet`,
    `IsHypergraphTransform`, `HypergraphTransform`, `HypergraphTransform.distSet_self`,
    `HypergraphTransform.apply_eq_self_iff_distSet_eq_empty`,
    `HypergraphTransform.dist_eq_empty_iff`.
  - `\label{def:DisTrans}`, `\label{prop:DisTrans}`: `DisjointTransforms`,
    `PartialTransform.compList`, `compPerm`, `coincidenceSet`,
    `HypergraphTransform.dist_eq_of_disjoint_replace`, `coincidenceSet_pair_eq_inter_dom`,
    `coincidenceSet_eq_iInter_dom_of_pairwise_disjoint`,
    `directSum_decomp_of_pairwise_disjoint`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2309_13641

/-! ### Component-Maximal Sets of Hypergraphs -/

section CompMax

variable {V M : Type*} {loops : Bool}

/-- `D` is an `S`-maximal subset for `X` if `D ⊆ S` is pairwise component disjoint, contains
`FinHypergraph.null` when `FinHypergraph.null ∈ S`, has components inside `X.components`, and
covers the components of every `T ∈ S` with `T.components ⊆ X.components`. -/
def IsCompMaxSubset (S : Set (FinHypergraph V M loops)) (X : FinHypergraph V M loops)
    (D : Finset (FinHypergraph V M loops)) : Prop :=
  (D : Set (FinHypergraph V M loops)) ⊆ S ∧
    (D : Set (FinHypergraph V M loops)).Pairwise FinHypergraph.CompDisjoint ∧
    (FinHypergraph.null ∈ S → FinHypergraph.null ∈ D) ∧
    (∀ T ∈ D, T.components ⊆ X.components) ∧
    (∀ T ∈ S, T.components ⊆ X.components → ∃ U ∈ D, T.components ⊆ U.components)

lemma isCompMaxSubset_def (S : Set (FinHypergraph V M loops)) (X : FinHypergraph V M loops)
    (D : Finset (FinHypergraph V M loops)) :
    IsCompMaxSubset S X D ↔
      (D : Set (FinHypergraph V M loops)) ⊆ S ∧
        (D : Set (FinHypergraph V M loops)).Pairwise FinHypergraph.CompDisjoint ∧
        (FinHypergraph.null ∈ S → FinHypergraph.null ∈ D) ∧
        (∀ T ∈ D, T.components ⊆ X.components) ∧
        (∀ T ∈ S, T.components ⊆ X.components → ∃ U ∈ D, T.components ⊆ U.components) := Iff.rfl

@[simp, grind =] theorem isCompMaxSubset_iff {S : Set (FinHypergraph V M loops)}
    {X : FinHypergraph V M loops} {D : Finset (FinHypergraph V M loops)} :
    IsCompMaxSubset S X D ↔
      (D : Set (FinHypergraph V M loops)) ⊆ S ∧
        (D : Set (FinHypergraph V M loops)).Pairwise FinHypergraph.CompDisjoint ∧
        (FinHypergraph.null ∈ S → FinHypergraph.null ∈ D) ∧
        (∀ T ∈ D, T.components ⊆ X.components) ∧
        (∀ T ∈ S, T.components ⊆ X.components → ∃ U ∈ D, T.components ⊆ U.components) := Iff.rfl

/-- `S` is *component maximal* in `𝔛` if `S ⊆ 𝔛` and every `X ∈ 𝔛` admits an `S`-maximal
subset. -/
def IsCompMax (S 𝔛 : Set (FinHypergraph V M loops)) : Prop :=
  S ⊆ 𝔛 ∧ ∀ X ∈ 𝔛, ∃ D : Finset (FinHypergraph V M loops), IsCompMaxSubset S X D

lemma isCompMax_def (S 𝔛 : Set (FinHypergraph V M loops)) :
    IsCompMax S 𝔛 ↔
      S ⊆ 𝔛 ∧ ∀ X ∈ 𝔛, ∃ D : Finset (FinHypergraph V M loops), IsCompMaxSubset S X D := Iff.rfl

@[simp, grind =] theorem isCompMax_iff {S 𝔛 : Set (FinHypergraph V M loops)} :
    IsCompMax S 𝔛 ↔
      S ⊆ 𝔛 ∧ ∀ X ∈ 𝔛, ∃ D : Finset (FinHypergraph V M loops), IsCompMaxSubset S X D := Iff.rfl

private lemma compMaxSubset_sub_aux {S : Set (FinHypergraph V M loops)}
    {P Q : FinHypergraph V M loops} {A B : Finset (FinHypergraph V M loops)}
    (hA : IsCompMaxSubset S P A) (hB : IsCompMaxSubset S Q B)
    (heq : ∀ T ∈ S \ {FinHypergraph.null},
      T.components ⊆ P.components ↔ T.components ⊆ Q.components) : A ⊆ B := by
  intro T hTA
  by_cases hT : T = FinHypergraph.null
  · subst hT; exact hB.2.2.1 (hA.1 (Finset.mem_coe.mpr hTA))
  · have hTS : T ∈ S := hA.1 (Finset.mem_coe.mpr hTA)
    obtain ⟨U, hUB, hTU⟩ := hB.2.2.2.2 T hTS ((heq T ⟨hTS, hT⟩).mp (hA.2.2.2.1 T hTA))
    have hTne : T.components.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, FinHypergraph.components_eq_empty_iff]; exact hT
    have hUne : U ≠ FinHypergraph.null := fun hU ↦ hT (by
      rwa [hU, FinHypergraph.null_components, Finset.subset_empty,
        FinHypergraph.components_eq_empty_iff] at hTU)
    have hUS : U ∈ S := hB.1 (Finset.mem_coe.mpr hUB)
    obtain ⟨T', hT'A, hUT'⟩ := hA.2.2.2.2 U hUS ((heq U ⟨hUS, hUne⟩).mpr (hB.2.2.2.1 U hUB))
    have hTT' : T = T' := by
      by_contra hne
      have hdisj := hA.2.1 (Finset.mem_coe.mpr hTA) (Finset.mem_coe.mpr hT'A) hne
      rw [FinHypergraph.compDisjoint_iff, Finset.disjoint_left] at hdisj
      obtain ⟨C, hCT⟩ := hTne; exact hdisj hCT (hUT' (hTU hCT))
    subst hTT'; exact (FinHypergraph.eq_of_components_eq (Finset.Subset.antisymm hTU hUT')) ▸ hUB

/-- Uniqueness of `S`-maximal subsets for a fixed `X`. -/
theorem isCompMaxSubset_unique {S : Set (FinHypergraph V M loops)}
    {X : FinHypergraph V M loops} {D D' : Finset (FinHypergraph V M loops)}
    (hD : IsCompMaxSubset S X D) (hD' : IsCompMaxSubset S X D') : D' = D :=
  Finset.Subset.antisymm (compMaxSubset_sub_aux hD' hD fun _ _ ↦ Iff.rfl)
    (compMaxSubset_sub_aux hD hD' fun _ _ ↦ Iff.rfl)

/-- Canonical choice of the unique `S`-maximal subset `D_X` for `X ∈ 𝔛` when `IsCompMax S 𝔛`. -/
noncomputable def compMaxSubset (S 𝔛 : Set (FinHypergraph V M loops))
    (X : FinHypergraph V M loops) (h : IsCompMax S 𝔛) (hX : X ∈ 𝔛) :
    Finset (FinHypergraph V M loops) := Classical.choose (h.2 X hX)

/-- Specification of `compMaxSubset`: it satisfies `IsCompMaxSubset S X`. -/
theorem compMaxSubset_spec {S 𝔛 : Set (FinHypergraph V M loops)}
    {X : FinHypergraph V M loops} (h : IsCompMax S 𝔛) (hX : X ∈ 𝔛) :
    IsCompMaxSubset S X (compMaxSubset S 𝔛 X h hX) := Classical.choose_spec (h.2 X hX)

/-- Any `S`-maximal subset for `X` equals `compMaxSubset S 𝔛 X h hX`. -/
theorem compMaxSubset_eq {S 𝔛 : Set (FinHypergraph V M loops)}
    {X : FinHypergraph V M loops} (h : IsCompMax S 𝔛) (hX : X ∈ 𝔛)
    {D : Finset (FinHypergraph V M loops)} (hD : IsCompMaxSubset S X D) :
    compMaxSubset S 𝔛 X h hX = D := isCompMaxSubset_unique hD (compMaxSubset_spec h hX)

/-- If `null ∉ S`, then `D_T = {T}` for every `T ∈ S`. -/
theorem compMaxSubset_singleton_of_null_notMem {S 𝔛 : Set (FinHypergraph V M loops)}
    (h0 : FinHypergraph.null ∉ S) (h : IsCompMax S 𝔛) {T : FinHypergraph V M loops}
    (hT : T ∈ S) : compMaxSubset S 𝔛 T h (h.1 hT) = {T} :=
  compMaxSubset_eq h (h.1 hT) ⟨by simpa [Set.singleton_subset_iff] using hT, by simp,
    fun hmem ↦ absurd hmem h0, fun U hU ↦ by rw [Finset.mem_singleton.mp hU],
    fun U _ hsub ↦ ⟨T, Finset.mem_singleton_self T, hsub⟩⟩

/-- If `null ∈ S`, then `D_T = {null, T}` for every `T ∈ S`. -/
theorem compMaxSubset_pair_of_null_mem [DecidableEq (FinHypergraph V M loops)]
    {S 𝔛 : Set (FinHypergraph V M loops)} (h0 : FinHypergraph.null ∈ S) (h : IsCompMax S 𝔛)
    {T : FinHypergraph V M loops} (hT : T ∈ S) :
    compMaxSubset S 𝔛 T h (h.1 hT) = {FinHypergraph.null, T} := by
  refine compMaxSubset_eq h (h.1 hT) ⟨?_, ?_, fun _ ↦ Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro U hU; rcases Finset.mem_insert.mp (Finset.mem_coe.mp hU) with rfl | hUT
    · exact h0
    · rw [Finset.mem_singleton.mp hUT]; exact hT
  · intro A hA B hB hne
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hA) with rfl | hAT
    · exact FinHypergraph.null_compDisjoint B
    · rcases Finset.mem_singleton.mp hAT with rfl
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hB) with rfl | hBT
      · exact FinHypergraph.compDisjoint_null A
      · rcases Finset.mem_singleton.mp hBT with rfl; exact absurd rfl hne
  · intro U hU; rcases Finset.mem_insert.mp hU with rfl | hUT
    · simp [FinHypergraph.null_components]
    · rw [Finset.mem_singleton.mp hUT]
  · intro U _ hsub; exact ⟨T, Finset.mem_insert_of_mem (Finset.mem_singleton_self T), hsub⟩

/-- If `null ∈ S`, then `D_null = {null}`. -/
theorem compMaxSubset_null {S 𝔛 : Set (FinHypergraph V M loops)}
    (h0 : FinHypergraph.null ∈ S) (h : IsCompMax S 𝔛) :
    compMaxSubset S 𝔛 FinHypergraph.null h (h.1 h0) = {FinHypergraph.null} := by
  classical
  simpa using compMaxSubset_pair_of_null_mem h0 h h0

/-- If `null ∈ S` and `X ∈ 𝔛`, then `D_X = {null}` iff no `T ∈ S \ {null}` has
`T.components ⊆ X.components`. -/
theorem compMaxSubset_eq_singleton_null_iff {S 𝔛 : Set (FinHypergraph V M loops)}
    (h0 : FinHypergraph.null ∈ S) (h : IsCompMax S 𝔛) {X : FinHypergraph V M loops}
    (hX : X ∈ 𝔛) :
    compMaxSubset S 𝔛 X h hX = {FinHypergraph.null} ↔
      ∀ T ∈ S \ {FinHypergraph.null}, ¬ T.components ⊆ X.components := by
  have hspec := compMaxSubset_spec h hX; constructor
  · intro hEq T ⟨hTS, hTne⟩ hsub
    obtain ⟨U, hUD, hTU⟩ := hspec.2.2.2.2 T hTS hsub
    rw [hEq, Finset.mem_singleton] at hUD; subst hUD
    rw [FinHypergraph.null_components, Finset.subset_empty,
      FinHypergraph.components_eq_empty_iff] at hTU
    exact hTne (Set.mem_singleton_iff.mpr hTU)
  · intro hno; ext T; rw [Finset.mem_singleton]
    refine ⟨fun hT ↦ ?_, fun hT ↦ hT ▸ hspec.2.2.1 h0⟩
    by_contra hne; exact hno T ⟨hspec.1 (Finset.mem_coe.mpr hT), hne⟩ (hspec.2.2.2.1 T hT)

/-- If for all `T ∈ S \ {null}`, `T.components ⊆ X.components ↔ T.components ⊆ Y.components`,
then `D_X = D_Y`. -/
theorem compMaxSubset_eq_of_components_subset_iff {S 𝔛 : Set (FinHypergraph V M loops)}
    (h : IsCompMax S 𝔛) {X Y : FinHypergraph V M loops} (hX : X ∈ 𝔛) (hY : Y ∈ 𝔛)
    (hequiv : ∀ T ∈ S \ {FinHypergraph.null},
      T.components ⊆ X.components ↔ T.components ⊆ Y.components) :
    compMaxSubset S 𝔛 X h hX = compMaxSubset S 𝔛 Y h hY :=
  Finset.Subset.antisymm
    (compMaxSubset_sub_aux (compMaxSubset_spec h hX) (compMaxSubset_spec h hY) hequiv)
    (compMaxSubset_sub_aux (compMaxSubset_spec h hY) (compMaxSubset_spec h hX)
      fun T hT ↦ (hequiv T hT).symm)

/-- If `D_X = ∅`, then no `T ∈ S` has `T.components ⊆ X.components` (generalizing `prop:CompMax`
Part (6), where `null ∉ S` is automatic from `D_X = ∅`). -/
theorem forall_not_components_subset_of_compMaxSubset_eq_empty
    {S 𝔛 : Set (FinHypergraph V M loops)}
    (h : IsCompMax S 𝔛) {X : FinHypergraph V M loops} (hX : X ∈ 𝔛)
    (hempty : compMaxSubset S 𝔛 X h hX = ∅) : ∀ T ∈ S, ¬ T.components ⊆ X.components := by
  intro T hT hsub
  obtain ⟨U, hU, _⟩ := (compMaxSubset_spec h hX).2.2.2.2 T hT hsub
  rw [hempty] at hU; exact Finset.notMem_empty U hU

end CompMax

/-! ### Partial Transformations and Hypergraph Transformations -/

section HypergraphTransformDef

variable {V M : Type*} {loops : Bool}

/-- A *partial transformation* `π : dom → FinHypergraph V M loops` on a family `dom`. -/
structure PartialTransform (V M : Type*) (loops : Bool) where
  /-- Domain `Dom(π) ⊆ 𝔛` of the partial transformation. -/
  dom : Set (FinHypergraph V M loops)
  /-- Underlying map `Dom(π) → 𝔛`. -/
  toFun : dom → FinHypergraph V M loops

namespace PartialTransform

/-- Apply a partial transformation `π` to `X ∈ π.dom`. -/
def apply (π : PartialTransform V M loops) (X : FinHypergraph V M loops)
    (hX : X ∈ π.dom) : FinHypergraph V M loops := π.toFun ⟨X, hX⟩

lemma apply_def (π : PartialTransform V M loops) (X : FinHypergraph V M loops)
    (hX : X ∈ π.dom) : π.apply X hX = π.toFun ⟨X, hX⟩ := rfl

@[ext] theorem ext {π₁ π₂ : PartialTransform V M loops} (hdom : π₁.dom = π₂.dom)
    (hfun : ∀ X (h₁ : X ∈ π₁.dom) (h₂ : X ∈ π₂.dom), π₁.apply X h₁ = π₂.apply X h₂) :
    π₁ = π₂ := by
  rcases π₁ with ⟨d₁, f₁⟩; rcases π₂ with ⟨d₂, f₂⟩
  dsimp only at hdom hfun; subst hdom; congr 1; funext ⟨X, hX⟩; exact hfun X hX hX

/-- Image of a set `A` under a partial transformation `π` (restricted to `A ∩ π.dom`). -/
def imageOn (π : PartialTransform V M loops) (A : Set (FinHypergraph V M loops)) :
    Set (FinHypergraph V M loops) := { Y | ∃ X ∈ A, ∃ hX : X ∈ π.dom, π.apply X hX = Y }

lemma imageOn_def (π : PartialTransform V M loops) (A : Set (FinHypergraph V M loops)) :
    π.imageOn A = { Y | ∃ X ∈ A, ∃ hX : X ∈ π.dom, π.apply X hX = Y } := rfl

@[simp, grind =] theorem mem_imageOn_iff {π : PartialTransform V M loops}
    {A : Set (FinHypergraph V M loops)} {Y : FinHypergraph V M loops} :
    Y ∈ π.imageOn A ↔ ∃ X ∈ A, ∃ hX : X ∈ π.dom, π.apply X hX = Y := Iff.rfl

/-- Full image `Im(π)` of a partial transformation `π`. -/
def image (π : PartialTransform V M loops) : Set (FinHypergraph V M loops) := π.imageOn π.dom

lemma image_def (π : PartialTransform V M loops) : π.image = π.imageOn π.dom := rfl

@[simp, grind =] theorem mem_image_iff {π : PartialTransform V M loops}
    {Y : FinHypergraph V M loops} : Y ∈ π.image ↔ ∃ X, ∃ hX : X ∈ π.dom, π.apply X hX = Y :=
  ⟨fun ⟨X, _, hX, heq⟩ ↦ ⟨X, hX, heq⟩, fun ⟨X, hX, heq⟩ ↦ ⟨X, hX, hX, heq⟩⟩

/-- Image of a finite set `ℱ` under `π` as a `Finset`. -/
noncomputable def imageFinset (π : PartialTransform V M loops)
    (ℱ : Finset (FinHypergraph V M loops)) : Finset (FinHypergraph V M loops) :=
  @Finset.biUnion _ _ (Classical.decEq _) ℱ fun S ↦
    @dite _ (S ∈ π.dom) (Classical.dec _) (fun hS ↦ {π.apply S hS}) (fun _ ↦ ∅)

@[simp, grind =] theorem mem_imageFinset_iff {π : PartialTransform V M loops}
    {ℱ : Finset (FinHypergraph V M loops)} {Y : FinHypergraph V M loops} :
    Y ∈ π.imageFinset ℱ ↔ ∃ S ∈ ℱ, ∃ hS : S ∈ π.dom, π.apply S hS = Y := by
  classical
  dsimp [imageFinset]
  rw [Subsingleton.elim (Classical.decEq (FinHypergraph V M loops)) inferInstance,
    Finset.mem_biUnion]
  constructor
  · rintro ⟨S, hSℱ, hY⟩
    rw [Subsingleton.elim (Classical.dec (S ∈ π.dom)) inferInstance] at hY
    split_ifs at hY with hS
    · exact ⟨S, hSℱ, hS, (Finset.mem_singleton.mp hY).symm⟩
    · exact False.elim (Finset.notMem_empty _ hY)
  · rintro ⟨S, hSℱ, hS, rfl⟩; refine ⟨S, hSℱ, ?_⟩
    rw [Subsingleton.elim (Classical.dec (S ∈ π.dom)) inferInstance]
    split_ifs; exact Finset.mem_singleton_self _

@[simp] theorem imageFinset_empty (π : PartialTransform V M loops) :
    π.imageFinset ∅ = ∅ := by ext Y; simp

theorem imageFinset_singleton {π : PartialTransform V M loops} {S : FinHypergraph V M loops}
    (hS : S ∈ π.dom) : π.imageFinset {S} = {π.apply S hS} := by
  ext Y; simp only [mem_imageFinset_iff, Finset.mem_singleton]
  exact ⟨fun ⟨U, hUS, _, heq⟩ ↦ by subst hUS; exact heq.symm, fun h ↦ ⟨S, rfl, hS, h.symm⟩⟩

theorem imageFinset_mono {π : PartialTransform V M loops}
    {ℱ₁ ℱ₂ : Finset (FinHypergraph V M loops)} (hsub : ℱ₁ ⊆ ℱ₂) :
    π.imageFinset ℱ₁ ⊆ π.imageFinset ℱ₂ := fun _ hY ↦
  let ⟨S, hS, hdom, heq⟩ := mem_imageFinset_iff.mp hY
  mem_imageFinset_iff.mpr ⟨S, hsub hS, hdom, heq⟩

private lemma imageFinset_eq_attach_image [DecidableEq (FinHypergraph V M loops)]
    {π : PartialTransform V M loops} {ℱ : Finset (FinHypergraph V M loops)}
    (hdom : (ℱ : Set _) ⊆ π.dom) :
    π.imageFinset ℱ =
      ℱ.attach.image (fun x ↦ π.apply x.1 (hdom (Finset.mem_coe.mpr x.2))) := by
  ext Y; simp only [mem_imageFinset_iff, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists]
  exact ⟨fun ⟨S, hSℱ, _, heq⟩ ↦ ⟨S, hSℱ, heq⟩,
    fun ⟨S, hSℱ, heq⟩ ↦ ⟨S, hSℱ, hdom (Finset.mem_coe.mpr hSℱ), heq⟩⟩

theorem injOn_of_card_imageFinset_eq {π : PartialTransform V M loops}
    {ℱ : Finset (FinHypergraph V M loops)} (hdom : (ℱ : Set _) ⊆ π.dom)
    (hcard : (π.imageFinset ℱ).card = ℱ.card) :
    ∀ S₁ ∈ ℱ, ∀ S₂ ∈ ℱ, ∀ (h₁ : S₁ ∈ π.dom) (h₂ : S₂ ∈ π.dom),
      π.apply S₁ h₁ = π.apply S₂ h₂ → S₁ = S₂ := by
  classical
  rw [imageFinset_eq_attach_image hdom, ← Finset.card_attach (s := ℱ)] at hcard
  have hinj := Finset.injOn_of_card_image_eq hcard; intro S₁ h₁ S₂ h₂ _ _ heq
  exact congrArg Subtype.val
    (hinj (Finset.mem_attach ℱ ⟨S₁, h₁⟩) (Finset.mem_attach ℱ ⟨S₂, h₂⟩) heq)

theorem card_imageFinset_eq_of_injOn {π : PartialTransform V M loops}
    {ℱ : Finset (FinHypergraph V M loops)} (hdom : (ℱ : Set _) ⊆ π.dom)
    (hinj : ∀ S₁ ∈ ℱ, ∀ S₂ ∈ ℱ, ∀ (h₁ : S₁ ∈ π.dom) (h₂ : S₂ ∈ π.dom),
      π.apply S₁ h₁ = π.apply S₂ h₂ → S₁ = S₂) : (π.imageFinset ℱ).card = ℱ.card := by
  classical
  rw [imageFinset_eq_attach_image hdom, Finset.card_image_of_injOn, Finset.card_attach]
  rintro ⟨S₁, h₁⟩ _ ⟨S₂, h₂⟩ _ heq
  exact Subtype.ext (hinj S₁ h₁ S₂ h₂ (hdom (Finset.mem_coe.mpr h₁))
    (hdom (Finset.mem_coe.mpr h₂)) heq)

/-- Composition `π₂ ∘ π₁` of two partial transformations on `π₁⁻¹(Im(π₁) ∩ Dom(π₂))`. -/
def comp (π₂ π₁ : PartialTransform V M loops) : PartialTransform V M loops where
  dom := { X | ∃ h₁ : X ∈ π₁.dom, π₁.apply X h₁ ∈ π₂.dom }
  toFun X := π₂.apply (π₁.apply X.1 X.2.1) X.2.2

@[simp, grind =] theorem mem_comp_dom_iff {π₂ π₁ : PartialTransform V M loops}
    {X : FinHypergraph V M loops} :
    X ∈ (π₂.comp π₁).dom ↔ ∃ h₁ : X ∈ π₁.dom, π₁.apply X h₁ ∈ π₂.dom := Iff.rfl

@[simp, grind =] theorem comp_apply {π₂ π₁ : PartialTransform V M loops}
    {X : FinHypergraph V M loops} (hX : X ∈ (π₂.comp π₁).dom) :
    (π₂.comp π₁).apply X hX = π₂.apply (π₁.apply X hX.1) hX.2 := rfl

theorem comp_assoc (π₃ π₂ π₁ : PartialTransform V M loops) :
    (π₃.comp π₂).comp π₁ = π₃.comp (π₂.comp π₁) := by
  refine PartialTransform.ext ?_ (fun _ _ _ ↦ rfl); ext X; simp only [mem_comp_dom_iff]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨⟨h₁, h₂⟩, h₃⟩, fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Identity partial transformation restricted to a family `𝔛`. -/
def idTransform (𝔛 : Set (FinHypergraph V M loops)) : PartialTransform V M loops where
  dom := 𝔛; toFun X := X.1

@[simp] theorem idTransform_dom (𝔛 : Set (FinHypergraph V M loops)) :
    (idTransform 𝔛).dom = 𝔛 := rfl

@[simp] theorem idTransform_apply (𝔛 : Set (FinHypergraph V M loops))
    {X : FinHypergraph V M loops} (hX : X ∈ (idTransform 𝔛).dom) :
    (idTransform 𝔛).apply X hX = X := rfl

@[simp] theorem comp_idTransform_univ (π : PartialTransform V M loops) :
    π.comp (idTransform Set.univ) = π :=
  PartialTransform.ext (Set.ext fun X ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Set.mem_univ X, h⟩⟩)
    fun _ _ _ ↦ rfl

@[simp] theorem idTransform_univ_comp (π : PartialTransform V M loops) :
    (idTransform Set.univ).comp π = π :=
  PartialTransform.ext (Set.ext fun X ↦ by simp) fun _ _ _ ↦ rfl

end PartialTransform

/-- The *distinguished subset* `𝒮_X := { S ∈ D_X | V(π(S)) ∩ V(X ⊖ S) = ∅ }` for `X`. -/
noncomputable def distSet (π : PartialTransform V M loops)
    (D_X : Finset (FinHypergraph V M loops)) (X : FinHypergraph V M loops) :
    Finset (FinHypergraph V M loops) :=
  @Finset.filter _ (fun S ↦
      ∃ hS : S ∈ π.dom, (π.apply S hS).VertDisjoint (X.directDiff S))
    (Classical.decPred _) D_X

@[simp, grind =] theorem mem_distSet_iff {π : PartialTransform V M loops}
    {D_X : Finset (FinHypergraph V M loops)} {X S : FinHypergraph V M loops} :
    S ∈ distSet π D_X X ↔
      S ∈ D_X ∧ ∃ hS : S ∈ π.dom, (π.apply S hS).VertDisjoint (X.directDiff S) := by
  classical
  dsimp [distSet]
  rw [Subsingleton.elim (Classical.decPred _) inferInstance, Finset.mem_filter]

theorem distSet_subset {π : PartialTransform V M loops}
    {D_X : Finset (FinHypergraph V M loops)} {X : FinHypergraph V M loops} :
    distSet π D_X X ⊆ D_X := fun _ hS ↦ (mem_distSet_iff.mp hS).1

/-- A partial transformation `π` and distinguished collection `S` form a *hypergraph
transformation* if `S ⊆ π.dom`, nonredundancy holds on `S`, `S` is component maximal in `π.dom`,
and `π` preserves the direct-sum decomposition on `S_X` for every `X ∈ π.dom`. -/
def IsHypergraphTransform (π : PartialTransform V M loops)
    (S : Set (FinHypergraph V M loops)) : Prop :=
  ∃ hsub : S ⊆ π.dom,
    ((∀ U (hU : U ∈ S), U.CompDisjoint (π.apply U (hsub hU))) ∧
      (∀ h0 : FinHypergraph.null ∈ S, π.apply FinHypergraph.null (hsub h0) ≠ FinHypergraph.null)) ∧
    ∃ hmax : IsCompMax S π.dom,
      ∀ X (hX : X ∈ π.dom),
        let S_X := distSet π (compMaxSubset S π.dom X hmax hX) X
        let resid := X.directDiff (FinHypergraph.directSum S_X)
        (π.imageFinset S_X : Set (FinHypergraph V M loops)).Pairwise FinHypergraph.VertDisjoint ∧
          (π.imageFinset S_X).card = S_X.card ∧
          π.apply X hX = resid.oplus (FinHypergraph.directSum (π.imageFinset S_X))

/-- A *hypergraph transformation* `𝒯 = (𝔛, π, 𝒮)` on `FinHypergraph V M loops`. -/
@[ext] structure HypergraphTransform (V M : Type*) (loops : Bool) where
  /-- The underlying partial transformation `π : 𝔛 → 𝔛_univ`. -/
  partialMap : PartialTransform V M loops
  /-- The collection `𝒮 ⊆ 𝔛` of distinguished hypergraphs. -/
  dist : Set (FinHypergraph V M loops)
  /-- Proof that `(partialMap, dist)` satisfies the hypergraph-transformation axioms. -/
  isHT : IsHypergraphTransform partialMap dist

namespace HypergraphTransform

/-- Domain `𝔛 := Dom(π)` of a hypergraph transformation `T`. -/
def dom (T : HypergraphTransform V M loops) : Set (FinHypergraph V M loops) := T.partialMap.dom

lemma dom_def (T : HypergraphTransform V M loops) : T.dom = T.partialMap.dom := rfl

/-- Apply `T` to `X ∈ T.dom`. -/
def apply (T : HypergraphTransform V M loops) (X : FinHypergraph V M loops)
    (hX : X ∈ T.dom) : FinHypergraph V M loops := T.partialMap.apply X hX

lemma apply_def (T : HypergraphTransform V M loops) (X : FinHypergraph V M loops)
    (hX : X ∈ T.dom) : T.apply X hX = T.partialMap.apply X hX := rfl

theorem dist_subset_dom (T : HypergraphTransform V M loops) : T.dist ⊆ T.dom := T.isHT.1

theorem compDisjoint_apply_of_mem_dist (T : HypergraphTransform V M loops)
    {S : FinHypergraph V M loops} (hS : S ∈ T.dist) :
    S.CompDisjoint (T.apply S (T.dist_subset_dom hS)) := T.isHT.2.1.1 S hS

theorem apply_null_ne_null (T : HypergraphTransform V M loops)
    (h0 : FinHypergraph.null ∈ T.dist) :
    T.apply FinHypergraph.null (T.dist_subset_dom h0) ≠ FinHypergraph.null := T.isHT.2.1.2 h0

theorem isCompMax (T : HypergraphTransform V M loops) : IsCompMax T.dist T.dom := T.isHT.2.2.1

/-- The unique `T.dist`-maximal subset `D_X` for `X ∈ T.dom`. -/
noncomputable def D (T : HypergraphTransform V M loops) (X : FinHypergraph V M loops)
    (hX : X ∈ T.dom) : Finset (FinHypergraph V M loops) :=
  compMaxSubset T.dist T.dom X T.isCompMax hX

theorem D_spec (T : HypergraphTransform V M loops) {X : FinHypergraph V M loops}
    (hX : X ∈ T.dom) : IsCompMaxSubset T.dist X (T.D X hX) := compMaxSubset_spec T.isCompMax hX

theorem D_subset_dist (T : HypergraphTransform V M loops) {X : FinHypergraph V M loops}
    (hX : X ∈ T.dom) : (T.D X hX : Set (FinHypergraph V M loops)) ⊆ T.dist := (T.D_spec hX).1

theorem D_subset_dom (T : HypergraphTransform V M loops) {X : FinHypergraph V M loops}
    (hX : X ∈ T.dom) : (T.D X hX : Set (FinHypergraph V M loops)) ⊆ T.dom :=
  (T.D_subset_dist hX).trans T.dist_subset_dom

/-- The active distinguished subset `𝒮_X ⊆ D_X` for `X ∈ T.dom`. -/
noncomputable def S_X (T : HypergraphTransform V M loops) (X : FinHypergraph V M loops)
    (hX : X ∈ T.dom) : Finset (FinHypergraph V M loops) := distSet T.partialMap (T.D X hX) X

lemma S_X_def (T : HypergraphTransform V M loops) (X : FinHypergraph V M loops)
    (hX : X ∈ T.dom) : T.S_X X hX = distSet T.partialMap (T.D X hX) X := rfl

theorem S_X_subset_D (T : HypergraphTransform V M loops) {X : FinHypergraph V M loops}
    (hX : X ∈ T.dom) : T.S_X X hX ⊆ T.D X hX := distSet_subset

theorem S_X_subset_dist (T : HypergraphTransform V M loops) {X : FinHypergraph V M loops}
    (hX : X ∈ T.dom) : (T.S_X X hX : Set (FinHypergraph V M loops)) ⊆ T.dist :=
  (Finset.coe_subset.mpr (T.S_X_subset_D hX)).trans (T.D_subset_dist hX)

theorem S_X_subset_dom (T : HypergraphTransform V M loops) {X : FinHypergraph V M loops}
    (hX : X ∈ T.dom) : (T.S_X X hX : Set (FinHypergraph V M loops)) ⊆ T.dom :=
  (T.S_X_subset_dist hX).trans T.dist_subset_dom

theorem mem_S_X_iff (T : HypergraphTransform V M loops) {X : FinHypergraph V M loops}
    (hX : X ∈ T.dom) {S : FinHypergraph V M loops} :
    S ∈ T.S_X X hX ↔ S ∈ T.D X hX ∧
      ∃ hS : S ∈ T.dom, (T.apply S hS).VertDisjoint (X.directDiff S) := mem_distSet_iff

theorem S_X_pairwise_vertDisjoint (T : HypergraphTransform V M loops)
    {X : FinHypergraph V M loops} (hX : X ∈ T.dom) :
    (T.S_X X hX : Set (FinHypergraph V M loops)).Pairwise FinHypergraph.VertDisjoint := by
  intro S₁ h₁ S₂ h₂ hne
  have hD₁ := T.S_X_subset_D hX (Finset.mem_coe.mp h₁)
  have hD₂ := T.S_X_subset_D hX (Finset.mem_coe.mp h₂)
  exact ((T.D_spec hX).2.1 (Finset.mem_coe.mpr hD₁) (Finset.mem_coe.mpr hD₂)
    hne).vertDisjoint_of_components_subset
    ((T.D_spec hX).2.2.2.1 S₁ hD₁) ((T.D_spec hX).2.2.2.1 S₂ hD₂)

theorem directSum_S_X_components_subset (T : HypergraphTransform V M loops)
    {X : FinHypergraph V M loops} (hX : X ∈ T.dom) :
    (FinHypergraph.directSum (T.S_X X hX)).components ⊆ X.components := by
  intro C hC; rw [FinHypergraph.mem_components_directSum_iff (T.S_X_pairwise_vertDisjoint hX)] at hC
  rcases hC with ⟨S, hS, hCS⟩; exact (T.D_spec hX).2.2.2.1 S (T.S_X_subset_D hX hS) hCS

/-- Residual strong subhypergraph `X̄ := X ⊖ (⨁_{S ∈ 𝒮_X} S)` for `X ∈ T.dom`. -/
noncomputable def resid (T : HypergraphTransform V M loops) (X : FinHypergraph V M loops)
    (hX : X ∈ T.dom) : FinHypergraph V M loops :=
  X.directDiff (FinHypergraph.directSum (T.S_X X hX))

lemma resid_def (T : HypergraphTransform V M loops) (X : FinHypergraph V M loops)
    (hX : X ∈ T.dom) : T.resid X hX = X.directDiff (FinHypergraph.directSum (T.S_X X hX)) := rfl

theorem resid_isInducedSub (T : HypergraphTransform V M loops) {X : FinHypergraph V M loops}
    (hX : X ∈ T.dom) : (T.resid X hX).IsInducedSub X := by
  rw [FinHypergraph.isInducedSub_iff_forall]
  refine ⟨FinHypergraph.directDiff_isStrongSub _ _, fun e he hesub ↦ ?_⟩
  obtain ⟨u, hu⟩ := e.verts_nonempty; have huR := hesub hu
  rw [FinHypergraph.eq_directSum_components (T.resid X hX),
    FinHypergraph.mem_directSum_verts_iff] at huR
  rcases huR with ⟨C, hCR, huC⟩
  have hCX : C ∈ X.components := (FinHypergraph.mem_directDiff_components_iff.mp hCR).1
  have heC : e ∈ C.edges := by
    rw [FinHypergraph.eq_componentOf_of_isComponent (FinHypergraph.mem_components_iff.mp hCX) huC]
    exact FinHypergraph.mem_componentOf_edges_iff_exists.mpr
      ⟨he, u, hu, FinHypergraph.VertConnected.refl (X.edge_subset e he hu)⟩
  have heRes := (FinHypergraph.isStrongSub_directSum hCR).2 heC
  rwa [← FinHypergraph.eq_directSum_components (T.resid X hX)] at heRes

theorem oplus_directSum_S_X (T : HypergraphTransform V M loops) {X : FinHypergraph V M loops}
    (hX : X ∈ T.dom) : (T.resid X hX).oplus (FinHypergraph.directSum (T.S_X X hX)) = X :=
  FinHypergraph.directDiff_oplus_cancel_of_components_subset (T.directSum_S_X_components_subset hX)

theorem imageFinset_S_X_pairwise_vertDisjoint (T : HypergraphTransform V M loops)
    {X : FinHypergraph V M loops} (hX : X ∈ T.dom) :
    (T.partialMap.imageFinset (T.S_X X hX) : Set (FinHypergraph V M loops)).Pairwise
      FinHypergraph.VertDisjoint := (T.isHT.2.2.2 X hX).1

theorem card_imageFinset_S_X (T : HypergraphTransform V M loops)
    {X : FinHypergraph V M loops} (hX : X ∈ T.dom) :
    (T.partialMap.imageFinset (T.S_X X hX)).card = (T.S_X X hX).card := (T.isHT.2.2.2 X hX).2.1

theorem apply_eq_resid_oplus_directSum (T : HypergraphTransform V M loops)
    {X : FinHypergraph V M loops} (hX : X ∈ T.dom) :
    T.apply X hX =
      (T.resid X hX).oplus (FinHypergraph.directSum (T.partialMap.imageFinset (T.S_X X hX))) :=
  (T.isHT.2.2.2 X hX).2.2

theorem resid_vertDisjoint_directSum_S_X (T : HypergraphTransform V M loops)
    {X : FinHypergraph V M loops} (hX : X ∈ T.dom) :
    (T.resid X hX).VertDisjoint (FinHypergraph.directSum (T.S_X X hX)) :=
  FinHypergraph.directDiff_vertDisjoint_of_components_subset (T.directSum_S_X_components_subset hX)

theorem resid_vertDisjoint_directSum_image_S_X (T : HypergraphTransform V M loops)
    {X : FinHypergraph V M loops} (hX : X ∈ T.dom) :
    (T.resid X hX).VertDisjoint
      (FinHypergraph.directSum (T.partialMap.imageFinset (T.S_X X hX))) := by
  rw [FinHypergraph.vertDisjoint_directSum_right]; intro Y hY
  rcases PartialTransform.mem_imageFinset_iff.mp hY with ⟨S, hS, _, rfl⟩
  have hSdisj : (T.apply S _).VertDisjoint (X.directDiff S) := ((T.mem_S_X_iff hX).mp hS).2.2
  refine (hSdisj.mono_right (FinHypergraph.isStrongSub_of_components_subset fun C hC ↦ ?_)).symm
  rw [resid_def, FinHypergraph.mem_directDiff_components_iff] at hC
  exact FinHypergraph.mem_directDiff_components_iff.mpr ⟨hC.1, fun hCS ↦ hC.2
    ((FinHypergraph.mem_components_directSum_iff (T.S_X_pairwise_vertDisjoint hX)).mpr
      ⟨S, hS, hCS⟩)⟩

/-- For every `S ∈ T.dist`, the active distinguished subset `𝒮_S` is `{S}`. -/
theorem distSet_self (T : HypergraphTransform V M loops) {S : FinHypergraph V M loops}
    (hS : S ∈ T.dist) : T.S_X S (T.dist_subset_dom hS) = {S} := by
  classical
  have hSdom := T.dist_subset_dom hS
  have hmemS : S ∈ T.S_X S hSdom := by
    rw [T.mem_S_X_iff hSdom]; refine ⟨?_, hSdom, ?_⟩
    · by_cases h0 : FinHypergraph.null ∈ T.dist
      · rw [D, compMaxSubset_pair_of_null_mem h0 T.isCompMax hS]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self S)
      · rw [D, compMaxSubset_singleton_of_null_notMem h0 T.isCompMax hS]
        exact Finset.mem_singleton_self S
    · rw [FinHypergraph.directDiff_self]; exact FinHypergraph.vertDisjoint_null _
  by_cases h0 : FinHypergraph.null ∈ T.dist
  · have hD : T.D S hSdom = {FinHypergraph.null, S} :=
      compMaxSubset_pair_of_null_mem h0 T.isCompMax hS
    by_cases hSne : S = FinHypergraph.null
    · subst hSne; ext U; rw [Finset.mem_singleton]
      exact ⟨fun hU ↦ by have := T.S_X_subset_D hSdom hU; rw [hD] at this; simpa using this,
        fun hU ↦ hU ▸ hmemS⟩
    · have h0notMem : FinHypergraph.null ∉ T.S_X S hSdom := by
        intro h0mem
        have hSS : T.S_X S hSdom = {FinHypergraph.null, S} := by
          ext U; refine ⟨fun hU ↦ by have := T.S_X_subset_D hSdom hU; rwa [hD] at this, fun hU ↦ ?_⟩
          rcases Finset.mem_insert.mp hU with rfl | hUS
          · exact h0mem
          · rw [Finset.mem_singleton.mp hUS]; exact hmemS
        have hinj := PartialTransform.injOn_of_card_imageFinset_eq
          (T.S_X_subset_dom hSdom) (T.card_imageFinset_S_X hSdom)
        have hne_apply : T.apply FinHypergraph.null (T.dist_subset_dom h0) ≠ T.apply S hSdom :=
          fun heq ↦ hSne (hinj _ h0mem _ hmemS (T.dist_subset_dom h0) hSdom heq).symm
        have hdisj := T.imageFinset_S_X_pairwise_vertDisjoint hSdom
          (Finset.mem_coe.mpr (PartialTransform.mem_imageFinset_iff.mpr
            ⟨FinHypergraph.null, h0mem, T.dist_subset_dom h0, rfl⟩))
          (Finset.mem_coe.mpr (PartialTransform.mem_imageFinset_iff.mpr ⟨S, hmemS, hSdom, rfl⟩))
          hne_apply
        have hdecomp := T.apply_eq_resid_oplus_directSum hSdom
        have hres : T.resid S hSdom = FinHypergraph.null := by
          rw [resid_def, hSS, FinHypergraph.directSum_insert, FinHypergraph.directSum_singleton,
            FinHypergraph.null_union, FinHypergraph.directDiff_self]
        have himg_eq : T.partialMap.imageFinset (T.S_X S hSdom) =
            {T.apply FinHypergraph.null (T.dist_subset_dom h0), T.apply S hSdom} := by
          ext Y; simp only [PartialTransform.mem_imageFinset_iff, hSS, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun ⟨U, hU, _, hYU⟩ ↦ hU.elim (fun h ↦ Or.inl (h ▸ hYU.symm))
              (fun h ↦ Or.inr (h ▸ hYU.symm)),
            fun hY ↦ hY.elim (fun h ↦ ⟨_, Or.inl rfl, T.dist_subset_dom h0, h.symm⟩)
              (fun h ↦ ⟨_, Or.inr rfl, hSdom, h.symm⟩)⟩
        rw [hres, himg_eq, FinHypergraph.directSum_insert, FinHypergraph.directSum_singleton,
          FinHypergraph.oplus_eq_union, FinHypergraph.null_union] at hdecomp
        refine T.apply_null_ne_null h0 (FinHypergraph.null_iff.mpr
          (Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ Finset.disjoint_left.mp hdisj hv ?_))
        change v ∈ (T.apply S hSdom).verts
        rw [hdecomp, FinHypergraph.mem_union_verts_iff]
        exact Or.inl hv
      ext U; rw [Finset.mem_singleton]
      refine ⟨fun hU ↦ ?_, fun hU ↦ hU ▸ hmemS⟩
      have hUD := T.S_X_subset_D hSdom hU; rw [hD, Finset.mem_insert, Finset.mem_singleton] at hUD
      exact hUD.elim (fun h ↦ absurd (h ▸ hU) h0notMem) id
  · have hD : T.D S hSdom = {S} := compMaxSubset_singleton_of_null_notMem h0 T.isCompMax hS
    ext U; rw [Finset.mem_singleton]
    exact ⟨fun hU ↦ Finset.mem_singleton.mp (hD ▸ T.S_X_subset_D hSdom hU), fun hU ↦ hU ▸ hmemS⟩

/-- `T.apply X hX = X` if and only if `T.S_X X hX = ∅`. -/
theorem apply_eq_self_iff_distSet_eq_empty (T : HypergraphTransform V M loops)
    {X : FinHypergraph V M loops} (hX : X ∈ T.dom) : T.apply X hX = X ↔ T.S_X X hX = ∅ := by
  classical
  constructor
  · intro heq; by_contra hne; change T.S_X X hX ≠ ∅ at hne
    rw [← Finset.nonempty_iff_ne_empty] at hne
    by_cases hex : ∃ (U : FinHypergraph V M loops) (hU : U ∈ T.S_X X hX),
        T.apply U (T.S_X_subset_dom hX hU) ≠ FinHypergraph.null
    · rcases hex with ⟨U, hU, hUne⟩; have hUdom := T.S_X_subset_dom hX hU
      obtain ⟨C, hCU⟩ := show (T.apply U hUdom).components.Nonempty by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, FinHypergraph.components_eq_empty_iff]; exact hUne
      have hCinπX : C ∈ (T.apply X hX).components := by
        rw [T.apply_eq_resid_oplus_directSum hX, FinHypergraph.oplus_eq_union,
          FinHypergraph.mem_components_union_of_vertDisjoint
            (T.resid_vertDisjoint_directSum_image_S_X hX)]
        right; rw [FinHypergraph.mem_components_directSum_iff
          (T.imageFinset_S_X_pairwise_vertDisjoint hX)]
        exact ⟨T.apply U hUdom, PartialTransform.mem_imageFinset_iff.mpr ⟨U, hU, hUdom, rfl⟩, hCU⟩
      have hcomp := T.compDisjoint_apply_of_mem_dist (T.S_X_subset_dist hX hU)
      have hCdisj := (((T.mem_S_X_iff hX).mp hU).2.2).compDisjoint
      rw [FinHypergraph.compDisjoint_iff, Finset.disjoint_left] at hcomp hCdisj
      exact hCdisj hCU (FinHypergraph.mem_directDiff_components_iff.mpr
        ⟨heq ▸ hCinπX, fun hC ↦ hcomp hC hCU⟩)
    · push Not at hex
      have himg_eq : T.partialMap.imageFinset (T.S_X X hX) = {FinHypergraph.null} := by
        obtain ⟨U₀, hU₀⟩ := hne
        refine Finset.Subset.antisymm (fun Y hY ↦ ?_) (Finset.singleton_subset_iff.mpr
          (PartialTransform.mem_imageFinset_iff.mpr ⟨U₀, hU₀, T.S_X_subset_dom hX hU₀, hex U₀ hU₀⟩))
        rcases PartialTransform.mem_imageFinset_iff.mp hY with ⟨U, hU, _, rfl⟩
        exact Finset.mem_singleton.mpr (hex U hU)
      obtain ⟨U₀, hU₀eq⟩ := Finset.card_eq_one.mp (by
        rw [← T.card_imageFinset_S_X hX, himg_eq, Finset.card_singleton])
      have hU₀mem : U₀ ∈ T.S_X X hX := by rw [hU₀eq]; exact Finset.mem_singleton_self U₀
      have hU₀ne : U₀ ≠ FinHypergraph.null := fun h0 ↦
        T.apply_null_ne_null (h0 ▸ T.S_X_subset_dist hX hU₀mem) (h0 ▸ hex U₀ hU₀mem)
      obtain ⟨C, hCU₀⟩ := show U₀.components.Nonempty by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, FinHypergraph.components_eq_empty_iff]; exact hU₀ne
      have hCX : C ∈ X.components := (T.D_spec hX).2.2.2.1 U₀ (T.S_X_subset_D hX hU₀mem) hCU₀
      have hπXeq : T.apply X hX = X.directDiff U₀ := by
        rw [T.apply_eq_resid_oplus_directSum hX, resid_def, himg_eq, hU₀eq,
          FinHypergraph.directSum_singleton, FinHypergraph.directSum_singleton,
          FinHypergraph.oplus_eq_union, FinHypergraph.union_null]
      rw [hπXeq] at heq
      exact (FinHypergraph.mem_directDiff_components_iff.mp (heq.symm ▸ hCX)).2 hCU₀
  · intro hempty
    rw [T.apply_eq_resid_oplus_directSum hX, resid_def, hempty, FinHypergraph.directSum_empty,
      FinHypergraph.directDiff_null, PartialTransform.imageFinset_empty,
      FinHypergraph.directSum_empty, FinHypergraph.oplus_eq_union, FinHypergraph.union_null]

/-- `T.dist = ∅` if and only if `T` fixes every `X ∈ T.dom`. -/
theorem dist_eq_empty_iff (T : HypergraphTransform V M loops) :
    T.dist = ∅ ↔ ∀ X (hX : X ∈ T.dom), T.apply X hX = X := by
  constructor
  · intro h X hX; rw [T.apply_eq_self_iff_distSet_eq_empty hX, Finset.eq_empty_iff_forall_notMem]
    intro S hS; have hSdist := T.S_X_subset_dist hX hS; rw [h] at hSdist; exact hSdist
  · intro h; rw [Set.eq_empty_iff_forall_notMem]; intro S hS
    have hfix := h S (T.dist_subset_dom hS)
    rw [T.apply_eq_self_iff_distSet_eq_empty (T.dist_subset_dom hS), T.distSet_self hS] at hfix
    exact Finset.singleton_ne_empty S hfix

end HypergraphTransform

end HypergraphTransformDef

/-! ### Disjoint Hypergraph Transformations and Commutativity -/

section DisjointnessAndCommutativity

variable {V M : Type*} {loops : Bool}

/-- Two hypergraph transformations `T` and `T'` are *disjoint* if every hypergraph in
`T.dist ∪ π(T.dist)` is vertex disjoint from every hypergraph in `T'.dist ∪ π'(T'.dist)`. -/
def DisjointTransforms (T T' : HypergraphTransform V M loops) : Prop :=
  ∀ X ∈ T.dist ∪ T.partialMap.imageOn T.dist,
    ∀ Y ∈ T'.dist ∪ T'.partialMap.imageOn T'.dist, X.VertDisjoint Y

lemma disjointTransforms_def (T T' : HypergraphTransform V M loops) :
    DisjointTransforms T T' ↔
      ∀ X ∈ T.dist ∪ T.partialMap.imageOn T.dist,
        ∀ Y ∈ T'.dist ∪ T'.partialMap.imageOn T'.dist, X.VertDisjoint Y := Iff.rfl

@[simp, grind =] theorem disjointTransforms_iff {T T' : HypergraphTransform V M loops} :
    DisjointTransforms T T' ↔
      ∀ X ∈ T.dist ∪ T.partialMap.imageOn T.dist,
        ∀ Y ∈ T'.dist ∪ T'.partialMap.imageOn T'.dist, X.VertDisjoint Y := Iff.rfl

@[symm] theorem DisjointTransforms.symm {T T' : HypergraphTransform V M loops}
    (h : DisjointTransforms T T') : DisjointTransforms T' T := fun Y hY X hX ↦ (h X hX Y hY).symm

theorem DisjointTransforms.dist_vertDisjoint {T T' : HypergraphTransform V M loops}
    (h : DisjointTransforms T T') {S S' : FinHypergraph V M loops}
    (hS : S ∈ T.dist) (hS' : S' ∈ T'.dist) : S.VertDisjoint S' :=
  h S (Set.mem_union_left _ hS) S' (Set.mem_union_left _ hS')

theorem DisjointTransforms.dist_vertDisjoint_apply {T T' : HypergraphTransform V M loops}
    (h : DisjointTransforms T T') {S S' : FinHypergraph V M loops}
    (hS : S ∈ T.dist) (hS' : S' ∈ T'.dist) :
    S.VertDisjoint (T'.apply S' (T'.dist_subset_dom hS')) :=
  h S (Set.mem_union_left _ hS) _ (Set.mem_union_right _ ⟨S', hS', T'.dist_subset_dom hS', rfl⟩)

theorem DisjointTransforms.apply_vertDisjoint_dist {T T' : HypergraphTransform V M loops}
    (h : DisjointTransforms T T') {S S' : FinHypergraph V M loops}
    (hS : S ∈ T.dist) (hS' : S' ∈ T'.dist) :
    (T.apply S (T.dist_subset_dom hS)).VertDisjoint S' :=
  (h.symm.dist_vertDisjoint_apply hS' hS).symm

theorem DisjointTransforms.apply_vertDisjoint_apply {T T' : HypergraphTransform V M loops}
    (h : DisjointTransforms T T') {S S' : FinHypergraph V M loops}
    (hS : S ∈ T.dist) (hS' : S' ∈ T'.dist) :
    (T.apply S (T.dist_subset_dom hS)).VertDisjoint (T'.apply S' (T'.dist_subset_dom hS')) :=
  h _ (Set.mem_union_right _ ⟨S, hS, T.dist_subset_dom hS, rfl⟩)
    _ (Set.mem_union_right _ ⟨S', hS', T'.dist_subset_dom hS', rfl⟩)

namespace PartialTransform

/-- Sequential composition of `[π₀, ..., π_{k-1}]` applying `π₀` first and `π_{k-1}` last. -/
def compList : List (PartialTransform V M loops) → PartialTransform V M loops
  | [] => idTransform Set.univ
  | π :: πs => (compList πs).comp π

@[simp] theorem compList_nil :
    (compList ([] : List (PartialTransform V M loops))) = idTransform Set.univ := rfl

@[simp] theorem compList_cons (π : PartialTransform V M loops)
    (πs : List (PartialTransform V M loops)) : compList (π :: πs) = (compList πs).comp π := rfl

theorem compList_singleton (π : PartialTransform V M loops) : compList [π] = π := by
  simp [compList]

theorem compList_append (l₁ l₂ : List (PartialTransform V M loops)) :
    compList (l₁ ++ l₂) = (compList l₂).comp (compList l₁) := by
  induction l₁ with | nil => simp | cons a l₁ ih => simp [compList_cons, ih, comp_assoc]

end PartialTransform

/-- Composition of `(π i)` in the order determined by `σ : Equiv.Perm (Fin n)`. -/
def compPerm {n : ℕ} (π : Fin n → PartialTransform V M loops) (σ : Equiv.Perm (Fin n)) :
    PartialTransform V M loops := PartialTransform.compList (List.ofFn fun i ↦ π (σ i))

lemma compPerm_def {n : ℕ} (π : Fin n → PartialTransform V M loops) (σ : Equiv.Perm (Fin n)) :
    compPerm π σ = PartialTransform.compList (List.ofFn fun i ↦ π (σ i)) := rfl

/-- Ordered sequential composition `π_{n-1} ∘ ⋯ ∘ π_0`. -/
def compSeq {n : ℕ} (π : Fin n → PartialTransform V M loops) : PartialTransform V M loops :=
  compPerm π 1

lemma compSeq_def {n : ℕ} (π : Fin n → PartialTransform V M loops) : compSeq π = compPerm π 1 := rfl

theorem compPerm_pair_one (π₀ π₁ : PartialTransform V M loops) :
    compPerm ![π₀, π₁] 1 = π₁.comp π₀ := by simp [compPerm_def, List.ofFn_succ]

theorem compPerm_pair_swap (π₀ π₁ : PartialTransform V M loops) :
    compPerm ![π₀, π₁] (Equiv.swap 0 1) = π₀.comp π₁ := by simp [compPerm_def, List.ofFn_succ]

theorem compSeq_succ {n : ℕ} (π : Fin (n + 1) → PartialTransform V M loops) :
    compSeq π = (π (Fin.last n)).comp (compSeq fun i : Fin n ↦ π i.castSucc) := by
  simp only [compSeq_def, compPerm_def, Equiv.Perm.coe_one, id_eq, List.ofFn_succ',
    List.concat_eq_append]
  rw [PartialTransform.compList_append, PartialTransform.compList_singleton]

/-- The *coincidence set* `Coin((◯_{i ∈ σ} π_i)_{σ ∈ S_n})`: the largest subset of the common
domain on which all permutation compositions of `π` agree. -/
def coincidenceSet {n : ℕ} (π : Fin n → PartialTransform V M loops) :
    Set (FinHypergraph V M loops) :=
  { X | ∃ hX : X ∈ ⋂ σ : Equiv.Perm (Fin n), (compPerm π σ).dom,
      ∀ σ σ' : Equiv.Perm (Fin n),
        (compPerm π σ).apply X (Set.mem_iInter.mp hX σ) =
          (compPerm π σ').apply X (Set.mem_iInter.mp hX σ') }

theorem coincidenceSet_subset_iInter_dom {n : ℕ} (π : Fin n → PartialTransform V M loops) :
    coincidenceSet π ⊆ ⋂ σ : Equiv.Perm (Fin n), (compPerm π σ).dom := fun _ hX ↦ hX.1

theorem subset_coincidenceSet_iff {n : ℕ} {π : Fin n → PartialTransform V M loops}
    {A : Set (FinHypergraph V M loops)} :
    A ⊆ coincidenceSet π ↔
      ∃ hA : A ⊆ ⋂ σ : Equiv.Perm (Fin n), (compPerm π σ).dom,
        ∀ X (hX : X ∈ A) (σ σ' : Equiv.Perm (Fin n)),
          (compPerm π σ).apply X (Set.mem_iInter.mp (hA hX) σ) =
            (compPerm π σ').apply X (Set.mem_iInter.mp (hA hX) σ') :=
  ⟨fun h ↦ ⟨h.trans (coincidenceSet_subset_iInter_dom π), fun _ hX σ σ' ↦ (h hX).2 σ σ'⟩,
    fun ⟨hA, heq⟩ X hX ↦ ⟨hA hX, fun σ σ' ↦ heq X hX σ σ'⟩⟩

theorem mem_dom_of_mem_iInter_compPerm_dom {n : ℕ}
    {π : Fin n → PartialTransform V M loops} {X : FinHypergraph V M loops}
    (hX : X ∈ ⋂ σ : Equiv.Perm (Fin n), (compPerm π σ).dom) (i : Fin n) : X ∈ (π i).dom := by
  have hi := i.pos; obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩; subst hk
  have hmem := Set.mem_iInter.mp hX (Equiv.swap 0 i)
  rw [compPerm_def, List.ofFn_succ] at hmem; simpa [PartialTransform.compList_cons] using hmem.1

/-- Stability of `D_X` and `𝒮_X` under replacing a disjoint part `X'` by a disjoint part `X''`
(`lemma:DistHyper`). -/
theorem HypergraphTransform.dist_eq_of_disjoint_replace (T : HypergraphTransform V M loops)
    {X X' X'' : FinHypergraph V M loops} (hX : X ∈ T.dom)
    (hX'sub : X'.components ⊆ X.components) (hX'' : X''.VertDisjoint (X.directDiff X'))
    (hY : (X.directDiff X').oplus X'' ∈ T.dom)
    (hcomp : ∀ S ∈ T.dist, S.CompDisjoint X' ∧ S.CompDisjoint X'')
    (hvert : ∀ (S : FinHypergraph V M loops) (hS : S ∈ T.dist),
      (T.apply S (T.dist_subset_dom hS)).VertDisjoint X' ∧
        (T.apply S (T.dist_subset_dom hS)).VertDisjoint X'') :
    T.D ((X.directDiff X').oplus X'') hY = T.D X hX ∧
      T.S_X ((X.directDiff X').oplus X'') hY = T.S_X X hX := by
  set Y := (X.directDiff X').oplus X''
  have hYcomp : ∀ C, C ∈ Y.components ↔
      (C ∈ X.components ∧ C ∉ X'.components) ∨ C ∈ X''.components := fun C ↦ by
    simp only [Y, FinHypergraph.oplus_eq_union,
      FinHypergraph.mem_components_union_of_vertDisjoint hX''.symm,
      FinHypergraph.mem_directDiff_components_iff]
  have hDeq : T.D Y hY = T.D X hX := compMaxSubset_eq_of_components_subset_iff T.isCompMax hY hX
    fun S ⟨hSdist, _⟩ ↦ by
      have hdisj' := (hcomp S hSdist).1; have hdisj'' := (hcomp S hSdist).2
      rw [FinHypergraph.compDisjoint_iff, Finset.disjoint_left] at hdisj' hdisj''
      exact ⟨fun hSY C hCS ↦ ((hYcomp C).mp (hSY hCS)).elim (·.1) fun h ↦ absurd h (hdisj'' hCS),
        fun hSX C hCS ↦ (hYcomp C).mpr (Or.inl ⟨hSX hCS, fun h ↦ hdisj' hCS h⟩)⟩
  refine ⟨hDeq, ?_⟩
  ext S; rw [T.mem_S_X_iff hY, T.mem_S_X_iff hX, hDeq]
  refine and_congr_right fun hSD ↦ exists_congr fun hSdom ↦ ?_
  have hSdist := T.D_subset_dist hX hSD; have hSX := (T.D_spec hX).2.2.2.1 S hSD
  have hdisjS' : Disjoint S.components X'.components := by
    rw [← FinHypergraph.compDisjoint_iff]; exact (hcomp S hSdist).1
  have hX''disjS : X''.VertDisjoint S := hX''.mono_right
    (FinHypergraph.isStrongSub_of_components_subset fun C hCS ↦
      FinHypergraph.mem_directDiff_components_iff.mpr
        ⟨hSX hCS, fun h ↦ Finset.disjoint_left.mp hdisjS' hCS h⟩)
  have hX'sub_diff : X'.components ⊆ (X.directDiff S).components := fun C hCX' ↦
    FinHypergraph.mem_directDiff_components_iff.mpr
      ⟨hX'sub hCX', fun h ↦ Finset.disjoint_left.mp hdisjS' h hCX'⟩
  have hYdiff : Y.directDiff S = ((X.directDiff S).directDiff X').oplus X'' := by
    rw [show Y = (X.directDiff X').oplus X'' from rfl,
      FinHypergraph.directSum_directDiff_comm hX'' hX''disjS, FinHypergraph.directDiff_comm]
  have hXdiff : X.directDiff S = ((X.directDiff S).directDiff X').oplus X' :=
    (FinHypergraph.directDiff_oplus_cancel_of_components_subset hX'sub_diff).symm
  rw [hYdiff]; conv_rhs => rw [hXdiff]
  rw [FinHypergraph.oplus_eq_union, FinHypergraph.oplus_eq_union,
    FinHypergraph.vertDisjoint_union_right, FinHypergraph.vertDisjoint_union_right]
  exact and_congr_right fun _ ↦ ⟨fun _ ↦ (hvert S hSdist).1, fun _ ↦ (hvert S hSdist).2⟩

private lemma indexedDirectSum_one {V M : Type*} {loops : Bool}
    (X : Fin 1 → FinHypergraph V M loops) : FinHypergraph.indexedDirectSum X = X 0 := by
  ext v <;> simp [Fin.exists_fin_one]

private lemma indexedDirectSum_succ {V M : Type*} {loops : Bool} {n : ℕ}
    (X : Fin (n + 1) → FinHypergraph V M loops) :
    FinHypergraph.indexedDirectSum X =
      (FinHypergraph.indexedDirectSum fun i : Fin n ↦ X i.castSucc).oplus (X (Fin.last n)) := by
  ext v
  · simp only [FinHypergraph.mem_indexedDirectSum_verts_iff, FinHypergraph.oplus_eq_union,
      FinHypergraph.mem_union_verts_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_,
      fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨j.castSucc, hj⟩) (fun hn ↦ ⟨Fin.last n, hn⟩)⟩
    cases i using Fin.lastCases with | last => exact Or.inr hi | cast j => exact Or.inl ⟨j, hi⟩
  · simp only [FinHypergraph.mem_indexedDirectSum_edges_iff, FinHypergraph.oplus_eq_union,
      FinHypergraph.mem_union_edges_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_,
      fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨j.castSucc, hj⟩) (fun hn ↦ ⟨Fin.last n, hn⟩)⟩
    cases i using Fin.lastCases with | last => exact Or.inr hi | cast j => exact Or.inl ⟨j, hi⟩

private lemma indexedDirectSum_vertDisjoint_right {V M : Type*} {loops : Bool} {k : ℕ}
    {Y : FinHypergraph V M loops} {X : Fin k → FinHypergraph V M loops} :
    Y.VertDisjoint (FinHypergraph.indexedDirectSum X) ↔ ∀ i, Y.VertDisjoint (X i) := by
  simp only [FinHypergraph.vertDisjoint_iff, Finset.disjoint_left,
    FinHypergraph.mem_indexedDirectSum_verts_iff]
  exact ⟨fun h i v hvY hvX ↦ h hvY ⟨i, hvX⟩, fun h v hvY ⟨i, hvX⟩ ↦ h i hvY hvX⟩

private lemma indexedDirectSum_vertDisjoint_left {V M : Type*} {loops : Bool} {k : ℕ}
    {X : Fin k → FinHypergraph V M loops} {Y : FinHypergraph V M loops} :
    (FinHypergraph.indexedDirectSum X).VertDisjoint Y ↔ ∀ i, (X i).VertDisjoint Y := by
  rw [FinHypergraph.vertDisjoint_comm, indexedDirectSum_vertDisjoint_right]
  exact forall_congr' fun _ ↦ FinHypergraph.vertDisjoint_comm

private lemma disjoint_indexed_replace_aux {V M : Type*} {loops : Bool} {k : ℕ}
    (T : HypergraphTransform V M loops) (T' : Fin k → HypergraphTransform V M loops)
    (hdisjT : ∀ i : Fin k, DisjointTransforms (T' i) T)
    (hpairT' : Pairwise fun i j ↦ DisjointTransforms (T' i) (T' j))
    {X : FinHypergraph V M loops} (hX : X ∈ T.dom) (hX' : ∀ i : Fin k, X ∈ (T' i).dom) :
    let X' := FinHypergraph.indexedDirectSum fun i ↦ FinHypergraph.directSum ((T' i).S_X X (hX' i))
    let X'' := FinHypergraph.indexedDirectSum fun i ↦
      FinHypergraph.directSum ((T' i).partialMap.imageFinset ((T' i).S_X X (hX' i)))
    X'.components ⊆ X.components ∧ X''.VertDisjoint (X.directDiff X') ∧
      (∀ (hY : (X.directDiff X').oplus X'' ∈ T.dom),
        T.S_X ((X.directDiff X').oplus X'') hY = T.S_X X hX) := by
  classical
  intro X' X''
  have hpairS : Pairwise fun i j ↦ (FinHypergraph.directSum ((T' i).S_X X (hX' i))).VertDisjoint
      (FinHypergraph.directSum ((T' j).S_X X (hX' j))) := fun i j hij ↦ by
    dsimp only
    rw [FinHypergraph.vertDisjoint_directSum_left]; intro S₁ hS₁
    rw [FinHypergraph.vertDisjoint_directSum_right]; intro S₂ hS₂
    exact (hpairT' hij).dist_vertDisjoint ((T' i).S_X_subset_dist _ hS₁)
      ((T' j).S_X_subset_dist _ hS₂)
  have hX'sub : X'.components ⊆ X.components := fun C hC ↦ by
    change C ∈ (FinHypergraph.indexedDirectSum _).components at hC
    rw [FinHypergraph.components_indexedDirectSum hpairS, Finset.mem_biUnion] at hC
    rcases hC with ⟨i, -, hCi⟩; exact (T' i).directSum_S_X_components_subset (hX' i) hCi
  have hX''disj : X''.VertDisjoint (X.directDiff X') := by
    change (FinHypergraph.indexedDirectSum _).VertDisjoint (X.directDiff X')
    rw [indexedDirectSum_vertDisjoint_left]; intro i
    rw [FinHypergraph.vertDisjoint_directSum_left]; intro Y hY
    rcases PartialTransform.mem_imageFinset_iff.mp hY with ⟨S, hS, _, rfl⟩
    refine ((T' i).mem_S_X_iff (hX' i) |>.mp hS).2.2.mono_right
      (FinHypergraph.isStrongSub_of_components_subset fun C hC ↦ ?_)
    rw [FinHypergraph.mem_directDiff_components_iff] at hC ⊢
    refine ⟨hC.1, fun hCS ↦ hC.2 ?_⟩
    change C ∈ (FinHypergraph.indexedDirectSum _).components
    rw [FinHypergraph.components_indexedDirectSum hpairS, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i,
      (FinHypergraph.mem_components_directSum_iff ((T' i).S_X_pairwise_vertDisjoint _)).mpr
        ⟨S, hS, hCS⟩⟩
  refine ⟨hX'sub, hX''disj, fun hY ↦ (T.dist_eq_of_disjoint_replace hX hX'sub hX''disj hY ?_ ?_).2⟩
  · intro S hS
    refine ⟨FinHypergraph.VertDisjoint.compDisjoint
        (indexedDirectSum_vertDisjoint_right.mpr fun i ↦
          FinHypergraph.vertDisjoint_directSum_right.mpr fun S' hS' ↦
            ((hdisjT i).dist_vertDisjoint ((T' i).S_X_subset_dist _ hS') hS).symm),
      FinHypergraph.VertDisjoint.compDisjoint (indexedDirectSum_vertDisjoint_right.mpr fun i ↦
        FinHypergraph.vertDisjoint_directSum_right.mpr fun Y' hY' ↦ by
          rcases PartialTransform.mem_imageFinset_iff.mp hY' with ⟨S', hS', _, rfl⟩
          exact ((hdisjT i).apply_vertDisjoint_dist ((T' i).S_X_subset_dist _ hS') hS).symm)⟩
  · intro S hS; refine ⟨indexedDirectSum_vertDisjoint_right.mpr fun i ↦
      FinHypergraph.vertDisjoint_directSum_right.mpr fun S' hS' ↦
        ((hdisjT i).dist_vertDisjoint_apply ((T' i).S_X_subset_dist _ hS') hS).symm,
      indexedDirectSum_vertDisjoint_right.mpr fun i ↦
        FinHypergraph.vertDisjoint_directSum_right.mpr fun Y' hY' ↦ by
          rcases PartialTransform.mem_imageFinset_iff.mp hY' with ⟨S', hS', _, rfl⟩
          exact ((hdisjT i).apply_vertDisjoint_apply ((T' i).S_X_subset_dist _ hS') hS).symm⟩

/-- Commutativity of two disjoint hypergraph transformations on their common composition domain. -/
theorem comp_apply_comm_of_disjoint {T T' : HypergraphTransform V M loops}
    (hdisj : DisjointTransforms T T') {X : FinHypergraph V M loops}
    (h₁ : X ∈ (T'.partialMap.comp T.partialMap).dom)
    (h₂ : X ∈ (T.partialMap.comp T'.partialMap).dom) :
    (T'.partialMap.comp T.partialMap).apply X h₁ =
      (T.partialMap.comp T'.partialMap).apply X h₂ := by
  have hXT : X ∈ T.dom := h₁.1; have hXT' : X ∈ T'.dom := h₂.1
  set A₁ := FinHypergraph.directSum (T.S_X X hXT)
  set A₂ := FinHypergraph.directSum (T'.S_X X hXT')
  set B₁ := FinHypergraph.directSum (T.partialMap.imageFinset (T.S_X X hXT))
  set B₂ := FinHypergraph.directSum (T'.partialMap.imageFinset (T'.S_X X hXT'))
  have hZ_eq : T.apply X hXT = (X.directDiff A₁).oplus B₁ :=
    T.apply_eq_resid_oplus_directSum hXT
  have hY_eq : T'.apply X hXT' = (X.directDiff A₂).oplus B₂ :=
    T'.apply_eq_resid_oplus_directSum hXT'
  have haux₁ := disjoint_indexed_replace_aux T' (fun _ : Fin 1 ↦ T) (fun _ ↦ hdisj)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) hXT' (fun _ ↦ hXT)
  have haux₂ := disjoint_indexed_replace_aux T (fun _ : Fin 1 ↦ T') (fun _ ↦ hdisj.symm)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) hXT (fun _ ↦ hXT')
  dsimp only at haux₁ haux₂; rw [indexedDirectSum_one, indexedDirectSum_one] at haux₁ haux₂
  have hSZ : T'.S_X (T.apply X hXT) h₁.2 = T'.S_X X hXT' := by
    simpa [hZ_eq] using haux₁.2.2 (hZ_eq ▸ h₁.2)
  have hSY : T.S_X (T'.apply X hXT') h₂.2 = T.S_X X hXT := by
    simpa [hY_eq] using haux₂.2.2 (hY_eq ▸ h₂.2)
  have hA₁B₂ : A₁.VertDisjoint B₂ := FinHypergraph.vertDisjoint_directSum_left.mpr fun S hS ↦
    FinHypergraph.vertDisjoint_directSum_right.mpr fun Y' hY' ↦ by
      rcases PartialTransform.mem_imageFinset_iff.mp hY' with ⟨S', hS', _, rfl⟩
      exact hdisj.dist_vertDisjoint_apply (T.S_X_subset_dist hXT hS) (T'.S_X_subset_dist hXT' hS')
  have hB₁A₂ : B₁.VertDisjoint A₂ := FinHypergraph.vertDisjoint_directSum_left.mpr fun Y hY ↦
    FinHypergraph.vertDisjoint_directSum_right.mpr fun S' hS' ↦ by
      rcases PartialTransform.mem_imageFinset_iff.mp hY with ⟨S, hS, _, rfl⟩
      exact hdisj.apply_vertDisjoint_dist (T.S_X_subset_dist hXT hS) (T'.S_X_subset_dist hXT' hS')
  have hZdom : T.apply X hXT ∈ T'.dom := h₁.2; have hYdom : T'.apply X hXT' ∈ T.dom := h₂.2
  have hres₁ : B₁.VertDisjoint (X.directDiff A₁) :=
    (T.resid_vertDisjoint_directSum_image_S_X hXT).symm
  have hres₂ : B₂.VertDisjoint (X.directDiff A₂) :=
    (T'.resid_vertDisjoint_directSum_image_S_X hXT').symm
  change T'.apply (T.apply X hXT) hZdom = T.apply (T'.apply X hXT') hYdom
  rw [T'.apply_eq_resid_oplus_directSum hZdom, HypergraphTransform.resid_def, hSZ, hZ_eq,
    T.apply_eq_resid_oplus_directSum hYdom, HypergraphTransform.resid_def, hSY, hY_eq]
  change (((X.directDiff A₁).oplus B₁).directDiff A₂).oplus B₂ =
    (((X.directDiff A₂).oplus B₂).directDiff A₁).oplus B₁
  rw [FinHypergraph.directSum_directDiff_comm hres₁ hB₁A₂,
    FinHypergraph.directSum_directDiff_comm hres₂ hA₁B₂.symm, FinHypergraph.directDiff_comm X A₁ A₂]
  simp only [FinHypergraph.oplus_eq_union, FinHypergraph.union_assoc]
  rw [FinHypergraph.union_comm B₁ B₂]

/-- For two disjoint hypergraph transformations `T` and `T'`, the coincidence set of
`(π' ∘ π, π ∘ π')` equals `Dom(π' ∘ π) ∩ Dom(π ∘ π')` (`prop:DisTransComm`). -/
theorem coincidenceSet_pair_eq_inter_dom {T T' : HypergraphTransform V M loops}
    (hdisj : DisjointTransforms T T') :
    coincidenceSet ![T.partialMap, T'.partialMap] =
      (T'.partialMap.comp T.partialMap).dom ∩ (T.partialMap.comp T'.partialMap).dom := by
  ext X; constructor
  · intro hX; have hi := Set.mem_iInter.mp (coincidenceSet_subset_iInter_dom _ hX)
    exact ⟨by simpa [compPerm_pair_one] using hi 1,
      by simpa [compPerm_pair_swap] using hi (Equiv.swap 0 1)⟩
  · rintro ⟨h₁, h₂⟩
    have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun ⟨k, hk⟩ ↦
      match k, hk with | 0, _ => Or.inl rfl | 1, _ => Or.inr rfl
    have h2perm : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by
      intro σ; rcases hfin2 (σ 0) with h0 | h0
      · left; refine Equiv.ext fun i ↦ ?_; rcases hfin2 i with rfl | rfl
        · exact h0
        · exact (hfin2 (σ 1)).resolve_left fun h1 ↦
            absurd (σ.injective (h1.trans h0.symm)) (by decide)
      · right; refine Equiv.ext fun i ↦ ?_; rcases hfin2 i with rfl | rfl
        · simpa using h0
        · exact (hfin2 (σ 1)).resolve_right fun h1 ↦
            absurd (σ.injective (h1.trans h0.symm)) (by decide)
    refine ⟨Set.mem_iInter.mpr fun σ ↦ (h2perm σ).elim
        (fun h ↦ by simpa [h, compPerm_pair_one] using h₁)
        (fun h ↦ by simpa [h, compPerm_pair_swap] using h₂),
      fun σ σ' ↦ ?_⟩
    rcases h2perm σ with rfl | rfl <;> rcases h2perm σ' with rfl | rfl
    · rfl
    · simpa [compPerm_pair_one, compPerm_pair_swap] using comp_apply_comm_of_disjoint hdisj h₁ h₂
    · simpa [compPerm_pair_one, compPerm_pair_swap] using
        (comp_apply_comm_of_disjoint hdisj h₁ h₂).symm
    · rfl

private def adjSwaps (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  { s | ∃ (k : Fin n) (hk : k.val + 1 < n), s = Equiv.swap k ⟨k.val + 1, hk⟩ }

private lemma swap_mem_closure_adjSwaps {n : ℕ} (i j : Fin n) :
    Equiv.swap i j ∈ Subgroup.closure (adjSwaps n) := by
  have hlt : ∀ d (i j : Fin n), i.val < j.val → j.val - i.val = d →
      Equiv.swap i j ∈ Subgroup.closure (adjSwaps n) := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hij hd; rcases d with _ | _ | d'
      · omega
      · have hklt : i.val + 1 < n := by have := j.isLt; omega
        have hj : j = ⟨i.val + 1, hklt⟩ := Fin.ext (by dsimp; omega)
        rw [hj]
        exact Subgroup.subset_closure ⟨i, hklt, rfl⟩
      · have hklt : i.val + 1 < n := by have := j.isLt; omega
        let k : Fin n := ⟨i.val + 1, hklt⟩
        have hik : i ≠ k := Fin.ne_of_val_ne (by dsimp [k]; omega)
        have hij' : i ≠ j := Fin.ne_of_val_ne (by omega)
        have hkj : k ≠ j := Fin.ne_of_val_ne (by dsimp [k]; omega)
        have hswap : Equiv.swap i j = Equiv.swap i k * Equiv.swap k j * Equiv.swap i k := by
          refine Equiv.ext fun x ↦ ?_; simp only [Equiv.Perm.mul_apply]
          rcases eq_or_ne x i with rfl | hxi
          · rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hij'.symm hkj.symm]
          rcases eq_or_ne x k with rfl | hxk
          · rw [Equiv.swap_apply_of_ne_of_ne hxi hkj, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hxi.symm hij', Equiv.swap_apply_left]
          rcases eq_or_ne x j with rfl | hxj
          · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hij'.symm hkj.symm,
              Equiv.swap_apply_right, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj, Equiv.swap_apply_of_ne_of_ne hxi hxk,
              Equiv.swap_apply_of_ne_of_ne hxk hxj, Equiv.swap_apply_of_ne_of_ne hxi hxk]
        rw [hswap]; refine mul_mem (mul_mem ?_ ?_) ?_
        · exact ih 1 (by omega) i k (by dsimp [k]; omega) (by dsimp [k]; omega)
        · exact ih (j.val - k.val) (by dsimp [k]; omega) k j (by dsimp [k]; omega) rfl
        · exact ih 1 (by omega) i k (by dsimp [k]; omega) (by dsimp [k]; omega)
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact hlt (j.val - i.val) i j h rfl
  · rw [Fin.ext h, Equiv.swap_self]; exact Subgroup.one_mem _
  · rw [Equiv.swap_comm]; exact hlt (i.val - j.val) j i h rfl

private lemma closure_adjSwaps_eq_top (n : ℕ) : Subgroup.closure (adjSwaps n) = ⊤ :=
  (Subgroup.eq_top_iff' _).mpr fun σ ↦ Equiv.Perm.swap_induction_on σ (Subgroup.one_mem _)
    fun _ i j _ hτ ↦ mul_mem (swap_mem_closure_adjSwaps i j) hτ

private lemma ofFn_swap_adj {α : Type*} {n : ℕ} (f : Fin n → α) (k : Fin n) (hk : k.val + 1 < n) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    List.ofFn f = (List.ofFn f).take k.val ++ [f k, f k'] ++ (List.ofFn f).drop (k.val + 2) ∧
      List.ofFn (fun i ↦ f (Equiv.swap k k' i)) =
        (List.ofFn f).take k.val ++ [f k', f k] ++ (List.ofFn f).drop (k.val + 2) := by
  intro k'; set l := List.ofFn f; have hklt := k.isLt; have hk'lt := k'.isLt
  have htake : (List.ofFn (fun i ↦ f (Equiv.swap k k' i))).take k.val = l.take k.val := by
    refine List.ext_getElem (by simp [l]) fun i hi _ ↦ ?_
    rw [List.length_take, List.length_ofFn, Nat.min_eq_left k.2.le] at hi
    simp only [List.getElem_take, List.getElem_ofFn, l]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp [k']; omega))]
  have hdrop : (List.ofFn (fun i ↦ f (Equiv.swap k k' i))).drop (k.val + 2) =
      l.drop (k.val + 2) := by
    refine List.ext_getElem (by simp [l]) fun i hi _ ↦ ?_
    rw [List.length_drop, List.length_ofFn] at hi
    simp only [List.getElem_drop, List.getElem_ofFn, l]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp [k']; omega))]
  have hdecomp : ∀ (g : Fin n → α),
      List.ofFn g = (List.ofFn g).take k.val ++ [g k, g k'] ++ (List.ofFn g).drop (k.val + 2) := by
    intro g; have hl1 : k.val < (List.ofFn g).length := by simp [k.2]
    have hl2 : k.val + 1 < (List.ofFn g).length := by simp [hk]
    have hk1 : (List.ofFn g)[k.val] = g k := by simp
    have hk2 : (List.ofFn g)[k.val + 1] = g k' := by simp [k']
    rw [List.append_assoc, List.cons_append, List.singleton_append, ← hk1, ← hk2,
      ← List.drop_eq_getElem_cons hl2, ← List.drop_eq_getElem_cons hl1, List.take_append_drop]
  refine ⟨hdecomp f, ?_⟩
  rw [hdecomp (fun i ↦ f (Equiv.swap k k' i)), htake, hdrop]; simp [k']

private lemma comp_congrArg {V M : Type*} {loops : Bool} {R : PartialTransform V M loops}
    {X Y : FinHypergraph V M loops} (h : X = Y) (hX : X ∈ R.dom) (hY : Y ∈ R.dom) :
    R.apply X hX = R.apply Y hY := by subst h; rfl

/-- If `(T_i)_{i : Fin n}` are pairwise disjoint, then the coincidence set equals the common
domain `⋂_{σ ∈ S_n} Dom(compPerm π σ)` (generalizing `cor:DisTransComm` to all `n : ℕ`). -/
theorem coincidenceSet_eq_iInter_dom_of_pairwise_disjoint {n : ℕ}
    (T : Fin n → HypergraphTransform V M loops)
    (hpair : Pairwise fun i j ↦ DisjointTransforms (T i) (T j)) :
    coincidenceSet (fun i ↦ (T i).partialMap) =
      ⋂ σ : Equiv.Perm (Fin n), (compPerm (fun i ↦ (T i).partialMap) σ).dom := by
  let π : Fin n → PartialTransform V M loops := fun i ↦ (T i).partialMap
  refine Set.Subset.antisymm (coincidenceSet_subset_iInter_dom π) fun X hX ↦ ⟨hX, fun σ σ' ↦ ?_⟩
  have hQ : ∀ s : Equiv.Perm (Fin n), ∀ τ : Equiv.Perm (Fin n),
      (compPerm π τ).apply X (Set.mem_iInter.mp hX τ) =
        (compPerm π (τ * s)).apply X (Set.mem_iInter.mp hX (τ * s)) := by
    intro s
    have hs : s ∈ Subgroup.closure (adjSwaps n) := closure_adjSwaps_eq_top n ▸ Subgroup.mem_top s
    induction hs using Subgroup.closure_induction with
    | mem s hs =>
      rcases hs with ⟨k, hk, rfl⟩; intro τ; let k' : Fin n := ⟨k.val + 1, hk⟩
      have hofFn := ofFn_swap_adj (fun i ↦ π (τ i)) k hk; dsimp only at hofFn
      let L := PartialTransform.compList ((List.ofFn fun i ↦ π (τ i)).take k.val)
      let R := PartialTransform.compList ((List.ofFn fun i ↦ π (τ i)).drop (k.val + 2))
      have hcomp₁ : compPerm π τ = R.comp (((π (τ k')).comp (π (τ k))).comp L) := by
        rw [compPerm_def, hofFn.1, PartialTransform.compList_append,
          PartialTransform.compList_append, PartialTransform.compList_cons,
          PartialTransform.compList_singleton]
      have hcomp₂ : compPerm π (τ * Equiv.swap k k') =
          R.comp (((π (τ k)).comp (π (τ k'))).comp L) := by
        rw [compPerm_def]; have hfn : (fun i ↦ π ((τ * Equiv.swap k k') i)) =
          fun i ↦ (fun j ↦ π (τ j)) (Equiv.swap k k' i) := rfl
        rw [hfn, hofFn.2, PartialTransform.compList_append, PartialTransform.compList_append,
          PartialTransform.compList_cons, PartialTransform.compList_singleton]
      have hm₁ := Set.mem_iInter.mp hX τ; have hm₂ := Set.mem_iInter.mp hX (τ * Equiv.swap k k')
      have hswap : ∀ {F₁ F₂ : PartialTransform V M loops} (h₁ : compPerm π τ = F₁)
          (h₂ : compPerm π (τ * Equiv.swap k k') = F₂)
          (hcomm : ∀ (ha : X ∈ F₁.dom) (hb : X ∈ F₂.dom), F₁.apply X ha = F₂.apply X hb),
          (compPerm π τ).apply X hm₁ = (compPerm π (τ * Equiv.swap k k')).apply X hm₂ :=
        fun h₁ h₂ hcomm ↦ by subst h₁ h₂; exact hcomm hm₁ hm₂
      refine hswap hcomp₁ hcomp₂ fun ha hb ↦ comp_congrArg (comp_apply_comm_of_disjoint
        (hpair (τ.injective.ne (Fin.ne_of_val_ne (by simp [k'])))) ha.1.2 hb.1.2) ha.2 hb.2
    | one => intro τ; simp
    | mul a b _ _ iha ihb => intro τ; rw [← mul_assoc]; exact (iha τ).trans (ihb (τ * a))
    | inv a _ iha => intro τ; simpa using (iha (τ * a⁻¹)).symm
  exact (hQ σ 1).symm.trans (hQ σ' 1)

/-- Direct-sum decomposition of `X` and `π_{m-1} ∘ ⋯ ∘ π_0(X)` for pairwise disjoint hypergraph
transformations (`prop:DisTrans`). -/
theorem directSum_decomp_of_pairwise_disjoint {m : ℕ} (hm : 1 ≤ m)
    (T : Fin m → HypergraphTransform V M loops)
    (hpair : Pairwise fun i j ↦ DisjointTransforms (T i) (T j))
    {X : FinHypergraph V M loops} (hX : X ∈ coincidenceSet (fun i ↦ (T i).partialMap)) :
    let hX_dom : ∀ i : Fin m, X ∈ (T i).dom :=
      fun i ↦ mem_dom_of_mem_iInter_compPerm_dom (coincidenceSet_subset_iInter_dom _ hX) i
    let S_i : Fin m → FinHypergraph V M loops :=
      fun i ↦ FinHypergraph.directSum ((T i).S_X X (hX_dom i))
    let P_i : Fin m → FinHypergraph V M loops :=
      fun i ↦ FinHypergraph.directSum ((T i).partialMap.imageFinset ((T i).S_X X (hX_dom i)))
    let Xbar : FinHypergraph V M loops := X.directDiff (FinHypergraph.indexedDirectSum S_i)
    Xbar.IsStrongSub X ∧ X = Xbar.oplus (FinHypergraph.indexedDirectSum S_i) ∧
      ∀ σ : Equiv.Perm (Fin m), (compPerm (fun i ↦ (T i).partialMap) σ).apply X
        (Set.mem_iInter.mp (coincidenceSet_subset_iInter_dom _ hX) σ) =
        Xbar.oplus (FinHypergraph.indexedDirectSum P_i) := by
  classical
  induction m, hm using Nat.le_induction with
  | base =>
    intro hX_dom S_i P_i Xbar
    have hS : FinHypergraph.indexedDirectSum S_i = S_i 0 := indexedDirectSum_one S_i
    have hP : FinHypergraph.indexedDirectSum P_i = P_i 0 := indexedDirectSum_one P_i
    refine ⟨FinHypergraph.directDiff_isStrongSub _ _, ?_, fun σ ↦ ?_⟩
    · rw [show Xbar = X.directDiff (FinHypergraph.indexedDirectSum S_i) from rfl, hS]
      exact ((T 0).oplus_directSum_S_X (hX_dom 0)).symm
    · have hσ : σ = 1 := Subsingleton.elim σ 1; subst hσ
      have hseq : (compPerm (fun i ↦ (T i).partialMap) 1).apply X
          (Set.mem_iInter.mp (coincidenceSet_subset_iInter_dom _ hX) 1) =
          (T 0).apply X (hX_dom 0) := by simp [compPerm_def, List.ofFn_succ]; rfl
      rw [hseq, (T 0).apply_eq_resid_oplus_directSum (hX_dom 0), HypergraphTransform.resid_def,
        show Xbar = X.directDiff (FinHypergraph.indexedDirectSum S_i) from rfl, hS, hP]
  | succ n _ ih =>
    intro hX_dom S_i P_i Xbar
    let T' : Fin n → HypergraphTransform V M loops := fun i ↦ T i.castSucc
    have hpair' : Pairwise fun i j ↦ DisjointTransforms (T' i) (T' j) :=
      fun i j hij ↦ hpair (Fin.castSucc_injective n |>.ne hij)
    have hX'mem : X ∈ ⋂ τ : Equiv.Perm (Fin n), (compPerm (fun i ↦ (T' i).partialMap) τ).dom := by
      rw [Set.mem_iInter]; intro τ
      let τ' : Equiv.Perm (Fin (n + 1)) :=
        { toFun := Fin.lastCases (Fin.last n) fun i ↦ (τ i).castSucc
          invFun := Fin.lastCases (Fin.last n) fun i ↦ (τ.symm i).castSucc
          left_inv := fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j
          right_inv := fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j }
      have hτ' : compPerm (fun i ↦ (T i).partialMap) τ' =
          ((T (Fin.last n)).partialMap).comp (compPerm (fun i ↦ (T' i).partialMap) τ) := by
        rw [compPerm_def, compPerm_def, List.ofFn_succ']
        have h1 : (fun i : Fin n ↦ (T (τ' i.castSucc)).partialMap) =
            fun i ↦ (T' (τ i)).partialMap := funext fun i ↦ by simp [τ', T']
        have h2 : τ' (Fin.last n) = Fin.last n := by simp [τ']
        rw [h1, h2, List.concat_eq_append, PartialTransform.compList_append,
          PartialTransform.compList_singleton]
      have hm := Set.mem_iInter.mp (coincidenceSet_subset_iInter_dom _ hX) τ'
      rw [hτ'] at hm; exact hm.1
    have hX'coin : X ∈ coincidenceSet (fun i ↦ (T' i).partialMap) := by
      rwa [coincidenceSet_eq_iInter_dom_of_pairwise_disjoint T' hpair']
    have hIH := ih T' hpair' hX'coin; dsimp only at hIH
    set S' := FinHypergraph.indexedDirectSum fun i : Fin n ↦ S_i i.castSucc
    set P' := FinHypergraph.indexedDirectSum fun i : Fin n ↦ P_i i.castSucc
    have hSsucc : FinHypergraph.indexedDirectSum S_i = S'.oplus (S_i (Fin.last n)) :=
      indexedDirectSum_succ S_i
    have hPsucc : FinHypergraph.indexedDirectSum P_i = P'.oplus (P_i (Fin.last n)) :=
      indexedDirectSum_succ P_i
    have haux := disjoint_indexed_replace_aux (T (Fin.last n)) T'
      (fun i ↦ hpair (Fin.castSucc_lt_last i).ne) hpair' (hX_dom (Fin.last n))
      (fun i ↦ hX_dom i.castSucc)
    dsimp only at haux
    have h1dom : X ∈ (compPerm (fun i ↦ (T i).partialMap) 1).dom :=
      Set.mem_iInter.mp (coincidenceSet_subset_iInter_dom _ hX) 1
    have hseq_succ : compPerm (fun i ↦ (T i).partialMap) 1 =
        (T (Fin.last n)).partialMap.comp (compSeq fun i : Fin n ↦ (T' i).partialMap) :=
      compSeq_succ (fun i ↦ (T i).partialMap)
    have h1dom' : X ∈ ((T (Fin.last n)).partialMap.comp
        (compSeq fun i : Fin n ↦ (T' i).partialMap)).dom := hseq_succ ▸ h1dom
    have hYdom : (compSeq fun i : Fin n ↦ (T' i).partialMap).apply X h1dom'.1 ∈
        (T (Fin.last n)).dom := h1dom'.2
    have hY_eq : (compSeq fun i : Fin n ↦ (T' i).partialMap).apply X h1dom'.1 =
        (X.directDiff S').oplus P' := by
      change (compPerm (fun i ↦ (T' i).partialMap) 1).apply X _ = (X.directDiff S').oplus P'
      exact hIH.2.2 1
    have hSlast : (T (Fin.last n)).S_X _ hYdom =
        (T (Fin.last n)).S_X X (hX_dom (Fin.last n)) := by
      simpa [hY_eq] using haux.2.2 (hY_eq ▸ hYdom)
    have hdisj_S'last : S'.VertDisjoint (S_i (Fin.last n)) :=
      indexedDirectSum_vertDisjoint_left.mpr fun i ↦
        FinHypergraph.vertDisjoint_directSum_left.mpr fun A hA ↦
          FinHypergraph.vertDisjoint_directSum_right.mpr fun B hB ↦
            (hpair (Fin.castSucc_lt_last i).ne).dist_vertDisjoint
              ((T i.castSucc).S_X_subset_dist _ hA) ((T (Fin.last n)).S_X_subset_dist _ hB)
    have hdisj_P'last : P'.VertDisjoint (S_i (Fin.last n)) :=
      indexedDirectSum_vertDisjoint_left.mpr fun i ↦
        FinHypergraph.vertDisjoint_directSum_left.mpr fun A hA ↦ by
          rcases PartialTransform.mem_imageFinset_iff.mp hA with ⟨S, hS, _, rfl⟩
          exact FinHypergraph.vertDisjoint_directSum_right.mpr fun B hB ↦
            (hpair (Fin.castSucc_lt_last i).ne).apply_vertDisjoint_dist
              ((T i.castSucc).S_X_subset_dist _ hS) ((T (Fin.last n)).S_X_subset_dist _ hB)
    have hSsub_X : (FinHypergraph.indexedDirectSum S_i).components ⊆ X.components := by
      rw [hSsucc, FinHypergraph.oplus_eq_union,
        FinHypergraph.components_union_of_vertDisjoint hdisj_S'last]
      exact Finset.union_subset haux.1 ((T (Fin.last n)).directSum_S_X_components_subset _)
    refine ⟨FinHypergraph.directDiff_isStrongSub _ _,
      (FinHypergraph.directDiff_oplus_cancel_of_components_subset hSsub_X).symm, fun σ ↦ ?_⟩
    rw [hX.2 σ 1]
    have h1_apply : (compPerm (fun i ↦ (T i).partialMap) 1).apply X h1dom =
        (T (Fin.last n)).apply _ hYdom := by
      generalize compPerm (fun i ↦ (T i).partialMap) 1 = F at h1dom hseq_succ
      subst hseq_succ; rfl
    rw [h1_apply, (T (Fin.last n)).apply_eq_resid_oplus_directSum hYdom,
      HypergraphTransform.resid_def, hSlast, hY_eq]
    change (((X.directDiff S').oplus P').directDiff (S_i (Fin.last n))).oplus (P_i (Fin.last n)) =
      (X.directDiff (FinHypergraph.indexedDirectSum S_i)).oplus (FinHypergraph.indexedDirectSum P_i)
    have hdiff_eq : (X.directDiff S').directDiff (S_i (Fin.last n)) =
        X.directDiff (FinHypergraph.indexedDirectSum S_i) := by
      apply FinHypergraph.eq_of_components_eq; ext C
      rw [FinHypergraph.mem_directDiff_components_iff, FinHypergraph.mem_directDiff_components_iff,
        FinHypergraph.mem_directDiff_components_iff, hSsucc, FinHypergraph.oplus_eq_union,
        FinHypergraph.mem_components_union_of_vertDisjoint hdisj_S'last]
      tauto
    rw [FinHypergraph.directSum_directDiff_comm haux.2.1 hdisj_P'last, hdiff_eq, hPsucc]
    simp only [FinHypergraph.oplus_eq_union, FinHypergraph.union_assoc]; rfl

end DisjointnessAndCommutativity

end Papers.arxiv_2309_13641
