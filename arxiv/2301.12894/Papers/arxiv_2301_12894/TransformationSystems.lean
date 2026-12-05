module

/- Source paper attribution (adapted work):
   Adapted from: Abha Tripathi, S. P. Tiwari, and Sutapa Mahato, "F-transforms determined by
   overlap and grouping maps over a complete lattice", arXiv:2301.12894,
   https://arxiv.org/abs/2301.12894. Copyright (c) 2022 Abha Tripathi, S. P. Tiwari, and
   Sutapa Mahato, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2301_12894.DirectTransform

/-!
# Axiomatic Characterizations of $F$-Transforms via Transformation Systems

This module formalizes the axiomatic transformation-system theory of Section 5 of Tripathi, Tiwari,
and Mahato, *F-transforms determined by overlap and grouping maps over a complete lattice*
(`arXiv:2301.12894`), covering:

- $L$-fuzzy upper and lower transformation systems (`IsUpperTransformSystem`,
  `UpperTransformSystem`, `IsLowerTransformSystem`, `LowerTransformSystem`, Definitions 5.1–5.2),
  their constructors from partition-induced direct $F$-transforms, and their identity instances
  (`UpperTransformSystem.id`, `LowerTransformSystem.id`, Example 5.1).
- Pointwise singleton-characteristic resolution identities for $L$-fuzzy sets via overlap maps,
  grouping maps, and residual/co-residual implicators with involutive induced negators
  (Proposition 5.1).
- Equivalence between $L$-fuzzy transformation systems and partition-induced direct $F$-transforms
  (Propositions 5.2–5.5).
- Common-partition De Morgan duality characterizations for paired upper and lower transformation
  systems (Propositions 5.6–5.9).

Concrete realizations, Remark 5.1 unit-interval specializations, hypothesis-sharpness
counterexamples for Propositions 5.2, 5.6, and 5.7, and joint intended-domain non-vacuity witnesses
are proved in the companion module `Papers.arxiv_2301_12894.Counterexamples`.

## Main declarations

- `IsUpperTransformSystem`, `UpperTransformSystem`, `UpperTransformSystem.ofDirectUpperOverlap`,
  `UpperTransformSystem.ofDirectUpperCoResid`, `UpperTransformSystem.id`
- `IsLowerTransformSystem`, `LowerTransformSystem`, `LowerTransformSystem.ofDirectLowerGrouping`,
  `LowerTransformSystem.ofDirectLowerResid`, `LowerTransformSystem.id`
- `eq_iSup_map₂_characteristic_of_hasNeutralOne`,
  `eq_iInf_map₂_neg_characteristic_of_hasNeutralZero`,
  `eq_iSup_coResid_inducedNeg_characteristic`, `eq_iInf_resid_inducedNeg_characteristic`
- `isUpperTransformSystem_overlap_iff_exists_partition`,
  `isUpperTransformSystem_coResid_iff_exists_partition`,
  `isLowerTransformSystem_grouping_iff_exists_partition`,
  `isLowerTransformSystem_resid_iff_exists_partition`
- `exists_common_partition_overlap_grouping_iff`, `exists_common_partition_coResid_resid_iff`,
  `exists_common_partition_overlap_resid_iff`, `exists_common_partition_coResid_grouping_iff`

## Source correspondence

From `main.tex` (Section 5, lines 722–934):

- Definition 5.1: `IsUpperTransformSystem`, `UpperTransformSystem`,
  `UpperTransformSystem.ofDirectUpperOverlap`, `UpperTransformSystem.ofDirectUpperCoResid`.
- Definition 5.2: `IsLowerTransformSystem`, `LowerTransformSystem`,
  `LowerTransformSystem.ofDirectLowerGrouping`, `LowerTransformSystem.ofDirectLowerResid`.
- Example 5.1: `UpperTransformSystem.id`, `LowerTransformSystem.id`.
- Proposition 5.1 (lines 778–784): `eq_iSup_map₂_characteristic_of_hasNeutralOne`,
  `eq_iInf_map₂_neg_characteristic_of_hasNeutralZero`,
  `eq_iSup_coResid_inducedNeg_characteristic`, `eq_iInf_resid_inducedNeg_characteristic`.
- Proposition 5.2: `isUpperTransformSystem_overlap_iff_exists_partition`.
- Proposition 5.3: `isUpperTransformSystem_coResid_iff_exists_partition`.
- Proposition 5.4: `isLowerTransformSystem_grouping_iff_exists_partition`.
- Proposition 5.5: `isLowerTransformSystem_resid_iff_exists_partition`.
- Proposition 5.6: `exists_common_partition_overlap_grouping_iff`.
- Proposition 5.7: `exists_common_partition_coResid_resid_iff`.
- Proposition 5.8: `exists_common_partition_overlap_resid_iff`.
- Proposition 5.9: `exists_common_partition_coResid_grouping_iff`.

## Formalization Notes

- Proposition 5.1 (line 779): prints neutral elements `0, 1` for `θ, η` in reversed order and
  repeats `N_{I_η}` twice in place of `N_{I_η}, N_{I_θ}`; the proof uses `1` neutral for `θ`, `0`
  neutral for `η`, and involutive `N_{I_η}` and `N_{I_θ}`.
- Proposition 5.2 (`\label{p51}`, line 811): omits the hypotheses that `1` is neutral for `θ`
  (used in the proof via Proposition 5.1(i) and explicitly assumed mid-proof on line 826) and that
  `θ` satisfies `IsEP` (needed for Proposition 3.10(i) in `(ii) → (i)`), and restricts `Y ⊆ X`
  unnecessarily; proved for general `Y` under `θ.HasNeutralOne` and `θ.IsEP` (with sharpness
  counterexamples in `Papers.arxiv_2301_12894.Counterexamples`).
- Proposition 5.6 (`\label{p55}`, line 903): omits `θ.HasNeutralOne` (equivalently
  `η.HasNeutralZero`) needed for Proposition 5.2's partition representation in the converse; proved
  under `θ.HasNeutralOne` without requiring `θ.IsEP`.
- Proposition 5.7 (`\label{p46}`, line 911): omits `η.inducedNegator.IsInvolutive` (equivalently
  `θ.inducedNegator.IsInvolutive`) needed in the converse (and writes `H_{I_η}` for `H_{I_θ}` on
  line 912, as likewise in Proposition 5.8 line 920); proved under `η.inducedNegator.IsInvolutive`.
-/

@[expose] public section

namespace Papers.arxiv_2301_12894

open FuzzySet

section PrivateHelpers

private lemma map_sSup_of_map_iSup {L X Y : Type*} [CompleteLattice L]
    (U : LFuzzySet L X → LFuzzySet L Y)
    (h : ∀ (S : Set (LFuzzySet L X)), U (⨆ f : S, f.1) = ⨆ f : S, U f.1)
    (S : Set (LFuzzySet L X)) : U (sSup S) = sSup (U '' S) := by
  have hs1 : sSup S = ⨆ f : S, f.1 :=
    le_antisymm (sSup_le fun f hf ↦ le_iSup (fun g : S ↦ g.1) ⟨f, hf⟩)
      (iSup_le fun g ↦ le_sSup g.2)
  have hs2 : sSup (U '' S) = ⨆ f : S, U f.1 :=
    le_antisymm (sSup_le fun _ ⟨f, hf, hfx⟩ ↦ hfx ▸ le_iSup (fun g : S ↦ U g.1) ⟨f, hf⟩)
      (iSup_le fun g ↦ le_sSup ⟨g.1, g.2, rfl⟩)
  rw [hs1, hs2, h S]

private lemma map_sInf_of_map_iInf {L X Y : Type*} [CompleteLattice L]
    (H : LFuzzySet L X → LFuzzySet L Y)
    (h : ∀ (S : Set (LFuzzySet L X)), H (⨅ f : S, f.1) = ⨅ f : S, H f.1)
    (S : Set (LFuzzySet L X)) : H (sInf S) = sInf (H '' S) := by
  have hs1 : sInf S = ⨅ f : S, f.1 :=
    le_antisymm (le_iInf fun g ↦ sInf_le g.2)
      (le_sInf fun f hf ↦ iInf_le (fun g : S ↦ g.1) ⟨f, hf⟩)
  have hs2 : sInf (H '' S) = ⨅ f : S, H f.1 :=
    le_antisymm (le_iInf fun g ↦ sInf_le ⟨g.1, g.2, rfl⟩)
      (le_sInf fun _ ⟨f, hf, hfx⟩ ↦ hfx ▸ iInf_le (fun g : S ↦ H g.1) ⟨f, hf⟩)
  rw [hs1, hs2, h S]

private lemma directUpperOverlapComp_characteristic {L X J : Type*} [CompleteLattice L]
    (P : LFuzzyPartition L X J) (θ : OverlapMap L) (x : X) (j : J) :
    directUpperOverlapComp P θ (LFuzzySet.characteristic {x}) j = θ (P j x) ⊤ := by
  rw [directUpperOverlapComp_def]
  refine le_antisymm (iSup_le fun z ↦ ?_) ?_
  · by_cases hz : z = x
    · subst hz
      rw [LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton z)]
    · rw [LFuzzySet.characteristic_singleton_apply_ne hz, θ.bot_right]
      exact bot_le
  · refine le_iSup_of_le x ?_
    rw [LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton x)]

private lemma directLowerGroupingComp_neg_characteristic {L X J : Type*} [CompleteLattice L]
    (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : LatticeNegator L) (x : X) (j : J) :
    directLowerGroupingComp P η N (LFuzzySet.compNeg N (LFuzzySet.characteristic {x})) j =
      η (N (P j x)) ⊥ := by
  rw [directLowerGroupingComp_def]
  refine le_antisymm ?_ (le_iInf fun z ↦ ?_)
  · refine iInf_le_of_le x ?_
    rw [LFuzzySet.compNeg_apply, LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton x),
      N.map_top]
  · by_cases hz : z = x
    · subst hz
      rw [LFuzzySet.compNeg_apply, LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton z),
        N.map_top]
    · rw [LFuzzySet.compNeg_apply, LFuzzySet.characteristic_singleton_apply_ne hz, N.map_bot,
        η.top_right]
      exact le_top

private lemma directUpperCoResidComp_characteristic {L X J : Type*} [CompleteLattice L]
    (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L) (x : X) (j : J) :
    directUpperCoResidComp P η N (LFuzzySet.characteristic {x}) j =
      η.coResid (N (P j x)) ⊤ := by
  rw [directUpperCoResidComp_def]
  refine le_antisymm (iSup_le fun z ↦ ?_) ?_
  · by_cases hz : z = x
    · subst hz
      rw [LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton z)]
    · rw [LFuzzySet.characteristic_singleton_apply_ne hz, η.coResid_bot_right]
      exact bot_le
  · refine le_iSup_of_le x ?_
    rw [LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton x)]

private lemma directLowerResidComp_neg_characteristic {L X J : Type*} [CompleteLattice L]
    (P : LFuzzyPartition L X J) (θ : OverlapMap L) (N : LatticeNegator L) (x : X) (j : J) :
    directLowerResidComp P θ (LFuzzySet.compNeg N (LFuzzySet.characteristic {x})) j =
      θ.resid (P j x) ⊥ := by
  rw [directLowerResidComp_def]
  refine le_antisymm ?_ (le_iInf fun z ↦ ?_)
  · refine iInf_le_of_le x ?_
    rw [LFuzzySet.compNeg_apply, LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton x),
      N.map_top]
  · by_cases hz : z = x
    · subst hz
      rw [LFuzzySet.compNeg_apply, LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton z),
        N.map_top]
    · rw [LFuzzySet.compNeg_apply, LFuzzySet.characteristic_singleton_apply_ne hz, N.map_bot,
        θ.resid_top_right]
      exact le_top

private def partitionOfCoreEq {L X Y : Type*} [CompleteLattice L]
    {u : X → Y} (hsurj : Function.Surjective u) (A : Y → LFuzzySet L X)
    (hcore : ∀ (x : X) (y : Y), A y x = ⊤ ↔ y = u x) : LFuzzyPartition L X Y where
  part := A
  normal' y := by
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, (hcore x (u x)).mpr rfl⟩
  pairwise_disjoint' y₁ y₂ hne := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    have h1 : y₁ = u x := (hcore x y₁).mp (LFuzzySet.mem_core_iff.mp hx₁)
    have h2 : y₂ = u x := (hcore x y₂).mp (LFuzzySet.mem_core_iff.mp hx₂)
    exact hne (h1.trans h2.symm)
  iUnion_core' := Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.mpr ⟨u x, LFuzzySet.mem_core_iff.mpr ((hcore x (u x)).mpr rfl)⟩

end PrivateHelpers

section TransformationSystemDefs

/-- Predicate characterizing an **$L$-fuzzy upper transformation system** `(X, Y, u, U)` on `X`
with respect to a binary operation `F : L → L → L`: `Y` is nonempty, `u : X → Y` is surjective,
`U : L^X → L^Y` preserves arbitrary suprema and left `F`-actions of constant $L$-fuzzy sets, and
`U (characteristic {x}) y = ⊤ ↔ y = u x` for all `x : X` and `y : Y`. -/
def IsUpperTransformSystem {L : Type*} [CompleteLattice L] {X Y : Type*}
    (F : L → L → L) (u : X → Y) (U : LFuzzySet L X → LFuzzySet L Y) : Prop :=
  Nonempty Y ∧
  Function.Surjective u ∧
  (∀ S : Set (LFuzzySet L X), U (sSup S) = sSup (U '' S)) ∧
  (∀ (a : L) (f : LFuzzySet L X),
    U ((LFuzzySet.const a).map₂ F f) = (LFuzzySet.const a).map₂ F (U f)) ∧
  (∀ (x : X) (y : Y), U (LFuzzySet.characteristic {x}) y = ⊤ ↔ y = u x)

/-- Definitional unfolding of `IsUpperTransformSystem`. -/
@[simp, grind =]
lemma isUpperTransformSystem_iff {L : Type*} [CompleteLattice L] {X Y : Type*}
    {F : L → L → L} {u : X → Y} {U : LFuzzySet L X → LFuzzySet L Y} :
    IsUpperTransformSystem F u U ↔
      Nonempty Y ∧
      Function.Surjective u ∧
      (∀ S : Set (LFuzzySet L X), U (sSup S) = sSup (U '' S)) ∧
      (∀ (a : L) (f : LFuzzySet L X),
        U ((LFuzzySet.const a).map₂ F f) = (LFuzzySet.const a).map₂ F (U f)) ∧
      (∀ (x : X) (y : Y), U (LFuzzySet.characteristic {x}) y = ⊤ ↔ y = u x) := Iff.rfl

/-- Bundled **$L$-fuzzy upper transformation system** `(X, Y, u, U)` with respect to
`F : L → L → L`. -/
@[ext]
structure UpperTransformSystem {L : Type*} [CompleteLattice L] (X Y : Type*)
    (F : L → L → L) where
  /-- Surjective index map `u : X → Y`. -/
  indexMap : X → Y
  /-- Underlying upper transformation operator `U : L^X → L^Y`. -/
  toFun : LFuzzySet L X → LFuzzySet L Y
  /-- Nonemptiness of the codomain index set `Y`. -/
  nonempty_codomain' : Nonempty Y
  /-- Surjectivity of `indexMap`. -/
  surjective_indexMap' : Function.Surjective indexMap
  /-- Preservation of arbitrary set suprema in `L^X`. -/
  map_sSup' : ∀ S : Set (LFuzzySet L X), toFun (sSup S) = sSup (toFun '' S)
  /-- Equivariance with respect to left `F`-action by constant $L$-fuzzy sets. -/
  map_const_map₂' : ∀ (a : L) (f : LFuzzySet L X),
    toFun ((LFuzzySet.const a).map₂ F f) = (LFuzzySet.const a).map₂ F (toFun f)
  /-- Crisp singleton-core characterization of `indexMap`. -/
  apply_characteristic_eq_top_iff' : ∀ (x : X) (y : Y),
    toFun (LFuzzySet.characteristic {x}) y = ⊤ ↔ y = indexMap x

namespace UpperTransformSystem

variable {L : Type*} [CompleteLattice L] {X Y : Type*} {F : L → L → L}

/-- Coercion of `UpperTransformSystem X Y F` to `LFuzzySet L X → LFuzzySet L Y`. -/
instance instCoeFun :
    CoeFun (UpperTransformSystem X Y F) (fun _ ↦ LFuzzySet L X → LFuzzySet L Y) where
  coe := toFun

/-- Nonemptiness of the codomain `Y` of an upper transformation system. -/
lemma nonempty_codomain (U : UpperTransformSystem X Y F) : Nonempty Y := U.nonempty_codomain'

/-- Nonemptiness of the domain `X` of an upper transformation system (derived from nonemptiness of
`Y` and surjectivity of `indexMap`). -/
lemma nonempty_domain (U : UpperTransformSystem X Y F) : Nonempty X := by
  obtain ⟨y⟩ := U.nonempty_codomain'
  obtain ⟨x, _⟩ := U.surjective_indexMap' y
  exact ⟨x⟩

/-- Surjectivity of `U.indexMap : X → Y`. -/
lemma surjective_indexMap (U : UpperTransformSystem X Y F) :
    Function.Surjective U.indexMap := U.surjective_indexMap'

/-- Preservation of arbitrary set suprema by an upper transformation system. -/
theorem map_sSup (U : UpperTransformSystem X Y F) (S : Set (LFuzzySet L X)) :
    U (sSup S) = sSup (U '' S) := U.map_sSup' S

/-- Preservation of arbitrary indexed suprema by an upper transformation system. -/
theorem map_iSup (U : UpperTransformSystem X Y F) {ι : Sort*} (f : ι → LFuzzySet L X) :
    U (⨆ k, f k) = ⨆ k, U (f k) := by
  rw [iSup, U.map_sSup, iSup, ← Set.range_comp]
  rfl

/-- Equivariance of an upper transformation system under left `F`-action by constant fuzzy sets. -/
theorem map_const_map₂ (U : UpperTransformSystem X Y F) (a : L) (f : LFuzzySet L X) :
    U ((LFuzzySet.const a).map₂ F f) = (LFuzzySet.const a).map₂ F (U f) :=
  U.map_const_map₂' a f

/-- Singleton-characteristic top characterization
`U (characteristic {x}) y = ⊤ ↔ y = U.indexMap x`. -/
theorem apply_characteristic_eq_top_iff (U : UpperTransformSystem X Y F) (x : X) (y : Y) :
    U (LFuzzySet.characteristic {x}) y = ⊤ ↔ y = U.indexMap x :=
  U.apply_characteristic_eq_top_iff' x y

/-- Every bundled `UpperTransformSystem` satisfies `IsUpperTransformSystem`. -/
theorem isUpperTransformSystem (U : UpperTransformSystem X Y F) :
    IsUpperTransformSystem F U.indexMap U :=
  ⟨U.nonempty_codomain, U.surjective_indexMap, U.map_sSup, U.map_const_map₂,
    U.apply_characteristic_eq_top_iff⟩

/-- Bundle a map satisfying `IsUpperTransformSystem` into an `UpperTransformSystem`. -/
def ofIsUpperTransformSystem {u : X → Y} {U : LFuzzySet L X → LFuzzySet L Y}
    (h : IsUpperTransformSystem F u U) : UpperTransformSystem X Y F where
  indexMap := u
  toFun := U
  nonempty_codomain' := h.1
  surjective_indexMap' := h.2.1
  map_sSup' := h.2.2.1
  map_const_map₂' := h.2.2.2.1
  apply_characteristic_eq_top_iff' := h.2.2.2.2

@[simp, grind =]
lemma ofIsUpperTransformSystem_apply {u : X → Y} {U : LFuzzySet L X → LFuzzySet L Y}
    (h : IsUpperTransformSystem F u U) (f : LFuzzySet L X) :
    ofIsUpperTransformSystem h f = U f := rfl

@[simp, grind =]
lemma ofIsUpperTransformSystem_indexMap {u : X → Y} {U : LFuzzySet L X → LFuzzySet L Y}
    (h : IsUpperTransformSystem F u U) :
    (ofIsUpperTransformSystem h).indexMap = u := rfl

/-- Construct the upper transformation system `(X, Y, P.indexMap, directUpperOverlapMap P θ)`
associated to an $L$-fuzzy partition `P` and an `EP`-overlap map `θ`. -/
noncomputable def ofDirectUpperOverlap (P : LFuzzyPartition L X Y) [Nonempty Y]
    {θ : OverlapMap L} (hep : θ.IsEP) : UpperTransformSystem X Y θ where
  indexMap := P.indexMap
  toFun := directUpperOverlapMap P θ
  nonempty_codomain' := ‹Nonempty Y›
  surjective_indexMap' := P.surjective_indexMap
  map_sSup' S := by
    exact map_sSup_of_map_iSup (directUpperOverlapMap P θ) (fun T ↦ by
      ext y
      simp only [directUpperOverlapMap_apply, LFuzzySet.iSup_apply, directUpperOverlap_iSup]) S
  map_const_map₂' a f := by
    ext y
    exact directUpperOverlap_map₂_const P hep a f y
  apply_characteristic_eq_top_iff' x y := by
    rw [directUpperOverlapMap_apply, directUpperOverlapComp_characteristic, θ.eq_top_iff,
      and_iff_left rfl, ← LFuzzySet.mem_core_iff, P.mem_core_iff_indexMap_eq, eq_comm]

@[simp, grind =]
lemma ofDirectUpperOverlap_apply (P : LFuzzyPartition L X Y) [Nonempty Y]
    {θ : OverlapMap L} (hep : θ.IsEP) (f : LFuzzySet L X) :
    ofDirectUpperOverlap P hep f = directUpperOverlapMap P θ f := rfl

@[simp, grind =]
lemma ofDirectUpperOverlap_indexMap (P : LFuzzyPartition L X Y) [Nonempty Y]
    {θ : OverlapMap L} (hep : θ.IsEP) :
    (ofDirectUpperOverlap P hep).indexMap = P.indexMap := rfl

/-- Construct the upper transformation system
`(X, Y, P.indexMap, directUpperCoResidMap P η η.inducedNegator)` associated to an $L$-fuzzy
partition `P` and an `EP`-grouping map `η` whose induced negator is involutive. -/
noncomputable def ofDirectUpperCoResid (P : LFuzzyPartition L X Y) [Nonempty Y]
    {η : GroupingMap L} (hep : η.IsEP) (hN : η.inducedNegator.IsInvolutive) :
    UpperTransformSystem X Y η.coResid where
  indexMap := P.indexMap
  toFun := directUpperCoResidMap P η η.inducedNegator
  nonempty_codomain' := ‹Nonempty Y›
  surjective_indexMap' := P.surjective_indexMap
  map_sSup' S := by
    exact map_sSup_of_map_iSup (directUpperCoResidMap P η η.inducedNegator) (fun T ↦ by
      ext y
      simp only [directUpperCoResidMap_apply, LFuzzySet.iSup_apply, directUpperCoResid_iSup]) S
  map_const_map₂' a f := by
    ext y
    exact directUpperCoResid_map₂_const P hep η.inducedNegator a f y
  apply_characteristic_eq_top_iff' x y := by
    rw [directUpperCoResidMap_apply, directUpperCoResidComp_characteristic,
      ← η.inducedNegator_apply, hN (P y x), ← LFuzzySet.mem_core_iff,
      P.mem_core_iff_indexMap_eq, eq_comm]

@[simp, grind =]
lemma ofDirectUpperCoResid_apply (P : LFuzzyPartition L X Y) [Nonempty Y]
    {η : GroupingMap L} (hep : η.IsEP) (hN : η.inducedNegator.IsInvolutive)
    (f : LFuzzySet L X) :
    ofDirectUpperCoResid P hep hN f = directUpperCoResidMap P η η.inducedNegator f := rfl

@[simp, grind =]
lemma ofDirectUpperCoResid_indexMap (P : LFuzzyPartition L X Y) [Nonempty Y]
    {η : GroupingMap L} (hep : η.IsEP) (hN : η.inducedNegator.IsInvolutive) :
    (ofDirectUpperCoResid P hep hN).indexMap = P.indexMap := rfl

end UpperTransformSystem

/-- Predicate characterizing an **$L$-fuzzy lower transformation system** `(X, Y, v, H)` on `X`
with respect to a binary operation `F : L → L → L` and a negator `N : L → L`: `Y` is nonempty,
`v : X → Y` is surjective, `H : L^X → L^Y` preserves arbitrary infima and left `F`-actions of
constant $L$-fuzzy sets, and `N (H (compNeg N (characteristic {x})) y) = ⊤ ↔ y = v x` for all
`x : X` and `y : Y`. -/
def IsLowerTransformSystem {L : Type*} [CompleteLattice L] {X Y : Type*}
    (F : L → L → L) (N : L → L) (v : X → Y) (H : LFuzzySet L X → LFuzzySet L Y) : Prop :=
  Nonempty Y ∧
  Function.Surjective v ∧
  (∀ S : Set (LFuzzySet L X), H (sInf S) = sInf (H '' S)) ∧
  (∀ (a : L) (f : LFuzzySet L X),
    H ((LFuzzySet.const a).map₂ F f) = (LFuzzySet.const a).map₂ F (H f)) ∧
  (∀ (x : X) (y : Y),
    N (H (LFuzzySet.compNeg N (LFuzzySet.characteristic {x})) y) = ⊤ ↔ y = v x)

/-- Definitional unfolding of `IsLowerTransformSystem`. -/
@[simp, grind =]
lemma isLowerTransformSystem_iff {L : Type*} [CompleteLattice L] {X Y : Type*}
    {F : L → L → L} {N : L → L} {v : X → Y} {H : LFuzzySet L X → LFuzzySet L Y} :
    IsLowerTransformSystem F N v H ↔
      Nonempty Y ∧
      Function.Surjective v ∧
      (∀ S : Set (LFuzzySet L X), H (sInf S) = sInf (H '' S)) ∧
      (∀ (a : L) (f : LFuzzySet L X),
        H ((LFuzzySet.const a).map₂ F f) = (LFuzzySet.const a).map₂ F (H f)) ∧
      (∀ (x : X) (y : Y),
        N (H (LFuzzySet.compNeg N (LFuzzySet.characteristic {x})) y) = ⊤ ↔ y = v x) := Iff.rfl

/-- Bundled **$L$-fuzzy lower transformation system** `(X, Y, v, H)` with respect to
`F : L → L → L` and `N : L → L`. -/
@[ext]
structure LowerTransformSystem {L : Type*} [CompleteLattice L] (X Y : Type*)
    (F : L → L → L) (N : L → L) where
  /-- Surjective index map `v : X → Y`. -/
  indexMap : X → Y
  /-- Underlying lower transformation operator `H : L^X → L^Y`. -/
  toFun : LFuzzySet L X → LFuzzySet L Y
  /-- Nonemptiness of the codomain index set `Y`. -/
  nonempty_codomain' : Nonempty Y
  /-- Surjectivity of `indexMap`. -/
  surjective_indexMap' : Function.Surjective indexMap
  /-- Preservation of arbitrary set infima in `L^X`. -/
  map_sInf' : ∀ S : Set (LFuzzySet L X), toFun (sInf S) = sInf (toFun '' S)
  /-- Equivariance with respect to left `F`-action by constant $L$-fuzzy sets. -/
  map_const_map₂' : ∀ (a : L) (f : LFuzzySet L X),
    toFun ((LFuzzySet.const a).map₂ F f) = (LFuzzySet.const a).map₂ F (toFun f)
  /-- Negated singleton-core characterization of `indexMap`. -/
  apply_characteristic_eq_top_iff' : ∀ (x : X) (y : Y),
    N (toFun (LFuzzySet.compNeg N (LFuzzySet.characteristic {x})) y) = ⊤ ↔ y = indexMap x

namespace LowerTransformSystem

variable {L : Type*} [CompleteLattice L] {X Y : Type*} {F : L → L → L} {N : L → L}

/-- Coercion of `LowerTransformSystem X Y F N` to `LFuzzySet L X → LFuzzySet L Y`. -/
instance instCoeFun :
    CoeFun (LowerTransformSystem X Y F N) (fun _ ↦ LFuzzySet L X → LFuzzySet L Y) where
  coe := toFun

/-- Nonemptiness of the codomain `Y` of a lower transformation system. -/
lemma nonempty_codomain (H : LowerTransformSystem X Y F N) : Nonempty Y := H.nonempty_codomain'

/-- Nonemptiness of the domain `X` of a lower transformation system. -/
lemma nonempty_domain (H : LowerTransformSystem X Y F N) : Nonempty X := by
  obtain ⟨y⟩ := H.nonempty_codomain'
  obtain ⟨x, _⟩ := H.surjective_indexMap' y
  exact ⟨x⟩

/-- Surjectivity of `H.indexMap : X → Y`. -/
lemma surjective_indexMap (H : LowerTransformSystem X Y F N) :
    Function.Surjective H.indexMap := H.surjective_indexMap'

/-- Preservation of arbitrary set infima by a lower transformation system. -/
theorem map_sInf (H : LowerTransformSystem X Y F N) (S : Set (LFuzzySet L X)) :
    H (sInf S) = sInf (H '' S) := H.map_sInf' S

/-- Preservation of arbitrary indexed infima by a lower transformation system. -/
theorem map_iInf (H : LowerTransformSystem X Y F N) {ι : Sort*} (f : ι → LFuzzySet L X) :
    H (⨅ k, f k) = ⨅ k, H (f k) := by
  rw [iInf, H.map_sInf, iInf, ← Set.range_comp]
  rfl

/-- Equivariance of a lower transformation system under left `F`-action by constant fuzzy sets. -/
theorem map_const_map₂ (H : LowerTransformSystem X Y F N) (a : L) (f : LFuzzySet L X) :
    H ((LFuzzySet.const a).map₂ F f) = (LFuzzySet.const a).map₂ F (H f) :=
  H.map_const_map₂' a f

/-- Negated singleton-characteristic top characterization for a lower transformation system. -/
theorem apply_characteristic_eq_top_iff (H : LowerTransformSystem X Y F N) (x : X) (y : Y) :
    N (H (LFuzzySet.compNeg N (LFuzzySet.characteristic {x})) y) = ⊤ ↔ y = H.indexMap x :=
  H.apply_characteristic_eq_top_iff' x y

/-- Every bundled `LowerTransformSystem` satisfies `IsLowerTransformSystem`. -/
theorem isLowerTransformSystem (H : LowerTransformSystem X Y F N) :
    IsLowerTransformSystem F N H.indexMap H :=
  ⟨H.nonempty_codomain, H.surjective_indexMap, H.map_sInf, H.map_const_map₂,
    H.apply_characteristic_eq_top_iff⟩

/-- Bundle a map satisfying `IsLowerTransformSystem` into a `LowerTransformSystem`. -/
def ofIsLowerTransformSystem {v : X → Y} {H : LFuzzySet L X → LFuzzySet L Y}
    (h : IsLowerTransformSystem F N v H) : LowerTransformSystem X Y F N where
  indexMap := v
  toFun := H
  nonempty_codomain' := h.1
  surjective_indexMap' := h.2.1
  map_sInf' := h.2.2.1
  map_const_map₂' := h.2.2.2.1
  apply_characteristic_eq_top_iff' := h.2.2.2.2

@[simp, grind =]
lemma ofIsLowerTransformSystem_apply {v : X → Y} {H : LFuzzySet L X → LFuzzySet L Y}
    (h : IsLowerTransformSystem F N v H) (f : LFuzzySet L X) :
    ofIsLowerTransformSystem h f = H f := rfl

@[simp, grind =]
lemma ofIsLowerTransformSystem_indexMap {v : X → Y} {H : LFuzzySet L X → LFuzzySet L Y}
    (h : IsLowerTransformSystem F N v H) :
    (ofIsLowerTransformSystem h).indexMap = v := rfl

/-- Construct the lower transformation system `(X, Y, P.indexMap, directLowerGroupingMap P η N)`
associated to an $L$-fuzzy partition `P`, an `EP`-grouping map `η`, and an involutive lattice
negator `N`. -/
noncomputable def ofDirectLowerGrouping (P : LFuzzyPartition L X Y) [Nonempty Y]
    {η : GroupingMap L} (hep : η.IsEP) {N : LatticeNegator L} (hN : N.IsInvolutive) :
    LowerTransformSystem X Y η N where
  indexMap := P.indexMap
  toFun := directLowerGroupingMap P η N
  nonempty_codomain' := ‹Nonempty Y›
  surjective_indexMap' := P.surjective_indexMap
  map_sInf' S := by
    exact map_sInf_of_map_iInf (directLowerGroupingMap P η N) (fun T ↦ by
      ext y
      simp only [directLowerGroupingMap_apply, LFuzzySet.iInf_apply, directLowerGrouping_iInf]) S
  map_const_map₂' a f := by
    ext y
    exact directLowerGrouping_map₂_const P hep N a f y
  apply_characteristic_eq_top_iff' x y := by
    rw [directLowerGroupingMap_apply, directLowerGroupingComp_neg_characteristic, hN.eq_top_iff,
      η.eq_bot_iff, and_iff_left rfl, hN.eq_bot_iff, ← LFuzzySet.mem_core_iff,
      P.mem_core_iff_indexMap_eq, eq_comm]

@[simp, grind =]
lemma ofDirectLowerGrouping_apply (P : LFuzzyPartition L X Y) [Nonempty Y]
    {η : GroupingMap L} (hep : η.IsEP) {N : LatticeNegator L} (hN : N.IsInvolutive)
    (f : LFuzzySet L X) :
    ofDirectLowerGrouping P hep hN f = directLowerGroupingMap P η N f := rfl

@[simp, grind =]
lemma ofDirectLowerGrouping_indexMap (P : LFuzzyPartition L X Y) [Nonempty Y]
    {η : GroupingMap L} (hep : η.IsEP) {N : LatticeNegator L} (hN : N.IsInvolutive) :
    (ofDirectLowerGrouping P hep hN).indexMap = P.indexMap := rfl

/-- Construct the lower transformation system `(X, Y, P.indexMap, directLowerResidMap P θ)`
associated to an $L$-fuzzy partition `P` and an `EP`-overlap map `θ` whose induced negator is
involutive. -/
noncomputable def ofDirectLowerResid (P : LFuzzyPartition L X Y) [Nonempty Y]
    {θ : OverlapMap L} (hep : θ.IsEP) (hN : θ.inducedNegator.IsInvolutive) :
    LowerTransformSystem X Y θ.resid θ.inducedNegator where
  indexMap := P.indexMap
  toFun := directLowerResidMap P θ
  nonempty_codomain' := ‹Nonempty Y›
  surjective_indexMap' := P.surjective_indexMap
  map_sInf' S := by
    exact map_sInf_of_map_iInf (directLowerResidMap P θ) (fun T ↦ by
      ext y
      simp only [directLowerResidMap_apply, LFuzzySet.iInf_apply, directLowerResid_iInf]) S
  map_const_map₂' a f := by
    ext y
    exact directLowerResid_map₂_const P hep a f y
  apply_characteristic_eq_top_iff' x y := by
    rw [directLowerResidMap_apply, directLowerResidComp_neg_characteristic,
      ← θ.inducedNegator_apply, hN (P y x), ← LFuzzySet.mem_core_iff,
      P.mem_core_iff_indexMap_eq, eq_comm]

@[simp, grind =]
lemma ofDirectLowerResid_apply (P : LFuzzyPartition L X Y) [Nonempty Y]
    {θ : OverlapMap L} (hep : θ.IsEP) (hN : θ.inducedNegator.IsInvolutive)
    (f : LFuzzySet L X) :
    ofDirectLowerResid P hep hN f = directLowerResidMap P θ f := rfl

@[simp, grind =]
lemma ofDirectLowerResid_indexMap (P : LFuzzyPartition L X Y) [Nonempty Y]
    {θ : OverlapMap L} (hep : θ.IsEP) (hN : θ.inducedNegator.IsInvolutive) :
    (ofDirectLowerResid P hep hN).indexMap = P.indexMap := rfl

end LowerTransformSystem

end TransformationSystemDefs

section IdentityTransformSystems

variable {L : Type*} [CompleteLattice L]

/-- The identity $L$-fuzzy upper transformation system `(X, X, id, id)` on a nonempty set `X`
over a nontrivial complete lattice `L`. -/
def UpperTransformSystem.id (X : Type*) [Nonempty X] [Nontrivial L] (F : L → L → L) :
    UpperTransformSystem X X F where
  indexMap := _root_.id
  toFun := _root_.id
  nonempty_codomain' := ‹Nonempty X›
  surjective_indexMap' := Function.surjective_id
  map_sSup' S := by simp
  map_const_map₂' _ _ := rfl
  apply_characteristic_eq_top_iff' x y := by
    by_cases h : y = x
    · subst h
      simp
    · rw [_root_.id, LFuzzySet.characteristic_singleton_apply_ne h]
      exact ⟨fun hbt ↦ False.elim (bot_ne_top hbt), fun heq ↦ False.elim (h heq)⟩

@[simp, grind =]
lemma UpperTransformSystem.id_apply (X : Type*) [Nonempty X] [Nontrivial L] (F : L → L → L)
    (f : LFuzzySet L X) : UpperTransformSystem.id X F f = f := rfl

@[simp, grind =]
lemma UpperTransformSystem.id_indexMap (X : Type*) [Nonempty X] [Nontrivial L] (F : L → L → L) :
    (UpperTransformSystem.id X F).indexMap = _root_.id := rfl

/-- The identity $L$-fuzzy lower transformation system `(X, X, id, id)` on a nonempty set `X`
over a nontrivial complete lattice `L` with respect to a lattice negator `N`. -/
def LowerTransformSystem.id (X : Type*) [Nonempty X] [Nontrivial L] (F : L → L → L)
    (N : LatticeNegator L) : LowerTransformSystem X X F N where
  indexMap := _root_.id
  toFun := _root_.id
  nonempty_codomain' := ‹Nonempty X›
  surjective_indexMap' := Function.surjective_id
  map_sInf' S := by simp
  map_const_map₂' _ _ := rfl
  apply_characteristic_eq_top_iff' x y := by
    rw [_root_.id, LFuzzySet.compNeg_apply]
    by_cases h : y = x
    · subst h
      rw [LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton y), N.map_top, N.map_bot]
      exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · rw [LFuzzySet.characteristic_singleton_apply_ne h, N.map_bot, N.map_top]
      exact ⟨fun hbt ↦ False.elim (bot_ne_top hbt), fun heq ↦ False.elim (h heq)⟩

@[simp, grind =]
lemma LowerTransformSystem.id_apply (X : Type*) [Nonempty X] [Nontrivial L] (F : L → L → L)
    (N : LatticeNegator L) (f : LFuzzySet L X) :
    LowerTransformSystem.id X F N f = f := rfl

@[simp, grind =]
lemma LowerTransformSystem.id_indexMap (X : Type*) [Nonempty X] [Nontrivial L] (F : L → L → L)
    (N : LatticeNegator L) :
    (LowerTransformSystem.id X F N).indexMap = _root_.id := rfl

end IdentityTransformSystems

section DecompositionIdentities

variable {L X : Type*} [CompleteLattice L]

/-- Singleton-characteristic join decomposition of an $L$-fuzzy set `f` under an overlap map `θ`
with neutral element `⊤`: `f = ⨆ x, θ(f x, characteristic {x})`. -/
theorem eq_iSup_map₂_characteristic_of_hasNeutralOne {θ : OverlapMap L} (h1 : θ.HasNeutralOne)
    (f : LFuzzySet L X) :
    f = ⨆ x : X, (LFuzzySet.const (f x)).map₂ θ (LFuzzySet.characteristic {x}) := by
  ext y
  rw [LFuzzySet.iSup_apply]
  refine le_antisymm ?_ (iSup_le fun x ↦ ?_)
  · refine le_iSup_of_le y ?_
    rw [LFuzzySet.map₂_apply, LFuzzySet.const_apply,
      LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton y), h1.apply_top]
  · by_cases hy : y = x
    · subst hy
      rw [LFuzzySet.map₂_apply, LFuzzySet.const_apply,
        LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton y), h1.apply_top]
    · rw [LFuzzySet.map₂_apply, LFuzzySet.const_apply,
        LFuzzySet.characteristic_singleton_apply_ne hy, θ.bot_right]
      exact bot_le

/-- Singleton-characteristic meet decomposition of an $L$-fuzzy set `f` under a grouping map `η`
with neutral element `⊥` and a lattice negator `N`:
`f = ⨅ x, η(f x, compNeg N (characteristic {x}))`. -/
theorem eq_iInf_map₂_neg_characteristic_of_hasNeutralZero {η : GroupingMap L}
    (h0 : η.HasNeutralZero) (N : LatticeNegator L) (f : LFuzzySet L X) :
    f = ⨅ x : X, (LFuzzySet.const (f x)).map₂ η
      (LFuzzySet.compNeg N (LFuzzySet.characteristic {x})) := by
  ext y
  rw [LFuzzySet.iInf_apply]
  refine le_antisymm (le_iInf fun x ↦ ?_) ?_
  · by_cases hy : y = x
    · subst hy
      rw [LFuzzySet.map₂_apply, LFuzzySet.const_apply, LFuzzySet.compNeg_apply,
        LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton y), N.map_top, h0.apply_bot]
    · rw [LFuzzySet.map₂_apply, LFuzzySet.const_apply, LFuzzySet.compNeg_apply,
        LFuzzySet.characteristic_singleton_apply_ne hy, N.map_bot, η.top_right]
      exact le_top
  · refine iInf_le_of_le y ?_
    rw [LFuzzySet.map₂_apply, LFuzzySet.const_apply, LFuzzySet.compNeg_apply,
      LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton y), N.map_top, h0.apply_bot]

/-- Singleton-characteristic join decomposition of an $L$-fuzzy set `f` via a co-residual
implicator `η.coResid` whose induced negator is involutive:
`f = ⨆ x, I_η(N_{I_η}(f x), characteristic {x})`. -/
theorem eq_iSup_coResid_inducedNeg_characteristic {η : GroupingMap L}
    (hN : η.inducedNegator.IsInvolutive) (f : LFuzzySet L X) :
    f = ⨆ x : X, (LFuzzySet.const (η.inducedNegator (f x))).map₂ η.coResid
      (LFuzzySet.characteristic {x}) := by
  ext y
  rw [LFuzzySet.iSup_apply]
  refine le_antisymm ?_ (iSup_le fun x ↦ ?_)
  · refine le_iSup_of_le y ?_
    rw [LFuzzySet.map₂_apply, LFuzzySet.const_apply,
      LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton y),
      ← η.inducedNegator_apply, hN (f y)]
  · by_cases hy : y = x
    · subst hy
      rw [LFuzzySet.map₂_apply, LFuzzySet.const_apply,
        LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton y),
        ← η.inducedNegator_apply, hN (f y)]
    · rw [LFuzzySet.map₂_apply, LFuzzySet.const_apply,
        LFuzzySet.characteristic_singleton_apply_ne hy, η.coResid_bot_right]
      exact bot_le

/-- Singleton-characteristic meet decomposition of an $L$-fuzzy set `f` via a residual implicator
`θ.resid` whose induced negator is involutive:
`f = ⨅ x, I_θ(N_{I_θ}(f x), compNeg N_{I_θ} (characteristic {x}))`. -/
theorem eq_iInf_resid_inducedNeg_characteristic {θ : OverlapMap L}
    (hN : θ.inducedNegator.IsInvolutive) (f : LFuzzySet L X) :
    f = ⨅ x : X, (LFuzzySet.const (θ.inducedNegator (f x))).map₂ θ.resid
      (LFuzzySet.compNeg θ.inducedNegator (LFuzzySet.characteristic {x})) := by
  ext y
  rw [LFuzzySet.iInf_apply]
  refine le_antisymm (le_iInf fun x ↦ ?_) ?_
  · by_cases hy : y = x
    · subst hy
      rw [LFuzzySet.map₂_apply, LFuzzySet.const_apply, LFuzzySet.compNeg_apply,
        LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton y),
        θ.inducedNegator.map_top, ← θ.inducedNegator_apply, hN (f y)]
    · rw [LFuzzySet.map₂_apply, LFuzzySet.const_apply, LFuzzySet.compNeg_apply,
        LFuzzySet.characteristic_singleton_apply_ne hy, θ.inducedNegator.map_bot,
        θ.resid_top_right]
      exact le_top
  · refine iInf_le_of_le y ?_
    rw [LFuzzySet.map₂_apply, LFuzzySet.const_apply, LFuzzySet.compNeg_apply,
      LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton y),
      θ.inducedNegator.map_top, ← θ.inducedNegator_apply, hN (f y)]

end DecompositionIdentities

section PartitionCharacterizations

variable {L X Y : Type*} [CompleteLattice L]

/-- Any upper transformation system `U` with respect to an overlap map `θ` having neutral element
`⊤` is represented by `directUpperOverlapMap P θ` on the canonical partition
`P y x = U (characteristic {x}) y` (without requiring `θ.IsEP`). -/
private lemma exists_partition_of_isUpperTransformSystem_overlap {θ : OverlapMap L}
    (h1 : θ.HasNeutralOne) {u : X → Y} {U : LFuzzySet L X → LFuzzySet L Y}
    (hU : IsUpperTransformSystem θ u U) :
    ∃ P : LFuzzyPartition L X Y,
      (∀ x y, u x = y ↔ x ∈ (P y).core) ∧ U = directUpperOverlapMap P θ := by
  let S := UpperTransformSystem.ofIsUpperTransformSystem hU
  let P : LFuzzyPartition L X Y :=
    partitionOfCoreEq hU.2.1 (fun y ↦ ⟨fun x ↦ U (LFuzzySet.characteristic {x}) y⟩) hU.2.2.2.2
  refine ⟨P, fun x y ↦ ?_, ?_⟩
  · change u x = y ↔ U (LFuzzySet.characteristic {x}) y = ⊤
    exact ⟨fun h ↦ (hU.2.2.2.2 x y).mpr h.symm, fun h ↦ ((hU.2.2.2.2 x y).mp h).symm⟩
  · ext f y
    rw [directUpperOverlapMap_apply, directUpperOverlapComp_def]
    have hstep (x : X) :
        θ (P y x) (f x) =
          S ((LFuzzySet.const (f x)).map₂ θ (LFuzzySet.characteristic {x})) y := by
      change θ (U (LFuzzySet.characteristic {x}) y) (f x) = _
      rw [θ.comm, S.map_const_map₂]
      rfl
    simp_rw [hstep, ← LFuzzySet.iSup_apply, ← S.map_iSup]
    conv_lhs => rw [eq_iSup_map₂_characteristic_of_hasNeutralOne h1 f]
    rfl

/-- Axiomatic characterization of direct `θ`-upper $F$-transforms: for an `EP`-overlap map `θ`
with neutral element `⊤` and a nonempty codomain `Y`, `(X, Y, u, U)` is an $L$-fuzzy upper
transformation system with respect to `θ` if and only if `U = directUpperOverlapMap P θ` for an
$L$-fuzzy partition `P` indexed by `Y` whose cores induce `u`. -/
theorem isUpperTransformSystem_overlap_iff_exists_partition [Nonempty Y] {θ : OverlapMap L}
    (h1 : θ.HasNeutralOne) (hep : θ.IsEP) (u : X → Y) (U : LFuzzySet L X → LFuzzySet L Y) :
    IsUpperTransformSystem θ u U ↔
      ∃ P : LFuzzyPartition L X Y,
        (∀ x y, u x = y ↔ x ∈ (P y).core) ∧ U = directUpperOverlapMap P θ := by
  refine ⟨exists_partition_of_isUpperTransformSystem_overlap h1, ?_⟩
  rintro ⟨P, hcore, rfl⟩
  have hu : u = P.indexMap := funext fun x ↦
    (hcore x (P.indexMap x)).mpr (P.mem_core_indexMap x)
  subst hu
  exact (UpperTransformSystem.ofDirectUpperOverlap P hep).isUpperTransformSystem

/-- Any upper transformation system `U` with respect to `η.coResid` for an `EP`-grouping map `η`
with involutive induced negator is represented by `directUpperCoResidMap P η η.inducedNegator`. -/
private lemma exists_partition_of_isUpperTransformSystem_coResid {η : GroupingMap L}
    (hep : η.IsEP) (hN : η.inducedNegator.IsInvolutive) {u : X → Y}
    {U : LFuzzySet L X → LFuzzySet L Y} (hU : IsUpperTransformSystem η.coResid u U) :
    ∃ P : LFuzzyPartition L X Y,
      (∀ x y, u x = y ↔ x ∈ (P y).core) ∧
        U = directUpperCoResidMap P η η.inducedNegator := by
  let S := UpperTransformSystem.ofIsUpperTransformSystem hU
  let P : LFuzzyPartition L X Y :=
    partitionOfCoreEq hU.2.1 (fun y ↦ ⟨fun x ↦ U (LFuzzySet.characteristic {x}) y⟩) hU.2.2.2.2
  refine ⟨P, fun x y ↦ ?_, ?_⟩
  · change u x = y ↔ U (LFuzzySet.characteristic {x}) y = ⊤
    exact ⟨fun h ↦ (hU.2.2.2.2 x y).mpr h.symm, fun h ↦ ((hU.2.2.2.2 x y).mp h).symm⟩
  · ext f y
    rw [directUpperCoResidMap_apply, directUpperCoResidComp_def]
    have hstep (x : X) :
        η.coResid (η.inducedNegator (P y x)) (f x) =
          S ((LFuzzySet.const (η.inducedNegator (f x))).map₂ η.coResid
            (LFuzzySet.characteristic {x})) y := by
      have hcontra :
          η.coResid (η.inducedNegator (P y x)) (f x) =
            η.coResid (η.inducedNegator (f x)) (P y x) := by
        conv_lhs => rw [← hN (f x), η.inducedNegator_apply (η.inducedNegator (f x))]
        rw [η.isEP_coResid_iff.mpr hep,
          ← η.inducedNegator_apply (η.inducedNegator (P y x)), hN (P y x)]
      rw [hcontra, S.map_const_map₂]
      rfl
    simp_rw [hstep, ← LFuzzySet.iSup_apply, ← S.map_iSup]
    conv_lhs => rw [eq_iSup_coResid_inducedNeg_characteristic hN f]
    rfl

/-- Axiomatic characterization of direct `I_η`-upper $F$-transforms: for an `EP`-grouping map `η`
with involutive induced negator and a nonempty codomain `Y`, `(X, Y, u, U)` is an $L$-fuzzy upper
transformation system with respect to `η.coResid` if and only if
`U = directUpperCoResidMap P η η.inducedNegator` for an $L$-fuzzy partition `P` indexed by `Y`
whose cores induce `u`. -/
theorem isUpperTransformSystem_coResid_iff_exists_partition [Nonempty Y] {η : GroupingMap L}
    (hep : η.IsEP) (hN : η.inducedNegator.IsInvolutive) (u : X → Y)
    (U : LFuzzySet L X → LFuzzySet L Y) :
    IsUpperTransformSystem η.coResid u U ↔
      ∃ P : LFuzzyPartition L X Y,
        (∀ x y, u x = y ↔ x ∈ (P y).core) ∧
          U = directUpperCoResidMap P η η.inducedNegator := by
  refine ⟨exists_partition_of_isUpperTransformSystem_coResid hep hN, ?_⟩
  rintro ⟨P, hcore, rfl⟩
  have hu : u = P.indexMap := funext fun x ↦
    (hcore x (P.indexMap x)).mpr (P.mem_core_indexMap x)
  subst hu
  exact (UpperTransformSystem.ofDirectUpperCoResid P hep hN).isUpperTransformSystem

/-- Axiomatic characterization of direct `η`-lower $F$-transforms: for an `EP`-grouping map `η`
with neutral element `⊥`, an involutive lattice negator `N`, and a nonempty codomain `Y`,
`(X, Y, v, H)` is an $L$-fuzzy lower transformation system with respect to `η` and `N` if and only
if `H = directLowerGroupingMap P η N` for an $L$-fuzzy partition `P` indexed by `Y` whose cores
induce `v`. -/
theorem isLowerTransformSystem_grouping_iff_exists_partition [Nonempty Y] {η : GroupingMap L}
    (h0 : η.HasNeutralZero) (hep : η.IsEP) {N : LatticeNegator L} (hN : N.IsInvolutive)
    (v : X → Y) (H : LFuzzySet L X → LFuzzySet L Y) :
    IsLowerTransformSystem η N v H ↔
      ∃ P : LFuzzyPartition L X Y,
        (∀ x y, v x = y ↔ x ∈ (P y).core) ∧ H = directLowerGroupingMap P η N := by
  refine ⟨fun hH ↦ ?_, ?_⟩
  · let S := LowerTransformSystem.ofIsLowerTransformSystem hH
    let P : LFuzzyPartition L X Y :=
      partitionOfCoreEq hH.2.1
        (fun y ↦ ⟨fun x ↦ N (H (LFuzzySet.compNeg N (LFuzzySet.characteristic {x})) y)⟩)
        hH.2.2.2.2
    refine ⟨P, fun x y ↦ ?_, ?_⟩
    · change v x = y ↔ N (H (LFuzzySet.compNeg N (LFuzzySet.characteristic {x})) y) = ⊤
      exact ⟨fun h ↦ (hH.2.2.2.2 x y).mpr h.symm, fun h ↦ ((hH.2.2.2.2 x y).mp h).symm⟩
    · ext f y
      rw [directLowerGroupingMap_apply, directLowerGroupingComp_def]
      have hstep (x : X) :
          η (N (P y x)) (f x) =
            S ((LFuzzySet.const (f x)).map₂ η
              (LFuzzySet.compNeg N (LFuzzySet.characteristic {x}))) y := by
        change η (N (N (H (LFuzzySet.compNeg N (LFuzzySet.characteristic {x})) y))) (f x) = _
        rw [hN _, η.comm, S.map_const_map₂]
        rfl
      simp_rw [hstep, ← LFuzzySet.iInf_apply, ← S.map_iInf]
      conv_lhs => rw [eq_iInf_map₂_neg_characteristic_of_hasNeutralZero h0 N f]
      rfl
  · rintro ⟨P, hcore, rfl⟩
    have hv : v = P.indexMap := funext fun x ↦
      (hcore x (P.indexMap x)).mpr (P.mem_core_indexMap x)
    subst hv
    exact (LowerTransformSystem.ofDirectLowerGrouping P hep hN).isLowerTransformSystem

/-- Axiomatic characterization of direct `I_θ`-lower $F$-transforms: for an `EP`-overlap map `θ`
with involutive induced negator and a nonempty codomain `Y`, `(X, Y, v, H)` is an $L$-fuzzy lower
transformation system with respect to `θ.resid` and `θ.inducedNegator` if and only if
`H = directLowerResidMap P θ` for an $L$-fuzzy partition `P` indexed by `Y` whose cores induce
`v`. -/
theorem isLowerTransformSystem_resid_iff_exists_partition [Nonempty Y] {θ : OverlapMap L}
    (hep : θ.IsEP) (hN : θ.inducedNegator.IsInvolutive) (v : X → Y)
    (H : LFuzzySet L X → LFuzzySet L Y) :
    IsLowerTransformSystem θ.resid θ.inducedNegator v H ↔
      ∃ P : LFuzzyPartition L X Y,
        (∀ x y, v x = y ↔ x ∈ (P y).core) ∧ H = directLowerResidMap P θ := by
  refine ⟨fun hH ↦ ?_, ?_⟩
  · let S := LowerTransformSystem.ofIsLowerTransformSystem hH
    let P : LFuzzyPartition L X Y :=
      partitionOfCoreEq hH.2.1
        (fun y ↦ ⟨fun x ↦ θ.inducedNegator
          (H (LFuzzySet.compNeg θ.inducedNegator (LFuzzySet.characteristic {x})) y)⟩)
        hH.2.2.2.2
    refine ⟨P, fun x y ↦ ?_, ?_⟩
    · change v x = y ↔ θ.inducedNegator
        (H (LFuzzySet.compNeg θ.inducedNegator (LFuzzySet.characteristic {x})) y) = ⊤
      exact ⟨fun h ↦ (hH.2.2.2.2 x y).mpr h.symm, fun h ↦ ((hH.2.2.2.2 x y).mp h).symm⟩
    · ext f y
      rw [directLowerResidMap_apply, directLowerResidComp_def]
      have hstep (x : X) :
          θ.resid (P y x) (f x) =
            S ((LFuzzySet.const (θ.inducedNegator (f x))).map₂ θ.resid
              (LFuzzySet.compNeg θ.inducedNegator (LFuzzySet.characteristic {x}))) y := by
        let hy : L := H (LFuzzySet.compNeg θ.inducedNegator (LFuzzySet.characteristic {x})) y
        have hcontra :
            θ.resid (θ.inducedNegator hy) (f x) = θ.resid (θ.inducedNegator (f x)) hy := by
          conv_lhs => rw [← hN (f x), θ.inducedNegator_apply (θ.inducedNegator (f x))]
          rw [θ.isEP_resid_iff.mpr hep,
            ← θ.inducedNegator_apply (θ.inducedNegator hy), hN hy]
        change θ.resid (θ.inducedNegator hy) (f x) = _
        rw [hcontra, S.map_const_map₂]
        rfl
      simp_rw [hstep, ← LFuzzySet.iInf_apply, ← S.map_iInf]
      conv_lhs => rw [eq_iInf_resid_inducedNeg_characteristic hN f]
      rfl
  · rintro ⟨P, hcore, rfl⟩
    have hv : v = P.indexMap := funext fun x ↦
      (hcore x (P.indexMap x)).mpr (P.mem_core_indexMap x)
    subst hv
    exact (LowerTransformSystem.ofDirectLowerResid P hep hN).isLowerTransformSystem

end PartitionCharacterizations

section CommonPartitionDuality

variable {L X Y : Type*} [CompleteLattice L]

/-- Common-partition duality characterization for `θ`-upper and `η`-lower transformation systems:
when `θ` and `η` are dual with respect to an involutive lattice negator `N` and `θ` has neutral
element `⊤`, an upper system `U` for `θ` and a lower system `H` for `η` and `N` arise from a common
$L$-fuzzy partition `P` if and only if `U` and `H` are De Morgan dual under `N`. -/
theorem exists_common_partition_overlap_grouping_iff
    {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L}
    (hN : N.IsInvolutive) (hd : IsDualOverlapGrouping θ η N) (h1 : θ.HasNeutralOne)
    (U : UpperTransformSystem X Y θ) (H : LowerTransformSystem X Y η N) :
    (∃ P : LFuzzyPartition L X Y,
      ⇑U = directUpperOverlapMap P θ ∧ ⇑H = directLowerGroupingMap P η N) ↔
    (∀ f : LFuzzySet L X,
      U f = LFuzzySet.compNeg N (H (LFuzzySet.compNeg N f)) ∧
      H f = LFuzzySet.compNeg N (U (LFuzzySet.compNeg N f))) := by
  refine ⟨?_, fun hdual ↦ ?_⟩
  · rintro ⟨P, hU, hH⟩ f
    rw [hU, hH]
    refine ⟨?_, ?_⟩ <;> ext y
    · exact directUpperOverlap_eq_neg_directLowerGrouping_neg P hN hd f y
    · exact directLowerGrouping_eq_neg_directUpperOverlap_neg P hN hd f y
  · obtain ⟨P, -, hUP⟩ :=
      exists_partition_of_isUpperTransformSystem_overlap h1 U.isUpperTransformSystem
    refine ⟨P, hUP, ?_⟩
    ext f y
    have hHf := congrArg (fun g : LFuzzySet L Y ↦ g y) (hdual f).2
    rw [LFuzzySet.compNeg_apply, hUP, directUpperOverlapMap_apply] at hHf
    rw [hHf, directLowerGroupingMap_apply,
      directLowerGrouping_eq_neg_directUpperOverlap_neg P hN hd f y]

/-- Common-partition duality characterization for `I_η`-upper and `I_θ`-lower transformation
systems: when `θ` and `η` are dual with respect to an involutive lattice negator `N` and
`η.inducedNegator` is involutive, an upper system `U` for `η.coResid` and a lower system `H` for
`θ.resid` and `N` arise from a common $L$-fuzzy partition `P` if and only if `U` and `H` are
De Morgan dual under `N`. -/
theorem exists_common_partition_coResid_resid_iff
    {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L}
    (hN : N.IsInvolutive) (hd : IsDualOverlapGrouping θ η N)
    (hN_ind : η.inducedNegator.IsInvolutive)
    (U : UpperTransformSystem X Y η.coResid) (H : LowerTransformSystem X Y θ.resid N) :
    (∃ P : LFuzzyPartition L X Y,
      ⇑U = directUpperCoResidMap P η N ∧ ⇑H = directLowerResidMap P θ) ↔
    (∀ f : LFuzzySet L X,
      U f = LFuzzySet.compNeg N (H (LFuzzySet.compNeg N f)) ∧
      H f = LFuzzySet.compNeg N (U (LFuzzySet.compNeg N f))) := by
  have hall : ∀ u : L, u = ⊥ ∨ u = ⊤ := η.isInvolutive_inducedNegator_iff.mp hN_ind
  have hep : η.IsEP := fun u v w ↦ by
    rcases hall u with rfl | rfl <;> rcases hall v with rfl | rfl <;>
      rcases hall w with rfl | rfl <;> simp
  have hNeq : (N : L → L) = η.inducedNegator := funext fun u ↦ by
    rcases hall u with rfl | rfl <;> simp
  refine ⟨?_, fun hdual ↦ ?_⟩
  · rintro ⟨P, hU, hH⟩ f
    rw [hU, hH]
    refine ⟨?_, ?_⟩ <;> ext y
    · exact directUpperCoResid_eq_neg_directLowerResid_neg P hN hd f y
    · exact directLowerResid_eq_neg_directUpperCoResid_neg P hN hd f y
  · obtain ⟨P, -, hUP⟩ :=
      exists_partition_of_isUpperTransformSystem_coResid hep hN_ind U.isUpperTransformSystem
    rw [← hNeq] at hUP
    refine ⟨P, hUP, ?_⟩
    ext f y
    have hHf := congrArg (fun g : LFuzzySet L Y ↦ g y) (hdual f).2
    rw [LFuzzySet.compNeg_apply, hUP, directUpperCoResidMap_apply] at hHf
    rw [hHf, directLowerResidMap_apply,
      directLowerResid_eq_neg_directUpperCoResid_neg P hN hd f y]

/-- Common-partition duality characterization for `θ`-upper and `I_θ`-lower transformation systems
under involutivity of `θ.inducedNegator`. -/
theorem exists_common_partition_overlap_resid_iff {θ : OverlapMap L}
    (hN : θ.inducedNegator.IsInvolutive)
    (U : UpperTransformSystem X Y θ) (H : LowerTransformSystem X Y θ.resid θ.inducedNegator) :
    (∃ P : LFuzzyPartition L X Y,
      ⇑U = directUpperOverlapMap P θ ∧ ⇑H = directLowerResidMap P θ) ↔
    (∀ f : LFuzzySet L X,
      U f = LFuzzySet.compNeg θ.inducedNegator (H (LFuzzySet.compNeg θ.inducedNegator f)) ∧
      H f = LFuzzySet.compNeg θ.inducedNegator (U (LFuzzySet.compNeg θ.inducedNegator f))) := by
  have hall : ∀ u : L, u = ⊥ ∨ u = ⊤ := θ.isInvolutive_inducedNegator_iff.mp hN
  have h1 : θ.HasNeutralOne := fun u ↦ by rcases hall u with rfl | rfl <;> simp
  refine ⟨?_, fun hdual ↦ ?_⟩
  · rintro ⟨P, hU, hH⟩ f
    rw [hU, hH]
    refine ⟨?_, ?_⟩ <;> ext y
    · exact directUpperOverlap_eq_inducedNeg_directLowerResid P hN f y
    · exact directLowerResid_eq_inducedNeg_directUpperOverlap P hN f y
  · obtain ⟨P, -, hUP⟩ :=
      exists_partition_of_isUpperTransformSystem_overlap h1 U.isUpperTransformSystem
    refine ⟨P, hUP, ?_⟩
    ext f y
    have hHf := congrArg (fun g : LFuzzySet L Y ↦ g y) (hdual f).2
    rw [LFuzzySet.compNeg_apply, hUP, directUpperOverlapMap_apply] at hHf
    rw [hHf, directLowerResidMap_apply,
      directLowerResid_eq_inducedNeg_directUpperOverlap P hN f y]

/-- Common-partition duality characterization for `I_η`-upper and `η`-lower transformation systems
under involutivity of `η.inducedNegator`. -/
theorem exists_common_partition_coResid_grouping_iff {η : GroupingMap L}
    (hN : η.inducedNegator.IsInvolutive)
    (U : UpperTransformSystem X Y η.coResid)
    (H : LowerTransformSystem X Y η η.inducedNegator) :
    (∃ P : LFuzzyPartition L X Y,
      ⇑U = directUpperCoResidMap P η η.inducedNegator ∧
      ⇑H = directLowerGroupingMap P η η.inducedNegator) ↔
    (∀ f : LFuzzySet L X,
      U f = LFuzzySet.compNeg η.inducedNegator (H (LFuzzySet.compNeg η.inducedNegator f)) ∧
      H f = LFuzzySet.compNeg η.inducedNegator (U (LFuzzySet.compNeg η.inducedNegator f))) := by
  have hall : ∀ u : L, u = ⊥ ∨ u = ⊤ := η.isInvolutive_inducedNegator_iff.mp hN
  have hep : η.IsEP := fun u v w ↦ by
    rcases hall u with rfl | rfl <;> rcases hall v with rfl | rfl <;>
      rcases hall w with rfl | rfl <;> simp
  refine ⟨?_, fun hdual ↦ ?_⟩
  · rintro ⟨P, hU, hH⟩ f
    rw [hU, hH]
    refine ⟨?_, ?_⟩ <;> ext y
    · exact directUpperCoResid_eq_inducedNeg_directLowerGrouping P hN f y
    · exact directLowerGrouping_eq_inducedNeg_directUpperCoResid P hN f y
  · obtain ⟨P, -, hUP⟩ :=
      exists_partition_of_isUpperTransformSystem_coResid hep hN U.isUpperTransformSystem
    refine ⟨P, hUP, ?_⟩
    ext f y
    have hHf := congrArg (fun g : LFuzzySet L Y ↦ g y) (hdual f).2
    rw [LFuzzySet.compNeg_apply, hUP, directUpperCoResidMap_apply] at hHf
    rw [hHf, directLowerGroupingMap_apply,
      directLowerGrouping_eq_inducedNeg_directUpperCoResid P hN f y]

end CommonPartitionDuality

end Papers.arxiv_2301_12894
