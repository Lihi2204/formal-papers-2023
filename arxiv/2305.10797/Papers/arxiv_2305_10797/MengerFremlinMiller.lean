module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozef Chaber, Roman Pol, "A remark on
   Fremlin-Miller theorem concerning the Menger property and Michael concentrated sets",
   arXiv:2305.10797 (v1), https://arxiv.org/abs/2305.10797v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.SelectionPrinciples.BaireCardinals
public import PaperLib.Topology.SelectionPrinciples.Basic
public import PaperLib.Topology.SelectionPrinciples.StarSelection
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Compactness.SigmaCompact

import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Pairing
import Mathlib.SetTheory.Ordinal.Basic

universe u

/-!
# The Menger Property, Fremlin--Miller Theorem, and Scales in $\mathbb{N}^{\mathbb{N}}$

Formalizes the Menger covering property for topological spaces, its basic permanence properties
(subsingletons, countable spaces, continuous surjective images, closed subspaces, countable unions,
and $\sigma$-compact spaces), the Fremlin--Miller theorem that every Lindelöf space of cardinality
strictly less than $\mathfrak{d}$ has the Menger property, and the existence of a well-ordered scale
in $\mathbb{N}^{\mathbb{N}}$ under $\mathfrak{b} = \mathfrak{d}$.

## Main declarations

- `Papers.arxiv_2305_10797.IsMengerSpace`: the Menger selection property for sequences of open
  covers (`Topology.IsMengerSpace`).
- `Papers.arxiv_2305_10797.isMengerSpace_iff_hasFinSelection_properOpenCovers`: equivalence with
  $S_{\mathrm{fin}}(\mathcal{O}, \mathcal{O})$ on proper open covers.
- `Papers.arxiv_2305_10797.isMengerSpace_of_mk_lt_dominatingNumber`: the Fremlin--Miller theorem
  (`#Y < Cardinal.lift.{u} Cardinal.dominatingNumber → Topology.IsMengerSpace Y` for
  `[LindelofSpace Y]`).
- `Papers.arxiv_2305_10797.exists_scale_of_boundingNumber_eq_dominatingNumber`: existence of a
  $\le^*$-well-ordered dominating scale indexed by `Cardinal.dominatingNumber.ord.ToType` when
  $\mathfrak{b} = \mathfrak{d}$.

## Source correspondence

- `main.tex` (`arXiv:2305.10797v1`), lines 36--44 (definition of
  the Menger property and Fremlin--Miller theorem) and lines 68--78 ($\le^*$ order,
  $\mathfrak{b}$, $\mathfrak{d}$, and scale existence under $\mathfrak{b} = \mathfrak{d}$).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_10797

open Filter Set Topology

/-! ### The Menger covering property -/

section MengerProperty

/-- Canonical Menger covering property (`Topology.IsMengerSpace`). -/
abbrev IsMengerSpace (Y : Type*) [TopologicalSpace Y] : Prop :=
  Topology.IsMengerSpace Y

/-- Definitional unfolding of `IsMengerSpace`. -/
theorem isMengerSpace_def (Y : Type*) [TopologicalSpace Y] :
    IsMengerSpace Y =
      Topology.HasFinSelection (Topology.openCovers Y) (Topology.openCovers Y) :=
  Topology.isMengerSpace_def Y

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Characterization of `Topology.IsMengerSpace`. -/
theorem isMengerSpace_iff :
    Topology.IsMengerSpace Y ↔
      ∀ 𝒰 : ℕ → Set (Set Y), (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = univ) →
        ∃ 𝒱 : ℕ → Set (Set Y), (∀ n, 𝒱 n ⊆ 𝒰 n ∧ (𝒱 n).Finite) ∧
          ⋃ n, ⋃₀ 𝒱 n = univ := by
  rw [Topology.isMengerSpace_iff, Topology.hasFinSelection_iff]
  simp only [Topology.mem_openCovers_iff]
  constructor
  · intro h 𝒰 h𝒰
    obtain ⟨𝒱, h𝒱, hcov⟩ := h 𝒰 h𝒰
    exact ⟨𝒱, h𝒱, (sUnion_iUnion 𝒱).symm.trans hcov.2⟩
  · intro h 𝒰 h𝒰
    obtain ⟨𝒱, h𝒱, huniv⟩ := h 𝒰 h𝒰
    refine ⟨𝒱, h𝒱, ⟨?_, (sUnion_iUnion 𝒱).trans huniv⟩⟩
    intro U hU
    obtain ⟨n, hn⟩ := mem_iUnion.mp hU
    exact (h𝒰 n).1 U ((h𝒱 n).1 hn)

/-- Equivalence between `Topology.IsMengerSpace Y` and $S_{\mathrm{fin}}(\mathcal{O}, \mathcal{O})$
on proper open covers (`Topology.properOpenCovers Y`). -/
theorem isMengerSpace_iff_hasFinSelection_properOpenCovers :
    Topology.IsMengerSpace Y ↔
      Topology.HasFinSelection (Topology.properOpenCovers Y) (Topology.properOpenCovers Y) := by
  classical
  rw [isMengerSpace_iff, Topology.hasFinSelection_iff]
  constructor
  · intro hM 𝒰 h𝒰
    have hcov : ∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = univ := by
      intro n
      obtain ⟨hopen, hprop⟩ := Topology.mem_properOpenCovers_iff.mp (h𝒰 n)
      exact ⟨hopen, (Topology.isProperCover_iff.mp hprop).1⟩
    obtain ⟨𝒱, h𝒱, huniv⟩ := hM 𝒰 hcov
    refine ⟨𝒱, h𝒱, ?_⟩
    by_cases hU : univ ∈ ⋃ n, 𝒱 n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hU
      exfalso
      exact (Topology.isProperCover_iff.mp
        (Topology.mem_properOpenCovers_iff.mp (h𝒰 n)).2).2 ((h𝒱 n).1 hn)
    · rw [Topology.mem_properOpenCovers_iff]
      refine ⟨?_, Topology.isProperCover_iff.mpr ⟨by rwa [sUnion_iUnion 𝒱], hU⟩⟩
      intro U hU'
      obtain ⟨n, hn⟩ := mem_iUnion.mp hU'
      exact (hcov n).1 U ((h𝒱 n).1 hn)
  · intro hS 𝒰 h𝒰
    by_cases huniv_mem : ∃ n, univ ∈ 𝒰 n
    · obtain ⟨n₀, hn₀⟩ := huniv_mem
      refine ⟨fun n ↦ if n = n₀ then {univ} else ∅, fun n ↦ ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · subst h
          exact ⟨singleton_subset_iff.mpr hn₀, finite_singleton univ⟩
        · exact ⟨empty_subset _, finite_empty⟩
      · apply eq_univ_of_forall fun _ ↦ mem_iUnion.mpr ⟨n₀, ?_⟩
        simp
    · push Not at huniv_mem
      have hprop : ∀ n, 𝒰 n ∈ Topology.properOpenCovers Y := fun n ↦
        Topology.mem_properOpenCovers_iff.mpr
          ⟨(h𝒰 n).1, Topology.isProperCover_iff.mpr ⟨(h𝒰 n).2, huniv_mem n⟩⟩
      obtain ⟨𝒱, h𝒱, huniv⟩ := hS 𝒰 hprop
      have huniv' : ⋃ n, ⋃₀ 𝒱 n = univ := by
        rw [← sUnion_iUnion 𝒱]
        exact (Topology.isProperCover_iff.mp (Topology.mem_properOpenCovers_iff.mp huniv).2).1
      exact ⟨𝒱, h𝒱, huniv'⟩

/-- Every subsingleton topological space (in particular empty and one-point spaces) has the
Menger property. -/
theorem IsMengerSpace.of_subsingleton [Subsingleton Y] : Topology.IsMengerSpace Y := by
  rw [isMengerSpace_iff]
  intro 𝒰 h𝒰
  rcases isEmpty_or_nonempty Y with hempty | ⟨⟨y₀⟩⟩
  · refine ⟨fun _ ↦ ∅, fun _ ↦ ⟨empty_subset _, finite_empty⟩, ?_⟩
    ext y
    exact False.elim (hempty.false y)
  · have hex : ∀ n, ∃ U ∈ 𝒰 n, y₀ ∈ U := by
      intro n
      have hy : y₀ ∈ ⋃₀ 𝒰 n := by rw [(h𝒰 n).2]; trivial
      exact mem_sUnion.mp hy
    choose U hU hyU using hex
    refine ⟨fun n ↦ {U n}, fun n ↦ ⟨singleton_subset_iff.mpr (hU n), finite_singleton _⟩, ?_⟩
    apply eq_univ_of_forall fun y ↦ mem_iUnion.mpr ⟨0, ?_⟩
    rw [Subsingleton.elim y y₀, sUnion_singleton]
    exact hyU 0

/-- Every countable topological space has the Menger property. -/
theorem IsMengerSpace.of_countable [Countable Y] : Topology.IsMengerSpace Y := by
  classical
  rcases isEmpty_or_nonempty Y with hempty | hne
  · exact IsMengerSpace.of_subsingleton
  · obtain ⟨e, he⟩ := exists_surjective_nat Y
    rw [isMengerSpace_iff]
    intro 𝒰 h𝒰
    have hex : ∀ n, ∃ U ∈ 𝒰 n, e n ∈ U := by
      intro n
      have hy : e n ∈ ⋃₀ 𝒰 n := by rw [(h𝒰 n).2]; trivial
      exact mem_sUnion.mp hy
    choose U hU heU using hex
    refine ⟨fun n ↦ {U n}, fun n ↦ ⟨singleton_subset_iff.mpr (hU n), finite_singleton _⟩, ?_⟩
    apply eq_univ_of_forall fun y ↦ ?_
    obtain ⟨n, rfl⟩ := he y
    refine mem_iUnion.mpr ⟨n, ?_⟩
    rw [sUnion_singleton]
    exact heU n

/-- Continuous surjective images of Menger spaces have the Menger property. -/
theorem IsMengerSpace.image {f : Y → Z} (hf : Continuous f) (hsurj : Function.Surjective f)
    (hY : Topology.IsMengerSpace Y) : Topology.IsMengerSpace Z := by
  classical
  rw [isMengerSpace_iff] at hY ⊢
  intro 𝒰 h𝒰
  let 𝒰' : ℕ → Set (Set Y) := fun n ↦ (fun U ↦ f ⁻¹' U) '' 𝒰 n
  have h𝒰' : ∀ n, (∀ V ∈ 𝒰' n, IsOpen V) ∧ ⋃₀ 𝒰' n = univ := by
    intro n
    refine ⟨?_, ?_⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact ((h𝒰 n).1 U hU).preimage hf
    · rw [sUnion_image, ← preimage_sUnion, (h𝒰 n).2, preimage_univ]
  obtain ⟨𝒱', h𝒱', huniv'⟩ := hY 𝒰' h𝒰'
  refine ⟨fun n ↦ {U ∈ 𝒰 n | f ⁻¹' U ∈ 𝒱' n}, fun n ↦ ⟨fun U hU ↦ hU.1, ?_⟩, ?_⟩
  · have himg : (𝒱' n).Finite := (h𝒱' n).2
    have hsub : {U ∈ 𝒰 n | f ⁻¹' U ∈ 𝒱' n} ⊆
        (fun V : Set Y ↦ f '' V) '' 𝒱' n := by
      rintro U ⟨_, hpre⟩
      refine ⟨f ⁻¹' U, hpre, image_preimage_eq U hsurj⟩
    exact (himg.image _).subset hsub
  · apply eq_univ_of_forall fun z ↦ ?_
    obtain ⟨y, rfl⟩ := hsurj z
    have hy : y ∈ ⋃ n, ⋃₀ 𝒱' n := by rw [huniv']; trivial
    obtain ⟨n, V, hV, hyV⟩ := mem_iUnion.mp hy
    obtain ⟨U, hU, rfl⟩ := (h𝒱' n).1 hV
    exact mem_iUnion.mpr ⟨n, mem_sUnion.mpr ⟨U, ⟨hU, hV⟩, hyV⟩⟩

/-- Homeomorphic spaces share the Menger property. -/
theorem Homeomorph.isMengerSpace (e : Y ≃ₜ Z) (hY : Topology.IsMengerSpace Y) :
    Topology.IsMengerSpace Z :=
  (Topology.isMengerSpace_iff_of_homeomorph e).mp hY

/-- Closed subspaces of Menger spaces have the Menger property. -/
theorem IsMengerSpace.of_isClosed {s : Set Y} (hs : IsClosed s) (hY : Topology.IsMengerSpace Y) :
    Topology.IsMengerSpace s := by
  classical
  rw [isMengerSpace_iff] at hY ⊢
  intro 𝒰 h𝒰
  have hex : ∀ (U : Set s), IsOpen U → ∃ W : Set Y, IsOpen W ∧ Subtype.val ⁻¹' W = U :=
    fun _ hU ↦ isOpen_induced_iff.mp hU
  let liftSet : Set s → Set Y := fun U ↦
    if hU : IsOpen U then Classical.choose (hex U hU) else ∅
  have hlift_spec : ∀ {U : Set s} (hU : IsOpen U),
      IsOpen (liftSet U) ∧ Subtype.val ⁻¹' liftSet U = U := by
    intro U hU
    simp only [liftSet, hU, ↓reduceDIte]
    exact Classical.choose_spec (hex U hU)
  let 𝒰' : ℕ → Set (Set Y) := fun n ↦ insert sᶜ (liftSet '' 𝒰 n)
  have h𝒰' : ∀ n, (∀ W ∈ 𝒰' n, IsOpen W) ∧ ⋃₀ 𝒰' n = univ := by
    intro n
    refine ⟨?_, ?_⟩
    · rintro W (rfl | ⟨U, hU, rfl⟩)
      · exact hs.isOpen_compl
      · exact (hlift_spec ((h𝒰 n).1 U hU)).1
    · apply eq_univ_of_forall fun y ↦ ?_
      by_cases hys : y ∈ s
      · have hy' : (⟨y, hys⟩ : s) ∈ ⋃₀ 𝒰 n := by rw [(h𝒰 n).2]; trivial
        obtain ⟨U, hU, hyU⟩ := mem_sUnion.mp hy'
        refine mem_sUnion.mpr ⟨liftSet U, mem_insert_of_mem _ ⟨U, hU, rfl⟩, ?_⟩
        have hpre := (hlift_spec ((h𝒰 n).1 U hU)).2
        change (⟨y, hys⟩ : s) ∈ Subtype.val ⁻¹' liftSet U
        rw [hpre]
        exact hyU
      · exact mem_sUnion.mpr ⟨sᶜ, mem_insert _ _, hys⟩
  obtain ⟨𝒱', h𝒱', huniv'⟩ := hY 𝒰' h𝒰'
  refine ⟨fun n ↦ {U ∈ 𝒰 n | liftSet U ∈ 𝒱' n}, fun n ↦ ⟨fun U hU ↦ hU.1, ?_⟩, ?_⟩
  · have hsub : {U ∈ 𝒰 n | liftSet U ∈ 𝒱' n} ⊆
        (fun W : Set Y ↦ (Subtype.val ⁻¹' W : Set s)) '' 𝒱' n := by
      rintro U ⟨hU, hmem⟩
      exact ⟨liftSet U, hmem, (hlift_spec ((h𝒰 n).1 U hU)).2⟩
    exact ((h𝒱' n).2.image _).subset hsub
  · apply eq_univ_of_forall
    rintro ⟨y, hys⟩
    have hy : y ∈ ⋃ n, ⋃₀ 𝒱' n := huniv'.symm ▸ mem_univ y
    obtain ⟨n, W, hW, hyW⟩ := mem_iUnion.mp hy
    rcases mem_insert_iff.mp ((h𝒱' n).1 hW) with rfl | ⟨U, hU, rfl⟩
    · exact False.elim (hyW hys)
    · refine mem_iUnion.mpr ⟨n, mem_sUnion.mpr ⟨U, ⟨hU, hW⟩, ?_⟩⟩
      have hpre := (hlift_spec ((h𝒰 n).1 U hU)).2
      rw [← hpre]
      exact hyW

/-- Countable unions of Menger subspaces have the Menger property. -/
theorem IsMengerSpace.iUnion {A : ℕ → Set Y} (hA : ∀ k, Topology.IsMengerSpace (A k)) :
    Topology.IsMengerSpace (⋃ k, A k : Set Y) := by
  classical
  simp_rw [isMengerSpace_iff] at hA ⊢
  intro 𝒰 h𝒰
  let res : ∀ k, Set (⋃ i, A i) → Set (A k) := fun k U ↦
    Set.inclusion (subset_iUnion A k) ⁻¹' U
  have hsub_cov : ∀ k, ∃ 𝒲 : ℕ → Set (Set (A k)),
      (∀ m, 𝒲 m ⊆ res k '' 𝒰 (Nat.pair k m) ∧ (𝒲 m).Finite) ∧
      ⋃ m, ⋃₀ 𝒲 m = univ := by
    intro k
    refine hA k (fun m ↦ res k '' 𝒰 (Nat.pair k m)) fun m ↦ ⟨?_, ?_⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact ((h𝒰 (Nat.pair k m)).1 U hU).preimage (continuous_inclusion (subset_iUnion A k))
    · rw [sUnion_image, ← preimage_sUnion, (h𝒰 (Nat.pair k m)).2, preimage_univ]
  choose 𝒲 h𝒲_sub h𝒲_cov using hsub_cov
  let pickU : ∀ k m, Set (A k) → Set (⋃ i, A i) := fun k m V ↦
    if hV : V ∈ res k '' 𝒰 (Nat.pair k m) then Classical.choose hV else univ
  have hpickU_spec : ∀ k m {V : Set (A k)} (hV : V ∈ 𝒲 k m),
      pickU k m V ∈ 𝒰 (Nat.pair k m) ∧ res k (pickU k m V) = V := by
    intro k m V hV
    have hmem : V ∈ res k '' 𝒰 (Nat.pair k m) := (h𝒲_sub k m).1 hV
    simp only [pickU, hmem, ↓reduceDIte]
    exact Classical.choose_spec hmem
  let 𝒱 : ℕ → Set (Set (⋃ i, A i)) := fun n ↦
    (fun V ↦ pickU (Nat.unpair n).1 (Nat.unpair n).2 V) '' 𝒲 (Nat.unpair n).1 (Nat.unpair n).2
  have h𝒱_pair : ∀ k m, (fun V ↦ pickU k m V) '' 𝒲 k m = 𝒱 (Nat.pair k m) := by
    intro k m
    dsimp only [𝒱]
    rw [Nat.unpair_pair]
  refine ⟨𝒱, fun n ↦ ⟨?_, ((h𝒲_sub (Nat.unpair n).1 (Nat.unpair n).2).2.image _)⟩, ?_⟩
  · rintro _ ⟨V, hV, rfl⟩
    have hmem := (hpickU_spec (Nat.unpair n).1 (Nat.unpair n).2 hV).1
    rwa [Nat.pair_unpair] at hmem
  · apply eq_univ_of_forall fun x ↦ ?_
    obtain ⟨k, hxk⟩ := mem_iUnion.mp x.2
    have hx' : (⟨x.1, hxk⟩ : A k) ∈ ⋃ m, ⋃₀ 𝒲 k m := by rw [h𝒲_cov k]; trivial
    obtain ⟨m, V, hV, hxV⟩ := mem_iUnion.mp hx'
    refine mem_iUnion.mpr ⟨Nat.pair k m, mem_sUnion.mpr ⟨pickU k m V, ?_, ?_⟩⟩
    · rw [← h𝒱_pair k m]
      exact ⟨V, hV, rfl⟩
    · have hpre := (hpickU_spec k m hV).2
      change (⟨x.1, hxk⟩ : A k) ∈ res k (pickU k m V)
      rw [hpre]
      exact hxV

/-- Every compact topological space has the Menger property. -/
theorem CompactSpace.isMengerSpace [CompactSpace Y] : Topology.IsMengerSpace Y :=
  Topology.isMengerSpace_of_compactSpace

/-- Every $\sigma$-compact topological space has the Menger property. -/
theorem SigmaCompactSpace.isMengerSpace [SigmaCompactSpace Y] : Topology.IsMengerSpace Y := by
  obtain ⟨K, hK_comp, hK_cov⟩ := SigmaCompactSpace_iff_exists_compact_covering.mp ‹_›
  have hK_menger : ∀ n, Topology.IsMengerSpace (K n) := fun n ↦ by
    have : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hK_comp n)
    exact CompactSpace.isMengerSpace
  have hunion : Topology.IsMengerSpace (⋃ n, K n : Set Y) := IsMengerSpace.iUnion hK_menger
  let e : Y ≃ₜ (⋃ n, K n : Set Y) :=
    (Homeomorph.Set.univ Y).symm.trans (Homeomorph.setCongr hK_cov.symm)
  exact Homeomorph.isMengerSpace e.symm hunion

end MengerProperty

/-! ### The Fremlin--Miller theorem -/

section FremlinMiller

/-- **Fremlin--Miller theorem**: every Lindelöf topological space `Y : Type u` of cardinality
`#Y < Cardinal.lift.{u} Cardinal.dominatingNumber` has the Menger property. -/
theorem isMengerSpace_of_mk_lt_dominatingNumber {Y : Type u} [TopologicalSpace Y]
    [LindelofSpace Y] (hY : Cardinal.mk Y < Cardinal.lift.{u} Cardinal.dominatingNumber) :
    Topology.IsMengerSpace Y := by
  classical
  rcases isEmpty_or_nonempty Y with hempty | hne
  · exact IsMengerSpace.of_subsingleton
  · rw [isMengerSpace_iff]
    intro 𝒰 h𝒰
    have hcnt_sub : ∀ n, ∃ 𝒞 : Set (Set Y), 𝒞 ⊆ 𝒰 n ∧ 𝒞.Countable ∧ ⋃₀ 𝒞 = univ := by
      intro n
      obtain ⟨𝒞, h𝒞_sub, h𝒞_cnt, h𝒞_cov⟩ :=
        isLindelof_univ.elim_countable_subcover_image
          (fun U (hU : U ∈ 𝒰 n) ↦ (h𝒰 n).1 U hU) (by rw [← sUnion_eq_biUnion, (h𝒰 n).2])
      exact ⟨𝒞, h𝒞_sub, h𝒞_cnt, univ_subset_iff.mp (by rwa [sUnion_eq_biUnion])⟩
    choose 𝒞 h𝒞_sub h𝒞_cnt h𝒞_cov using hcnt_sub
    have h𝒞_ne : ∀ n, Nonempty (𝒞 n) := by
      intro n
      obtain ⟨y₀⟩ := hne
      have hy₀ : y₀ ∈ ⋃₀ 𝒞 n := by rw [h𝒞_cov n]; trivial
      obtain ⟨U, hU, _⟩ := mem_sUnion.mp hy₀
      exact ⟨⟨U, hU⟩⟩
    have henum : ∀ n, ∃ e : ℕ → 𝒞 n, Function.Surjective e := fun n ↦
      have : Countable (𝒞 n) := (h𝒞_cnt n).to_subtype
      have := h𝒞_ne n
      exists_surjective_nat (𝒞 n)
    choose e he using henum
    have hex_idx : ∀ (y : Y) (n : ℕ), ∃ k : ℕ, y ∈ (e n k : Set Y) := by
      intro y n
      have hy : y ∈ ⋃₀ 𝒞 n := by rw [h𝒞_cov n]; trivial
      obtain ⟨U, hU, hyU⟩ := mem_sUnion.mp hy
      obtain ⟨k, hk⟩ := he n ⟨U, hU⟩
      exact ⟨k, by rw [hk]; exact hyU⟩
    let f : Y → (ℕ → ℕ) := fun y n ↦ Nat.find (hex_idx y n)
    obtain ⟨g, hg⟩ := Cardinal.exists_frequently_lt_of_mk_lt_dominatingNumber f hY
    refine ⟨fun n ↦ (fun k : Fin (g n) ↦ (e n k : Set Y)) '' univ, fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨k, _, rfl⟩
      exact h𝒞_sub n (e n k).2
    · exact finite_univ.image _
    · apply eq_univ_of_forall fun y ↦ ?_
      obtain ⟨n, hn⟩ := (hg y).exists
      refine mem_iUnion.mpr ⟨n, mem_sUnion.mpr ⟨(e n (f y n) : Set Y), ?_, ?_⟩⟩
      · exact ⟨⟨f y n, hn⟩, mem_univ _, rfl⟩
      · exact Nat.find_spec (hex_idx y n)

end FremlinMiller

/-! ### Existence of a scale in $\mathbb{N}^{\mathbb{N}}$ when $\mathfrak{b} = \mathfrak{d}$ -/

section Scale

/-- When $\mathfrak{b} = \mathfrak{d}$, there exists a dominating family in
$\mathbb{N}^{\mathbb{N}}$ well-ordered by $\le^*$ and indexed by
`Cardinal.dominatingNumber.ord.ToType` (a scale). -/
theorem exists_scale_of_boundingNumber_eq_dominatingNumber
    (hbd : Cardinal.boundingNumber = Cardinal.dominatingNumber) :
    ∃ t : Cardinal.dominatingNumber.ord.ToType → (ℕ → ℕ),
      (∀ {α β : Cardinal.dominatingNumber.ord.ToType},
        α < β → ∀ᶠ n in Filter.atTop, t α n ≤ t β n) ∧
      ∀ s : ℕ → ℕ, ∃ α : Cardinal.dominatingNumber.ord.ToType,
        ∀ᶠ n in Filter.atTop, s n ≤ t α n := by
  classical
  let θ := Cardinal.dominatingNumber.ord
  obtain ⟨D, hD_dom, hD_card⟩ := Cardinal.exists_isDominatingSeq_card_eq_dominatingNumber
  have hθ_card : Cardinal.mk θ.ToType = Cardinal.mk D := by
    rw [Cardinal.mk_ord_toType, hD_card]
  obtain ⟨e⟩ := Cardinal.eq.mp hθ_card
  have h_aleph0_lt_d : Cardinal.aleph0 < Cardinal.dominatingNumber :=
    Cardinal.aleph0_lt_boundingNumber.trans_le Cardinal.boundingNumber_le_dominatingNumber
  have hstep : ∀ (α : θ.ToType) (prev : ∀ β : θ.ToType, β < α → (ℕ → ℕ)),
      ∃ g : ℕ → ℕ,
        (∀ (β : θ.ToType) (hβα : β < α), ∀ᶠ n in Filter.atTop, prev β hβα n ≤ g n) ∧
        ∀ᶠ n in Filter.atTop, (e α : ℕ → ℕ) n ≤ g n := by
    intro α prev
    let ι := Option {β : θ.ToType // β < α}
    let fam : ι → (ℕ → ℕ) := fun x ↦
      match x with
      | none => (e α : ℕ → ℕ)
      | some β => prev β.1 β.2
    have hIio_lt : Cardinal.mk {β : θ.ToType // β < α} < Cardinal.dominatingNumber := by
      open scoped Ordinal in
      have hord : (Cardinal.mk θ.ToType).ord = typeLT θ.ToType := by
        rw [Cardinal.mk_ord_toType, Ordinal.type_toType]
      have hlt := Cardinal.mk_Iio_lt α hord
      rwa [Cardinal.mk_ord_toType] at hlt
    have hι_lt : Cardinal.mk ι < Cardinal.lift.{0} Cardinal.boundingNumber := by
      rw [Cardinal.lift_uzero, hbd, Cardinal.mk_option]
      exact Cardinal.add_lt_of_lt (le_of_lt h_aleph0_lt_d) hIio_lt
        (Cardinal.one_lt_aleph0.trans h_aleph0_lt_d)
    obtain ⟨g, hg⟩ := Cardinal.exists_eventually_le_of_mk_lt_boundingNumber fam hι_lt
    exact ⟨g, fun β hβα ↦ hg (some ⟨β, hβα⟩), hg none⟩
  let t : θ.ToType → (ℕ → ℕ) :=
    WellFounded.fix wellFounded_lt fun α prev ↦ Classical.choose (hstep α prev)
  have ht_spec : ∀ α : θ.ToType,
      (∀ (β : θ.ToType) (hβα : β < α), ∀ᶠ n in Filter.atTop, t β n ≤ t α n) ∧
      ∀ᶠ n in Filter.atTop, (e α : ℕ → ℕ) n ≤ t α n := by
    intro α
    have hfix : t α = Classical.choose (hstep α fun β _ ↦ t β) :=
      WellFounded.fix_eq wellFounded_lt _ α
    rw [hfix]
    exact Classical.choose_spec (hstep α fun β _ ↦ t β)
  refine ⟨t, fun {α β} hαβ ↦ (ht_spec β).1 α hαβ, fun s ↦ ?_⟩
  obtain ⟨d, hdD, hsd⟩ := Topology.isDominatingSeq_iff_le.mp hD_dom s
  obtain ⟨α, hα⟩ := e.surjective ⟨d, hdD⟩
  refine ⟨α, ?_⟩
  have heα : (e α : ℕ → ℕ) = d := congrArg Subtype.val hα
  have hd_le : ∀ᶠ n in Filter.atTop, d n ≤ t α n := heα ▸ (ht_spec α).2
  filter_upwards [hsd, hd_le] with n h1 h2 using le_trans h1 h2

end Scale

end Papers.arxiv_2305_10797
