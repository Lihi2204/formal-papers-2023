module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Hong Xie, Hai-Hua Lin, Piyu Li, "The
   quotient spaces of topological groups with a $q$-point", arXiv:2311.08814 (v1),
   https://arxiv.org/abs/2311.08814. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Sequences

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Separation.GDelta

/-!
# Point-Set Mappings, Generalized $q$-Spaces, and Relative Pseudocompactness

This module formalizes the general topological definitions, mapping classes, and general-space
propositions of Li-Hong Xie, Hai-Hua Lin, and Piyu Li, *The quotient spaces of topological groups
with a $q$-point* (`arXiv:2311.08814v1`), proved under standard Lean axioms.

## Main declarations

* Neighborhood bases, feathered groups, and $G_\delta$-points:
  `IsCountableNhdsBaseAt`, `HasCountableCharacter`, `IsStronglyCountableNhdsBaseAt`,
  `HasStronglyCountableNhdsBase`, `IsFeatheredGroup`, `HasGDeltaPoint`,
  `MetrizableSpace.hasGDeltaPoint`, `IsFeatheredGroup.isQSpace`.
* Closed fiber-compact mapping classes and metrizable preimage properties:
  `IsPerfectMap`, `IsQuasiPerfectMap`, `IsSeqPerfectMap`, `IsStronglySeqPerfectMap`,
  `IsPerfectPreimageOfMetrizable`, `IsOpenPerfectPreimageOfMetrizable`, `IsMSpace`,
  `IsOpenQuasiPerfectPreimageOfMetrizable`, `IsOpenSeqPerfectPreimageOfMetrizable`,
  `IsOpenStronglySeqPerfectPreimageOfMetrizable`, `IsOpenRelPseudocompactPreimageOfMetrizable`.
* Generalized $q$-points and relative pseudocompactness:
  `IsQSequence`, `IsQPoint`, `IsQSpace`, `IsStrictQSequence`, `IsStrictQPoint`, `IsStrictQSpace`,
  `IsStrongQSequence`, `IsStrongQPoint`, `IsStrongQSpace`, `IsSetFamilyAccPt`, `IsSetSeqAccPt`,
  `IsPseudocompactnessSeq`, `IsPseudocompactnessPoint`, `IsPointwisePseudocompactSpace`,
  `IsRelPseudocompact`, `isRelPseudocompact_iff_seq`.
* General-space mapping theorems and counterexample:
  `lemma_decreasing_open_seq_clusterPt_iff`, `isQSpace_of_isQuasiPerfectMap_firstCountable`,
  `IsMSpace.isQSpace`, `isStrictQSpace_of_isSeqPerfectMap_firstCountable`,
  `HasStronglyCountableNhdsBase.image_of_continuous_isOpenMap`,
  `isStrongQSpace_of_isStronglySeqPerfectMap`,
  `isStrongQSpace_of_isOpenMap_isStronglySeqPerfectMap`,
  `isStrongQSpace_iff_of_isOpenMap_isStronglySeqPerfectMap_surjective`,
  `UncountableCantorCube`, `not_isStrongQSpace_uncountableCantorCube`,
  `counterexample_open_stronglySeqPerfect_not_strongQSpace`,
  `separationQuotientMk_eq_iff_dist_eq_zero`, `isOpenMap_separationQuotientMk`,
  `isRelPseudocompact_preimage_separationQuotientMk`,
  `isRelPseudocompact_range_union_singleton_of_tendsto`,
  `isPointwisePseudocompactSpace_of_isOpenMap_preimage_relPseudocompact`.

## Source correspondence

* `main.tex`, Sections 1, 4, and 5 general topological definitions
  (lines 125–155, 367–370, 401, 442–447, 507–510, 596–608).
* `\label{Lema2}` (`Lemma 4.2`, lines 359–365): `lemma_decreasing_open_seq_clusterPt_iff`.
* Remark before Corollary 4.4 (line 395): `isQSpace_of_isQuasiPerfectMap_firstCountable` and
  `IsMSpace.isQSpace`.
* `\label{pp}` (`Proposition 4.6`, lines 428–435):
  `isStrictQSpace_of_isSeqPerfectMap_firstCountable`.
* `\label{LL}` (`Lemma 4.8`, lines 448–454):
  `HasStronglyCountableNhdsBase.image_of_continuous_isOpenMap`.
* `\label{LLL}` (`Proposition 4.10`, lines 482–491):
  `isStrongQSpace_of_isStronglySeqPerfectMap`,
  `isStrongQSpace_of_isOpenMap_isStronglySeqPerfectMap`, and
  `isStrongQSpace_iff_of_isOpenMap_isStronglySeqPerfectMap_surjective`.
* `\label{pro4.1}` (`Proposition 4.12`, lines 499–505):
  `separationQuotientMk_eq_iff_dist_eq_zero`, `isOpenMap_separationQuotientMk`, and
  `isRelPseudocompact_preimage_separationQuotientMk`.
* `\label{pro3.2}` (`Proposition 4.14`, lines 561–567):
  `isPointwisePseudocompactSpace_of_isOpenMap_preimage_relPseudocompact` and
  `isPointwisePseudocompactSpace_of_continuous_preimage_relPseudocompact`.

## Formalization Notes

* Statement note on `\label{LLL}` (`Proposition 4.10`, `arXiv:2311.08814v1`, lines 482–491):
  the forward implication (`IsStrongQSpace X → IsStrongQSpace Y`) for an open and strongly
  sequentially perfect mapping `f : X → Y` requires `Function.Surjective f` (which holds in the
  intended application to quotient mappings in Corollary 4.11), whereas the backward implication
  (`IsStrongQSpace Y → IsStrongQSpace X`) holds unconditionally without surjectivity. Without
  surjectivity, `Sum.inl : Unit → Unit ⊕ UncountableCantorCube` is a continuous, open, closed,
  strongly sequentially perfect map between compact Hausdorff spaces whose domain is a strong
  $q$-space while its codomain is not (`counterexample_open_stronglySeqPerfect_not_strongQSpace`).
-/

@[expose] public section

namespace Papers.arxiv_2311_08814

universe u

/-! ### 1. Countable neighborhood bases, feathered groups, and $G_\delta$-points -/

section NhdsBases

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Countable open neighborhood base at `A ⊆ X`. -/
def IsCountableNhdsBaseAt (U : ℕ → Set X) (A : Set X) : Prop :=
  (∀ n, IsOpen (U n) ∧ A ⊆ U n) ∧ ∀ O : Set X, IsOpen O → A ⊆ O → ∃ n, U n ⊆ O
lemma isCountableNhdsBaseAt_def (U : ℕ → Set X) (A : Set X) :
    IsCountableNhdsBaseAt U A =
      ((∀ n, IsOpen (U n) ∧ A ⊆ U n) ∧ ∀ O : Set X, IsOpen O → A ⊆ O → ∃ n, U n ⊆ O) := rfl
@[simp, grind =] lemma isCountableNhdsBaseAt_iff {U : ℕ → Set X} {A : Set X} :
    IsCountableNhdsBaseAt U A ↔
      (∀ n, IsOpen (U n) ∧ A ⊆ U n) ∧ ∀ O : Set X, IsOpen O → A ⊆ O → ∃ n, U n ⊆ O := Iff.rfl

/-- A subset `A ⊆ X` is of countable character in `X` if it admits a countable neighborhood base. -/
def HasCountableCharacter (A : Set X) : Prop := ∃ U : ℕ → Set X, IsCountableNhdsBaseAt U A
lemma hasCountableCharacter_def (A : Set X) :
    HasCountableCharacter A = ∃ U : ℕ → Set X, IsCountableNhdsBaseAt U A := rfl
@[simp, grind =] lemma hasCountableCharacter_iff {A : Set X} :
    HasCountableCharacter A ↔ ∃ U : ℕ → Set X, IsCountableNhdsBaseAt U A := Iff.rfl

/-- Replacing `U n` by `⋂ k ≤ n, U k` yields an antitone countable open neighborhood base. -/
theorem IsCountableNhdsBaseAt.antitone_biInter {U : ℕ → Set X} {A : Set X}
    (hU : IsCountableNhdsBaseAt U A) :
    Antitone (fun n ↦ ⋂ k ≤ n, U k) ∧ IsCountableNhdsBaseAt (fun n ↦ ⋂ k ≤ n, U k) A := by
  refine ⟨fun m n hmn x hx ↦ Set.mem_iInter₂.mpr fun k hk ↦
      Set.mem_iInter₂.mp hx k (le_trans hk hmn),
    fun n ↦ ⟨(Set.finite_le_nat n).isOpen_biInter fun k _ ↦ (hU.1 k).1,
      Set.subset_iInter₂ fun k _ ↦ (hU.1 k).2⟩, fun O hO hAO ↦ ?_⟩
  obtain ⟨n, hn⟩ := hU.2 O hO hAO
  exact ⟨n, fun x hx ↦ hn (Set.mem_iInter₂.mp hx n le_rfl)⟩

/-- Continuous open maps push countable open neighborhood bases forward. -/
theorem IsCountableNhdsBaseAt.image_of_continuous_isOpenMap {f : X → Y}
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) {U : ℕ → Set X} {A : Set X}
    (hU : IsCountableNhdsBaseAt U A) : IsCountableNhdsBaseAt (fun n ↦ f '' U n) (f '' A) := by
  refine ⟨fun n ↦ ⟨hf_open _ (hU.1 n).1, Set.image_mono (hU.1 n).2⟩, fun O hO hAO ↦ ?_⟩
  obtain ⟨n, hn⟩ := hU.2 (f ⁻¹' O) (hO.preimage hf_cont) (Set.image_subset_iff.mp hAO)
  exact ⟨n, Set.image_subset_iff.mpr hn⟩

/-- Continuous open maps preserve countable character of subsets. -/
theorem HasCountableCharacter.image_of_continuous_isOpenMap {f : X → Y}
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) {A : Set X} (hA : HasCountableCharacter A) :
    HasCountableCharacter (f '' A) :=
  let ⟨U, hU⟩ := hA; ⟨fun n ↦ f '' U n, hU.image_of_continuous_isOpenMap hf_cont hf_open⟩

/-- Strongly countable neighborhood base at `A ⊆ X`. -/
def IsStronglyCountableNhdsBaseAt (U : ℕ → Set X) (A : Set X) : Prop :=
  IsCountableNhdsBaseAt U A ∧ ∀ x : ℕ → X, (∀ n, x n ∈ U n) →
    ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds a)
lemma isStronglyCountableNhdsBaseAt_def (U : ℕ → Set X) (A : Set X) :
    IsStronglyCountableNhdsBaseAt U A = (IsCountableNhdsBaseAt U A ∧
      ∀ x : ℕ → X, (∀ n, x n ∈ U n) →
        ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds a)) := rfl
@[simp, grind =] lemma isStronglyCountableNhdsBaseAt_iff {U : ℕ → Set X} {A : Set X} :
    IsStronglyCountableNhdsBaseAt U A ↔ IsCountableNhdsBaseAt U A ∧
      ∀ x : ℕ → X, (∀ n, x n ∈ U n) →
        ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds a) :=
  Iff.rfl

/-- Subset admitting a strongly countable neighborhood base. -/
def HasStronglyCountableNhdsBase (A : Set X) : Prop :=
  ∃ U : ℕ → Set X, IsStronglyCountableNhdsBaseAt U A
lemma hasStronglyCountableNhdsBase_def (A : Set X) :
    HasStronglyCountableNhdsBase A = ∃ U : ℕ → Set X, IsStronglyCountableNhdsBaseAt U A := rfl
@[simp, grind =] lemma hasStronglyCountableNhdsBase_iff {A : Set X} :
    HasStronglyCountableNhdsBase A ↔ ∃ U : ℕ → Set X, IsStronglyCountableNhdsBaseAt U A := Iff.rfl

/-- Every subset with a strongly countable neighborhood base has countable character. -/
theorem HasStronglyCountableNhdsBase.hasCountableCharacter {A : Set X}
    (hA : HasStronglyCountableNhdsBase A) : HasCountableCharacter A :=
  let ⟨U, hU, _⟩ := hA; ⟨U, hU⟩

/-- Continuous open maps push strongly countable neighborhood bases forward. -/
theorem IsStronglyCountableNhdsBaseAt.image_of_continuous_isOpenMap {f : X → Y}
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) {U : ℕ → Set X} {A : Set X}
    (hU : IsStronglyCountableNhdsBaseAt U A) :
    IsStronglyCountableNhdsBaseAt (fun n ↦ f '' U n) (f '' A) := by
  refine ⟨hU.1.image_of_continuous_isOpenMap hf_cont hf_open, fun y hy ↦ ?_⟩
  choose x hx_mem hx_eq using hy
  obtain ⟨a, φ, hφ, hlim⟩ := hU.2 x hx_mem
  have hcomp : (f ∘ x) ∘ φ = y ∘ φ := funext fun i ↦ hx_eq (φ i)
  exact ⟨f a, φ, hφ, hcomp ▸ (hf_cont.tendsto a).comp hlim⟩

/-- Continuous open mappings preserve strongly countable neighborhood bases on direct images. -/
theorem HasStronglyCountableNhdsBase.image_of_continuous_isOpenMap {f : X → Y}
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) {A : Set X}
    (hA : HasStronglyCountableNhdsBase A) : HasStronglyCountableNhdsBase (f '' A) :=
  let ⟨W, hW⟩ := hA; ⟨fun n ↦ f '' W n, hW.image_of_continuous_isOpenMap hf_cont hf_open⟩

end NhdsBases

section GDeltaAndFeathered

/-- A topological space `X` has a $G_\delta$-point if some singleton `{x}` is a $G_\delta$-set. -/
def HasGDeltaPoint (X : Type*) [TopologicalSpace X] : Prop := ∃ x : X, IsGδ ({x} : Set X)
lemma hasGDeltaPoint_def (X : Type*) [TopologicalSpace X] :
    HasGDeltaPoint X = ∃ x : X, IsGδ ({x} : Set X) := rfl
@[simp, grind =] lemma hasGDeltaPoint_iff {X : Type*} [TopologicalSpace X] :
    HasGDeltaPoint X ↔ ∃ x : X, IsGδ ({x} : Set X) := Iff.rfl

/-- Every nonempty metrizable space possesses a $G_\delta$-point. -/
theorem MetrizableSpace.hasGDeltaPoint {X : Type*} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace.MetrizableSpace X] : HasGDeltaPoint X :=
  let ⟨x⟩ := ‹Nonempty X›; ⟨x, IsGδ.singleton x⟩

private lemma hasGDeltaPoint_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : HasGDeltaPoint X) : HasGDeltaPoint Y := by
  rcases hX with ⟨x, hx⟩
  obtain ⟨U, hU_open, hU_eq⟩ := isGδ_iff_eq_iInter_nat.mp hx
  refine ⟨e x, isGδ_iff_eq_iInter_nat.mpr ⟨fun n ↦ e.symm ⁻¹' U n,
    fun n ↦ (hU_open n).preimage e.symm.continuous, ?_⟩⟩
  ext y; simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
  rw [← e.symm_apply_eq, ← Set.mem_singleton_iff, hU_eq, Set.mem_iInter]

/-- Having a $G_\delta$-point is invariant under homeomorphisms. -/
theorem Homeomorph.hasGDeltaPoint_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : HasGDeltaPoint X ↔ HasGDeltaPoint Y :=
  ⟨hasGDeltaPoint_of_homeomorph e, hasGDeltaPoint_of_homeomorph e.symm⟩

/-- A topological space (and in particular a topological group) `G` is feathered (or a $p$-space
in the sense of Arhangel'skii) if it contains a nonempty compact subset of countable character. -/
def IsFeatheredGroup (G : Type*) [TopologicalSpace G] : Prop :=
  ∃ K : Set G, K.Nonempty ∧ IsCompact K ∧ HasCountableCharacter K
lemma isFeatheredGroup_def (G : Type*) [TopologicalSpace G] :
    IsFeatheredGroup G = ∃ K : Set G, K.Nonempty ∧ IsCompact K ∧ HasCountableCharacter K := rfl
@[simp, grind =] lemma isFeatheredGroup_iff {G : Type*} [TopologicalSpace G] :
    IsFeatheredGroup G ↔ ∃ K : Set G, K.Nonempty ∧ IsCompact K ∧ HasCountableCharacter K := Iff.rfl

end GDeltaAndFeathered

/-! ### 2. Perfect, quasi-perfect, sequentially perfect, and strongly sequentially perfect maps -/

section MappingClasses

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A mapping `f : X → Y` is perfect if it is continuous, closed, and has compact fibers. -/
def IsPerfectMap (f : X → Y) : Prop :=
  Continuous f ∧ IsClosedMap f ∧ ∀ y : Y, IsCompact (f ⁻¹' {y})
lemma isPerfectMap_def (f : X → Y) :
    IsPerfectMap f = (Continuous f ∧ IsClosedMap f ∧ ∀ y : Y, IsCompact (f ⁻¹' {y})) := rfl
@[simp, grind =] lemma isPerfectMap_iff {f : X → Y} :
    IsPerfectMap f ↔ Continuous f ∧ IsClosedMap f ∧ ∀ y : Y, IsCompact (f ⁻¹' {y}) := Iff.rfl

/-- A mapping `f : X → Y` is quasi-perfect if it is continuous, closed, and has countably compact
fibers. -/
def IsQuasiPerfectMap (f : X → Y) : Prop :=
  Continuous f ∧ IsClosedMap f ∧ ∀ y : Y, IsCountablyCompact (f ⁻¹' {y})
lemma isQuasiPerfectMap_def (f : X → Y) :
    IsQuasiPerfectMap f =
      (Continuous f ∧ IsClosedMap f ∧ ∀ y : Y, IsCountablyCompact (f ⁻¹' {y})) := rfl
@[simp, grind =] lemma isQuasiPerfectMap_iff {f : X → Y} :
    IsQuasiPerfectMap f ↔
      Continuous f ∧ IsClosedMap f ∧ ∀ y : Y, IsCountablyCompact (f ⁻¹' {y}) := Iff.rfl

/-- A mapping `f : X → Y` is sequentially perfect if it is continuous, closed, and has sequentially
compact fibers. -/
def IsSeqPerfectMap (f : X → Y) : Prop :=
  Continuous f ∧ IsClosedMap f ∧ ∀ y : Y, IsSeqCompact (f ⁻¹' {y})
lemma isSeqPerfectMap_def (f : X → Y) :
    IsSeqPerfectMap f = (Continuous f ∧ IsClosedMap f ∧ ∀ y : Y, IsSeqCompact (f ⁻¹' {y})) := rfl
@[simp, grind =] lemma isSeqPerfectMap_iff {f : X → Y} :
    IsSeqPerfectMap f ↔ Continuous f ∧ IsClosedMap f ∧ ∀ y : Y, IsSeqCompact (f ⁻¹' {y}) := Iff.rfl

/-- A mapping `f : X → Y` is strongly sequentially perfect if it is continuous, closed, and pulls
sequentially compact subsets back to sequentially compact subsets. -/
def IsStronglySeqPerfectMap (f : X → Y) : Prop :=
  Continuous f ∧ IsClosedMap f ∧ ∀ F : Set Y, IsSeqCompact F → IsSeqCompact (f ⁻¹' F)
lemma isStronglySeqPerfectMap_def (f : X → Y) :
    IsStronglySeqPerfectMap f =
      (Continuous f ∧ IsClosedMap f ∧ ∀ F : Set Y, IsSeqCompact F → IsSeqCompact (f ⁻¹' F)) := rfl
@[simp, grind =] lemma isStronglySeqPerfectMap_iff {f : X → Y} :
    IsStronglySeqPerfectMap f ↔
      Continuous f ∧ IsClosedMap f ∧ ∀ F : Set Y, IsSeqCompact F → IsSeqCompact (f ⁻¹' F) := Iff.rfl

/-- Every perfect mapping is quasi-perfect. -/
theorem IsPerfectMap.isQuasiPerfectMap {f : X → Y} (hf : IsPerfectMap f) : IsQuasiPerfectMap f :=
  ⟨hf.1, hf.2.1, fun y ↦ (hf.2.2 y).isCountablyCompact⟩

/-- Every sequentially perfect mapping is quasi-perfect. -/
theorem IsSeqPerfectMap.isQuasiPerfectMap {f : X → Y} (hf : IsSeqPerfectMap f) :
    IsQuasiPerfectMap f := ⟨hf.1, hf.2.1, fun y ↦ (hf.2.2 y).isCountablyCompact⟩

/-- Every strongly sequentially perfect mapping is sequentially perfect. -/
theorem IsStronglySeqPerfectMap.isSeqPerfectMap {f : X → Y} (hf : IsStronglySeqPerfectMap f) :
    IsSeqPerfectMap f :=
  ⟨hf.1, hf.2.1, fun y ↦ hf.2.2 {y} fun _u hu ↦
    ⟨y, rfl, id, strictMono_id, tendsto_const_nhds.congr fun n ↦ (hu n).symm⟩⟩

omit [TopologicalSpace Z] in
private lemma preimage_comp_homeomorph_eq (f : Y → Z) (e : X ≃ₜ Y) (S : Set Z) :
    (f ∘ e) ⁻¹' S = e.symm '' (f ⁻¹' S) := by
  ext x; constructor
  · exact fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩
  · rintro ⟨_, hy, rfl⟩; simpa using hy

/-- Precomposing a perfect mapping with a homeomorphism preserves perfection. -/
theorem IsPerfectMap.comp_homeomorph {f : Y → Z} (hf : IsPerfectMap f) (e : X ≃ₜ Y) :
    IsPerfectMap (f ∘ e) :=
  ⟨hf.1.comp e.continuous, hf.2.1.comp e.isClosedMap, fun z ↦
    preimage_comp_homeomorph_eq f e {z} ▸ (hf.2.2 z).image e.symm.continuous⟩

/-- Precomposing a quasi-perfect mapping with a homeomorphism preserves quasi-perfection. -/
theorem IsQuasiPerfectMap.comp_homeomorph {f : Y → Z} (hf : IsQuasiPerfectMap f) (e : X ≃ₜ Y) :
    IsQuasiPerfectMap (f ∘ e) :=
  ⟨hf.1.comp e.continuous, hf.2.1.comp e.isClosedMap, fun z ↦
    preimage_comp_homeomorph_eq f e {z} ▸ (hf.2.2 z).image e.symm.continuous⟩

/-- Precomposing a sequentially perfect mapping with a homeomorphism preserves sequential
perfection. -/
theorem IsSeqPerfectMap.comp_homeomorph {f : Y → Z} (hf : IsSeqPerfectMap f) (e : X ≃ₜ Y) :
    IsSeqPerfectMap (f ∘ e) :=
  ⟨hf.1.comp e.continuous, hf.2.1.comp e.isClosedMap, fun z ↦
    preimage_comp_homeomorph_eq f e {z} ▸ (hf.2.2 z).image e.symm.continuous.seqContinuous⟩

/-- Precomposing a strongly sequentially perfect mapping with a homeomorphism preserves strong
sequential perfection. -/
theorem IsStronglySeqPerfectMap.comp_homeomorph {f : Y → Z} (hf : IsStronglySeqPerfectMap f)
    (e : X ≃ₜ Y) : IsStronglySeqPerfectMap (f ∘ e) :=
  ⟨hf.1.comp e.continuous, hf.2.1.comp e.isClosedMap, fun F hF ↦
    preimage_comp_homeomorph_eq f e F ▸ (hf.2.2 F hF).image e.symm.continuous.seqContinuous⟩

end MappingClasses

section MetrizablePreimages

/-- Surjective perfect preimage of a metrizable space in the same universe. -/
def IsPerfectPreimageOfMetrizable (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (M : Type u) (_ : TopologicalSpace M),
    TopologicalSpace.MetrizableSpace M ∧ ∃ f : X → M, Function.Surjective f ∧ IsPerfectMap f
lemma isPerfectPreimageOfMetrizable_def (X : Type u) [TopologicalSpace X] :
    IsPerfectPreimageOfMetrizable X = ∃ (M : Type u) (_ : TopologicalSpace M),
      TopologicalSpace.MetrizableSpace M ∧ ∃ f : X → M, Function.Surjective f ∧ IsPerfectMap f :=
  rfl
@[simp, grind =] lemma isPerfectPreimageOfMetrizable_iff {X : Type u} [TopologicalSpace X] :
    IsPerfectPreimageOfMetrizable X ↔ ∃ (M : Type u) (_ : TopologicalSpace M),
      TopologicalSpace.MetrizableSpace M ∧ ∃ f : X → M, Function.Surjective f ∧ IsPerfectMap f :=
  Iff.rfl

/-- Surjective open perfect preimage of a metrizable space in the same universe. -/
def IsOpenPerfectPreimageOfMetrizable (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (M : Type u) (_ : TopologicalSpace M), TopologicalSpace.MetrizableSpace M ∧
    ∃ f : X → M, Function.Surjective f ∧ IsOpenMap f ∧ IsPerfectMap f
lemma isOpenPerfectPreimageOfMetrizable_def (X : Type u) [TopologicalSpace X] :
    IsOpenPerfectPreimageOfMetrizable X = ∃ (M : Type u) (_ : TopologicalSpace M),
      TopologicalSpace.MetrizableSpace M ∧
        ∃ f : X → M, Function.Surjective f ∧ IsOpenMap f ∧ IsPerfectMap f := rfl
@[simp, grind =] lemma isOpenPerfectPreimageOfMetrizable_iff {X : Type u} [TopologicalSpace X] :
    IsOpenPerfectPreimageOfMetrizable X ↔ ∃ (M : Type u) (_ : TopologicalSpace M),
      TopologicalSpace.MetrizableSpace M ∧
        ∃ f : X → M, Function.Surjective f ∧ IsOpenMap f ∧ IsPerfectMap f := Iff.rfl

/-- Morita $M$-space: surjective quasi-perfect preimage of a metrizable space. -/
def IsMSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (M : Type u) (_ : TopologicalSpace M),
    TopologicalSpace.MetrizableSpace M ∧ ∃ f : X → M, Function.Surjective f ∧ IsQuasiPerfectMap f
lemma isMSpace_def (X : Type u) [TopologicalSpace X] :
    IsMSpace X = ∃ (M : Type u) (_ : TopologicalSpace M),
      TopologicalSpace.MetrizableSpace M ∧
        ∃ f : X → M, Function.Surjective f ∧ IsQuasiPerfectMap f := rfl
@[simp, grind =] lemma isMSpace_iff {X : Type u} [TopologicalSpace X] :
    IsMSpace X ↔ ∃ (M : Type u) (_ : TopologicalSpace M),
      TopologicalSpace.MetrizableSpace M ∧
        ∃ f : X → M, Function.Surjective f ∧ IsQuasiPerfectMap f := Iff.rfl

/-- Surjective open quasi-perfect preimage of a metrizable space. -/
def IsOpenQuasiPerfectPreimageOfMetrizable (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (M : Type u) (_ : TopologicalSpace M), TopologicalSpace.MetrizableSpace M ∧
    ∃ f : X → M, Function.Surjective f ∧ IsOpenMap f ∧ IsQuasiPerfectMap f
lemma isOpenQuasiPerfectPreimageOfMetrizable_def (X : Type u) [TopologicalSpace X] :
    IsOpenQuasiPerfectPreimageOfMetrizable X = ∃ (M : Type u) (_ : TopologicalSpace M),
      TopologicalSpace.MetrizableSpace M ∧
        ∃ f : X → M, Function.Surjective f ∧ IsOpenMap f ∧ IsQuasiPerfectMap f := rfl
@[simp, grind =] lemma isOpenQuasiPerfectPreimageOfMetrizable_iff {X : Type u}
    [TopologicalSpace X] :
    IsOpenQuasiPerfectPreimageOfMetrizable X ↔ ∃ (M : Type u) (_ : TopologicalSpace M),
      TopologicalSpace.MetrizableSpace M ∧
        ∃ f : X → M, Function.Surjective f ∧ IsOpenMap f ∧ IsQuasiPerfectMap f := Iff.rfl

/-- Surjective open sequentially perfect preimage of a metrizable space. -/
def IsOpenSeqPerfectPreimageOfMetrizable (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (M : Type u) (_ : TopologicalSpace M), TopologicalSpace.MetrizableSpace M ∧
    ∃ f : X → M, Function.Surjective f ∧ IsOpenMap f ∧ IsSeqPerfectMap f
lemma isOpenSeqPerfectPreimageOfMetrizable_def (X : Type u) [TopologicalSpace X] :
    IsOpenSeqPerfectPreimageOfMetrizable X = ∃ (M : Type u) (_ : TopologicalSpace M),
      TopologicalSpace.MetrizableSpace M ∧
        ∃ f : X → M, Function.Surjective f ∧ IsOpenMap f ∧ IsSeqPerfectMap f := rfl
@[simp, grind =] lemma isOpenSeqPerfectPreimageOfMetrizable_iff {X : Type u} [TopologicalSpace X] :
    IsOpenSeqPerfectPreimageOfMetrizable X ↔ ∃ (M : Type u) (_ : TopologicalSpace M),
      TopologicalSpace.MetrizableSpace M ∧
        ∃ f : X → M, Function.Surjective f ∧ IsOpenMap f ∧ IsSeqPerfectMap f := Iff.rfl

/-- Surjective open strongly sequentially perfect preimage of a metrizable space. -/
def IsOpenStronglySeqPerfectPreimageOfMetrizable (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (M : Type u) (_ : TopologicalSpace M), TopologicalSpace.MetrizableSpace M ∧
    ∃ f : X → M, Function.Surjective f ∧ IsOpenMap f ∧ IsStronglySeqPerfectMap f
lemma isOpenStronglySeqPerfectPreimageOfMetrizable_def (X : Type u) [TopologicalSpace X] :
    IsOpenStronglySeqPerfectPreimageOfMetrizable X = ∃ (M : Type u) (_ : TopologicalSpace M),
      TopologicalSpace.MetrizableSpace M ∧
        ∃ f : X → M, Function.Surjective f ∧ IsOpenMap f ∧ IsStronglySeqPerfectMap f := rfl
@[simp, grind =] lemma isOpenStronglySeqPerfectPreimageOfMetrizable_iff {X : Type u}
    [TopologicalSpace X] :
    IsOpenStronglySeqPerfectPreimageOfMetrizable X ↔ ∃ (M : Type u) (_ : TopologicalSpace M),
      TopologicalSpace.MetrizableSpace M ∧
        ∃ f : X → M, Function.Surjective f ∧ IsOpenMap f ∧ IsStronglySeqPerfectMap f := Iff.rfl

/-- Every open perfect preimage of a metrizable space is a perfect preimage of a metrizable
space. -/
theorem IsOpenPerfectPreimageOfMetrizable.isPerfectPreimageOfMetrizable
    {X : Type u} [TopologicalSpace X] (hX : IsOpenPerfectPreimageOfMetrizable X) :
    IsPerfectPreimageOfMetrizable X :=
  let ⟨M, tM, hM, f, hsurj, _, hf⟩ := hX; ⟨M, tM, hM, f, hsurj, hf⟩

/-- Every perfect preimage of a metrizable space is an $M$-space. -/
theorem IsPerfectPreimageOfMetrizable.isMSpace
    {X : Type u} [TopologicalSpace X] (hX : IsPerfectPreimageOfMetrizable X) : IsMSpace X :=
  let ⟨M, tM, hM, f, hsurj, hf⟩ := hX; ⟨M, tM, hM, f, hsurj, hf.isQuasiPerfectMap⟩

/-- Every open perfect preimage of a metrizable space is an open quasi-perfect preimage of a
metrizable space. -/
theorem IsOpenPerfectPreimageOfMetrizable.isOpenQuasiPerfectPreimageOfMetrizable
    {X : Type u} [TopologicalSpace X] (hX : IsOpenPerfectPreimageOfMetrizable X) :
    IsOpenQuasiPerfectPreimageOfMetrizable X :=
  let ⟨M, tM, hM, f, hsurj, hopen, hf⟩ := hX; ⟨M, tM, hM, f, hsurj, hopen, hf.isQuasiPerfectMap⟩

/-- Every open quasi-perfect preimage of a metrizable space is an $M$-space. -/
theorem IsOpenQuasiPerfectPreimageOfMetrizable.isMSpace
    {X : Type u} [TopologicalSpace X] (hX : IsOpenQuasiPerfectPreimageOfMetrizable X) :
    IsMSpace X :=
  let ⟨M, tM, hM, f, hsurj, _, hf⟩ := hX; ⟨M, tM, hM, f, hsurj, hf⟩

/-- Every open sequentially perfect preimage of a metrizable space is an open quasi-perfect
preimage of a metrizable space. -/
theorem IsOpenSeqPerfectPreimageOfMetrizable.isOpenQuasiPerfectPreimageOfMetrizable
    {X : Type u} [TopologicalSpace X] (hX : IsOpenSeqPerfectPreimageOfMetrizable X) :
    IsOpenQuasiPerfectPreimageOfMetrizable X :=
  let ⟨M, tM, hM, f, hsurj, hopen, hf⟩ := hX; ⟨M, tM, hM, f, hsurj, hopen, hf.isQuasiPerfectMap⟩

/-- Every open strongly sequentially perfect preimage of a metrizable space is an open sequentially
perfect preimage of a metrizable space. -/
theorem IsOpenStronglySeqPerfectPreimageOfMetrizable.isOpenSeqPerfectPreimageOfMetrizable
    {X : Type u} [TopologicalSpace X] (hX : IsOpenStronglySeqPerfectPreimageOfMetrizable X) :
    IsOpenSeqPerfectPreimageOfMetrizable X :=
  let ⟨M, tM, hM, f, hsurj, hopen, hf⟩ := hX; ⟨M, tM, hM, f, hsurj, hopen, hf.isSeqPerfectMap⟩

/-- Being a perfect preimage of a metrizable space is invariant under homeomorphisms. -/
theorem Homeomorph.isPerfectPreimageOfMetrizable_iff {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsPerfectPreimageOfMetrizable X ↔ IsPerfectPreimageOfMetrizable Y :=
  ⟨fun ⟨M, tM, hM, f, hs, hf⟩ ↦ ⟨M, tM, hM, f ∘ e.symm, hs.comp e.symm.surjective,
    hf.comp_homeomorph e.symm⟩,
   fun ⟨M, tM, hM, f, hs, hf⟩ ↦ ⟨M, tM, hM, f ∘ e, hs.comp e.surjective, hf.comp_homeomorph e⟩⟩

/-- Being an open perfect preimage of a metrizable space is invariant under homeomorphisms. -/
theorem Homeomorph.isOpenPerfectPreimageOfMetrizable_iff {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsOpenPerfectPreimageOfMetrizable X ↔ IsOpenPerfectPreimageOfMetrizable Y :=
  ⟨fun ⟨M, tM, hM, f, hs, ho, hf⟩ ↦ ⟨M, tM, hM, f ∘ e.symm, hs.comp e.symm.surjective,
    ho.comp e.symm.isOpenMap, hf.comp_homeomorph e.symm⟩,
   fun ⟨M, tM, hM, f, hs, ho, hf⟩ ↦ ⟨M, tM, hM, f ∘ e, hs.comp e.surjective,
    ho.comp e.isOpenMap, hf.comp_homeomorph e⟩⟩

/-- Being an $M$-space is invariant under homeomorphisms. -/
theorem Homeomorph.isMSpace_iff {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) : IsMSpace X ↔ IsMSpace Y :=
  ⟨fun ⟨M, tM, hM, f, hs, hf⟩ ↦ ⟨M, tM, hM, f ∘ e.symm, hs.comp e.symm.surjective,
    hf.comp_homeomorph e.symm⟩,
   fun ⟨M, tM, hM, f, hs, hf⟩ ↦ ⟨M, tM, hM, f ∘ e, hs.comp e.surjective, hf.comp_homeomorph e⟩⟩

/-- Being an open quasi-perfect preimage of a metrizable space is invariant under homeomorphisms. -/
theorem Homeomorph.isOpenQuasiPerfectPreimageOfMetrizable_iff {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsOpenQuasiPerfectPreimageOfMetrizable X ↔ IsOpenQuasiPerfectPreimageOfMetrizable Y :=
  ⟨fun ⟨M, tM, hM, f, hs, ho, hf⟩ ↦ ⟨M, tM, hM, f ∘ e.symm, hs.comp e.symm.surjective,
    ho.comp e.symm.isOpenMap, hf.comp_homeomorph e.symm⟩,
   fun ⟨M, tM, hM, f, hs, ho, hf⟩ ↦ ⟨M, tM, hM, f ∘ e, hs.comp e.surjective,
    ho.comp e.isOpenMap, hf.comp_homeomorph e⟩⟩

/-- Being an open sequentially perfect preimage of a metrizable space is invariant under
homeomorphisms. -/
theorem Homeomorph.isOpenSeqPerfectPreimageOfMetrizable_iff {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsOpenSeqPerfectPreimageOfMetrizable X ↔ IsOpenSeqPerfectPreimageOfMetrizable Y :=
  ⟨fun ⟨M, tM, hM, f, hs, ho, hf⟩ ↦ ⟨M, tM, hM, f ∘ e.symm, hs.comp e.symm.surjective,
    ho.comp e.symm.isOpenMap, hf.comp_homeomorph e.symm⟩,
   fun ⟨M, tM, hM, f, hs, ho, hf⟩ ↦ ⟨M, tM, hM, f ∘ e, hs.comp e.surjective,
    ho.comp e.isOpenMap, hf.comp_homeomorph e⟩⟩

/-- Being an open strongly sequentially perfect preimage of a metrizable space is invariant under
homeomorphisms. -/
theorem Homeomorph.isOpenStronglySeqPerfectPreimageOfMetrizable_iff {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsOpenStronglySeqPerfectPreimageOfMetrizable X ↔
      IsOpenStronglySeqPerfectPreimageOfMetrizable Y :=
  ⟨fun ⟨M, tM, hM, f, hs, ho, hf⟩ ↦ ⟨M, tM, hM, f ∘ e.symm, hs.comp e.symm.surjective,
    ho.comp e.symm.isOpenMap, hf.comp_homeomorph e.symm⟩,
   fun ⟨M, tM, hM, f, hs, ho, hf⟩ ↦ ⟨M, tM, hM, f ∘ e, hs.comp e.surjective,
    ho.comp e.isOpenMap, hf.comp_homeomorph e⟩⟩

end MetrizablePreimages

/-! ### 3. $q$-points, strict $q$-points, strong $q$-points, and pseudocompactness -/

section QPointsAndPseudocompactness

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- $q$-sequence at `x : X`: open neighborhoods `U n` of `x` such that every `s n ∈ U n` has a
cluster point in `X`. -/
def IsQSequence (U : ℕ → Set X) (x : X) : Prop :=
  (∀ n, IsOpen (U n) ∧ x ∈ U n) ∧ ∀ s : ℕ → X, (∀ n, s n ∈ U n) → ∃ a : X, MapClusterPt a .atTop s
lemma isQSequence_def (U : ℕ → Set X) (x : X) :
    IsQSequence U x = ((∀ n, IsOpen (U n) ∧ x ∈ U n) ∧
      ∀ s : ℕ → X, (∀ n, s n ∈ U n) → ∃ a : X, MapClusterPt a Filter.atTop s) := rfl
@[simp, grind =] lemma isQSequence_iff {U : ℕ → Set X} {x : X} :
    IsQSequence U x ↔ (∀ n, IsOpen (U n) ∧ x ∈ U n) ∧
      ∀ s : ℕ → X, (∀ n, s n ∈ U n) → ∃ a : X, MapClusterPt a Filter.atTop s := Iff.rfl

/-- A point `x : X` is a $q$-point if it admits a $q$-sequence of open neighborhoods. -/
def IsQPoint (x : X) : Prop := ∃ U : ℕ → Set X, IsQSequence U x
lemma isQPoint_def (x : X) : IsQPoint x = ∃ U : ℕ → Set X, IsQSequence U x := rfl
@[simp, grind =] lemma isQPoint_iff {x : X} : IsQPoint x ↔ ∃ U : ℕ → Set X, IsQSequence U x :=
  Iff.rfl

/-- A topological space `Z` is a $q$-space if every point of `Z` is a $q$-point. -/
def IsQSpace (Z : Type*) [TopologicalSpace Z] : Prop := ∀ x : Z, IsQPoint x
lemma isQSpace_def (Z : Type*) [TopologicalSpace Z] : IsQSpace Z = ∀ x : Z, IsQPoint x := rfl
@[simp, grind =] lemma isQSpace_iff {Z : Type*} [TopologicalSpace Z] :
    IsQSpace Z ↔ ∀ x : Z, IsQPoint x := Iff.rfl

/-- Strict $q$-sequence at `x : X`: a $q$-sequence at `x` with sequentially compact intersection. -/
def IsStrictQSequence (U : ℕ → Set X) (x : X) : Prop := IsQSequence U x ∧ IsSeqCompact (⋂ n, U n)
lemma isStrictQSequence_def (U : ℕ → Set X) (x : X) :
    IsStrictQSequence U x = (IsQSequence U x ∧ IsSeqCompact (⋂ n, U n)) := rfl
@[simp, grind =] lemma isStrictQSequence_iff {U : ℕ → Set X} {x : X} :
    IsStrictQSequence U x ↔ IsQSequence U x ∧ IsSeqCompact (⋂ n, U n) := Iff.rfl

/-- A point `x : X` is a strict $q$-point if it admits a strict $q$-sequence. -/
def IsStrictQPoint (x : X) : Prop := ∃ U : ℕ → Set X, IsStrictQSequence U x
lemma isStrictQPoint_def (x : X) : IsStrictQPoint x = ∃ U : ℕ → Set X, IsStrictQSequence U x := rfl
@[simp, grind =] lemma isStrictQPoint_iff {x : X} :
    IsStrictQPoint x ↔ ∃ U : ℕ → Set X, IsStrictQSequence U x := Iff.rfl

/-- A topological space `Z` is a strict $q$-space if every point of `Z` is a strict $q$-point. -/
def IsStrictQSpace (Z : Type*) [TopologicalSpace Z] : Prop := ∀ x : Z, IsStrictQPoint x
lemma isStrictQSpace_def (Z : Type*) [TopologicalSpace Z] :
    IsStrictQSpace Z = ∀ x : Z, IsStrictQPoint x := rfl
@[simp, grind =] lemma isStrictQSpace_iff {Z : Type*} [TopologicalSpace Z] :
    IsStrictQSpace Z ↔ ∀ x : Z, IsStrictQPoint x := Iff.rfl

/-- Strong $q$-sequence at `x : X`: open neighborhoods `U n` of `x` such that every `s n ∈ U n` has
a convergent subsequence in `X`. -/
def IsStrongQSequence (U : ℕ → Set X) (x : X) : Prop :=
  (∀ n, IsOpen (U n) ∧ x ∈ U n) ∧ ∀ s : ℕ → X, (∀ n, s n ∈ U n) →
    ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (s ∘ φ) Filter.atTop (nhds a)
lemma isStrongQSequence_def (U : ℕ → Set X) (x : X) :
    IsStrongQSequence U x = ((∀ n, IsOpen (U n) ∧ x ∈ U n) ∧ ∀ s : ℕ → X, (∀ n, s n ∈ U n) →
      ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (s ∘ φ) Filter.atTop (nhds a)) := rfl
@[simp, grind =] lemma isStrongQSequence_iff {U : ℕ → Set X} {x : X} :
    IsStrongQSequence U x ↔ (∀ n, IsOpen (U n) ∧ x ∈ U n) ∧ ∀ s : ℕ → X, (∀ n, s n ∈ U n) →
      ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (s ∘ φ) Filter.atTop (nhds a) := Iff.rfl

/-- A point `x : X` is a strong $q$-point if it admits a strong $q$-sequence. -/
def IsStrongQPoint (x : X) : Prop := ∃ U : ℕ → Set X, IsStrongQSequence U x
lemma isStrongQPoint_def (x : X) : IsStrongQPoint x = ∃ U : ℕ → Set X, IsStrongQSequence U x := rfl
@[simp, grind =] lemma isStrongQPoint_iff {x : X} :
    IsStrongQPoint x ↔ ∃ U : ℕ → Set X, IsStrongQSequence U x := Iff.rfl

/-- A topological space `Z` is a strong $q$-space if every point of `Z` is a strong $q$-point. -/
def IsStrongQSpace (Z : Type*) [TopologicalSpace Z] : Prop := ∀ x : Z, IsStrongQPoint x
lemma isStrongQSpace_def (Z : Type*) [TopologicalSpace Z] :
    IsStrongQSpace Z = ∀ x : Z, IsStrongQPoint x := rfl
@[simp, grind =] lemma isStrongQSpace_iff {Z : Type*} [TopologicalSpace Z] :
    IsStrongQSpace Z ↔ ∀ x : Z, IsStrongQPoint x := Iff.rfl

/-- Accumulation point of a set family `γ : Set (Set X)`. -/
def IsSetFamilyAccPt (x : X) (γ : Set (Set X)) : Prop :=
  ∀ W ∈ nhds x, {U ∈ γ | (W ∩ U).Nonempty}.Infinite
lemma isSetFamilyAccPt_def (x : X) (γ : Set (Set X)) :
    IsSetFamilyAccPt x γ = ∀ W ∈ nhds x, {U ∈ γ | (W ∩ U).Nonempty}.Infinite := rfl
@[simp, grind =] lemma isSetFamilyAccPt_iff {x : X} {γ : Set (Set X)} :
    IsSetFamilyAccPt x γ ↔ ∀ W ∈ nhds x, {U ∈ γ | (W ∩ U).Nonempty}.Infinite := Iff.rfl

/-- Accumulation point of an indexed sequence of sets `V : ℕ → Set X`. -/
def IsSetSeqAccPt (x : X) (V : ℕ → Set X) : Prop :=
  ∀ W ∈ nhds x, ∃ᶠ n in Filter.atTop, (W ∩ V n).Nonempty
lemma isSetSeqAccPt_def (x : X) (V : ℕ → Set X) :
    IsSetSeqAccPt x V = ∀ W ∈ nhds x, ∃ᶠ n in Filter.atTop, (W ∩ V n).Nonempty := rfl
@[simp, grind =] lemma isSetSeqAccPt_iff {x : X} {V : ℕ → Set X} :
    IsSetSeqAccPt x V ↔ ∀ W ∈ nhds x, ∃ᶠ n in Filter.atTop, (W ∩ V n).Nonempty := Iff.rfl

/-- Condition `(pp)` at `x : X`: every sequence of nonempty open sets `V n ⊆ U n` has an
accumulation point in `X`. -/
def IsPseudocompactnessSeq (U : ℕ → Set X) (x : X) : Prop :=
  (∀ n, IsOpen (U n) ∧ x ∈ U n) ∧
    ∀ V : ℕ → Set X, (∀ n, IsOpen (V n) ∧ (V n).Nonempty ∧ V n ⊆ U n) → ∃ a : X, IsSetSeqAccPt a V
lemma isPseudocompactnessSeq_def (U : ℕ → Set X) (x : X) :
    IsPseudocompactnessSeq U x = ((∀ n, IsOpen (U n) ∧ x ∈ U n) ∧
      ∀ V : ℕ → Set X, (∀ n, IsOpen (V n) ∧ (V n).Nonempty ∧ V n ⊆ U n) →
        ∃ a : X, IsSetSeqAccPt a V) := rfl
@[simp, grind =] lemma isPseudocompactnessSeq_iff {U : ℕ → Set X} {x : X} :
    IsPseudocompactnessSeq U x ↔ (∀ n, IsOpen (U n) ∧ x ∈ U n) ∧
      ∀ V : ℕ → Set X, (∀ n, IsOpen (V n) ∧ (V n).Nonempty ∧ V n ⊆ U n) →
        ∃ a : X, IsSetSeqAccPt a V := Iff.rfl

/-- A point `x : X` is a pseudocompactness point if it admits a sequence satisfying `(pp)`. -/
def IsPseudocompactnessPoint (x : X) : Prop := ∃ U : ℕ → Set X, IsPseudocompactnessSeq U x
lemma isPseudocompactnessPoint_def (x : X) :
    IsPseudocompactnessPoint x = ∃ U : ℕ → Set X, IsPseudocompactnessSeq U x := rfl
@[simp, grind =] lemma isPseudocompactnessPoint_iff {x : X} :
    IsPseudocompactnessPoint x ↔ ∃ U : ℕ → Set X, IsPseudocompactnessSeq U x := Iff.rfl

/-- A topological space `Z` is pointwise pseudocompact if every point is a pseudocompactness
point. -/
def IsPointwisePseudocompactSpace (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ x : Z, IsPseudocompactnessPoint x
lemma isPointwisePseudocompactSpace_def (Z : Type*) [TopologicalSpace Z] :
    IsPointwisePseudocompactSpace Z = ∀ x : Z, IsPseudocompactnessPoint x := rfl
@[simp, grind =] lemma isPointwisePseudocompactSpace_iff {Z : Type*} [TopologicalSpace Z] :
    IsPointwisePseudocompactSpace Z ↔ ∀ x : Z, IsPseudocompactnessPoint x := Iff.rfl

/-- A subset `A ⊆ X` is relatively pseudocompact ($r$-pseudocompact) in `X` if every infinite
family `γ` of open sets in `X` each meeting `A` has an accumulation point in `A`. -/
def IsRelPseudocompact (A : Set X) : Prop :=
  ∀ γ : Set (Set X), γ.Infinite → (∀ U ∈ γ, IsOpen U ∧ (U ∩ A).Nonempty) →
    ∃ a ∈ A, IsSetFamilyAccPt a γ
lemma isRelPseudocompact_def (A : Set X) :
    IsRelPseudocompact A = ∀ γ : Set (Set X), γ.Infinite →
      (∀ U ∈ γ, IsOpen U ∧ (U ∩ A).Nonempty) → ∃ a ∈ A, IsSetFamilyAccPt a γ := rfl
@[simp, grind =] lemma isRelPseudocompact_iff {A : Set X} :
    IsRelPseudocompact A ↔ ∀ γ : Set (Set X), γ.Infinite →
      (∀ U ∈ γ, IsOpen U ∧ (U ∩ A).Nonempty) → ∃ a ∈ A, IsSetFamilyAccPt a γ := Iff.rfl

/-- Sequential characterization of relative pseudocompactness: `A ⊆ X` is $r$-pseudocompact if and
only if every sequence `O : ℕ → Set X` of open sets each meeting `A` has an accumulation point in
`A`. -/
theorem isRelPseudocompact_iff_seq {A : Set X} :
    IsRelPseudocompact A ↔
      ∀ O : ℕ → Set X, (∀ n, IsOpen (O n) ∧ (O n ∩ A).Nonempty) → ∃ a ∈ A, IsSetSeqAccPt a O := by
  constructor
  · intro hA O hO
    by_cases hinf : (Set.range O).Infinite
    · obtain ⟨a, haA, ha_acc⟩ := hA (Set.range O) hinf (by rintro U ⟨n, rfl⟩; exact hO n)
      refine ⟨a, haA, fun W hW ↦ ?_⟩
      by_contra hnot
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.not_frequently.mp hnot)
      have hsub : {U ∈ Set.range O | (W ∩ U).Nonempty} ⊆ O '' Set.Iio N := by
        rintro U ⟨⟨n, rfl⟩, hn_ne⟩
        exact ⟨n, lt_of_not_ge fun hn_ge ↦ hN n hn_ge hn_ne, rfl⟩
      exact ha_acc W hW (((Set.finite_lt_nat N).image O).subset hsub)
    · have : Finite (Set.range O) := (Set.not_infinite.mp hinf).to_subtype
      let g : ℕ → Set.range O := fun n ↦ ⟨O n, Set.mem_range_self n⟩
      obtain ⟨⟨_, ⟨n₀, rfl⟩⟩, hfiber⟩ := Finite.exists_infinite_fiber g
      have hinf_idx : {n : ℕ | g n = ⟨O n₀, Set.mem_range_self n₀⟩}.Infinite :=
        Set.infinite_coe_iff.mp hfiber
      obtain ⟨a, haO, haA⟩ := (hO n₀).2
      refine ⟨a, haA, fun W hW ↦ Nat.frequently_atTop_iff_infinite.mpr ?_⟩
      refine hinf_idx.mono fun n hn ↦ ?_
      have hOn : O n = O n₀ := congrArg Subtype.val hn
      exact ⟨a, mem_of_mem_nhds hW, hOn ▸ haO⟩
  · intro hseq γ hγ_inf hγ
    let e := hγ_inf.natEmbedding
    obtain ⟨a, haA, ha_acc⟩ := hseq (fun n ↦ (e n).1) fun n ↦ hγ (e n).1 (e n).2
    refine ⟨a, haA, fun W hW ↦ ?_⟩
    have hS_inf := Nat.frequently_atTop_iff_infinite.mp (ha_acc W hW)
    refine (hS_inf.image (Subtype.val_injective.comp e.injective).injOn).mono ?_
    rintro U ⟨n, hn, rfl⟩; exact ⟨(e n).2, hn⟩

/-- Every strong $q$-sequence at `x` is a $q$-sequence at `x`. -/
theorem IsStrongQSequence.isQSequence {U : ℕ → Set X} {x : X} (hU : IsStrongQSequence U x) :
    IsQSequence U x :=
  ⟨hU.1, fun s hs ↦ let ⟨a, _φ, hφ, hlim⟩ := hU.2 s hs;
    ⟨a, hlim.mapClusterPt.of_comp hφ.tendsto_atTop⟩⟩

/-- Every strong $q$-point is a $q$-point. -/
theorem IsStrongQPoint.isQPoint {x : X} (hx : IsStrongQPoint x) : IsQPoint x :=
  let ⟨U, hU⟩ := hx; ⟨U, hU.isQSequence⟩

/-- Every strong $q$-space is a $q$-space. -/
theorem IsStrongQSpace.isQSpace (hX : IsStrongQSpace X) : IsQSpace X := fun x ↦ (hX x).isQPoint

/-- Every strict $q$-point is a $q$-point. -/
theorem IsStrictQPoint.isQPoint {x : X} (hx : IsStrictQPoint x) : IsQPoint x :=
  let ⟨U, hU, _⟩ := hx; ⟨U, hU⟩

/-- Every strict $q$-space is a $q$-space. -/
theorem IsStrictQSpace.isQSpace (hX : IsStrictQSpace X) : IsQSpace X := fun x ↦ (hX x).isQPoint

/-- Every $q$-sequence at `x` satisfies the pseudocompactness condition `(pp)` at `x`. -/
theorem IsQSequence.isPseudocompactnessSeq {U : ℕ → Set X} {x : X} (hU : IsQSequence U x) :
    IsPseudocompactnessSeq U x := by
  refine ⟨hU.1, fun V hV ↦ ?_⟩
  choose s hs using fun n ↦ (hV n).2.1
  obtain ⟨a, ha⟩ := hU.2 s fun n ↦ (hV n).2.2 (hs n)
  exact ⟨a, fun W hW ↦ (mapClusterPt_iff_frequently.mp ha W hW).mono fun n hn ↦ ⟨s n, hn, hs n⟩⟩

/-- Every $q$-point is a pseudocompactness point. -/
theorem IsQPoint.isPseudocompactnessPoint {x : X} (hx : IsQPoint x) : IsPseudocompactnessPoint x :=
  let ⟨U, hU⟩ := hx; ⟨U, hU.isPseudocompactnessSeq⟩

/-- Every $q$-space is pointwise pseudocompact. -/
theorem IsQSpace.isPointwisePseudocompactSpace (hX : IsQSpace X) :
    IsPointwisePseudocompactSpace X := fun x ↦ (hX x).isPseudocompactnessPoint

/-- Every point in a first-countable space is a strong $q$-point. -/
theorem FirstCountableTopology.isStrongQSpace [FirstCountableTopology X] : IsStrongQSpace X := by
  intro x
  obtain ⟨U, hU_mem, hU_basis⟩ := (nhds_basis_opens x).exists_antitone_subbasis
  refine ⟨U, fun n ↦ ⟨(hU_mem n).2, (hU_mem n).1⟩, fun s hs ↦ ⟨x, id, strictMono_id, ?_⟩⟩
  exact hU_basis.toHasBasis.tendsto_right_iff.mpr fun n _ ↦
    Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hU_basis.antitone hm (hs m)⟩

private lemma isQSequence_of_homeomorph (e : X ≃ₜ Y) {U : ℕ → Set X} {x : X}
    (hU : IsQSequence U x) : IsQSequence (fun n ↦ e.symm ⁻¹' U n) (e x) := by
  refine ⟨fun n ↦ ⟨(hU.1 n).1.preimage e.symm.continuous, by simp [(hU.1 n).2]⟩, fun s hs ↦ ?_⟩
  obtain ⟨a, ha⟩ := hU.2 (e.symm ∘ s) fun n ↦ hs n
  have hmap : MapClusterPt (e a) Filter.atTop (e ∘ (e.symm ∘ s)) :=
    ha.map e.continuous.continuousAt Filter.tendsto_id
  exact ⟨e a, by simpa [Function.comp_def] using hmap⟩

/-- Being a $q$-point is preserved and reflected by homeomorphisms. -/
theorem Homeomorph.isQPoint_iff (e : X ≃ₜ Y) {x : X} : IsQPoint (e x) ↔ IsQPoint x :=
  ⟨fun ⟨U, hU⟩ ↦ e.symm_apply_apply x ▸ ⟨fun n ↦ e ⁻¹' U n, isQSequence_of_homeomorph e.symm hU⟩,
   fun ⟨U, hU⟩ ↦ ⟨fun n ↦ e.symm ⁻¹' U n, isQSequence_of_homeomorph e hU⟩⟩

/-- Being a $q$-space is invariant under homeomorphisms. -/
theorem Homeomorph.isQSpace_iff (e : X ≃ₜ Y) : IsQSpace X ↔ IsQSpace Y :=
  ⟨fun h y ↦ by simpa using (Homeomorph.isQPoint_iff e (x := e.symm y)).mpr (h (e.symm y)),
   fun h x ↦ (Homeomorph.isQPoint_iff e (x := x)).mp (h (e x))⟩

private lemma isStrictQPoint_of_homeomorph (e : X ≃ₜ Y) {x : X} (hx : IsStrictQPoint x) :
    IsStrictQPoint (e x) := by
  rcases hx with ⟨U, hU_q, hU_cpt⟩
  refine ⟨fun n ↦ e.symm ⁻¹' U n, isQSequence_of_homeomorph e hU_q, ?_⟩
  have hinter : (⋂ n, e.symm ⁻¹' U n) = e '' (⋂ n, U n) := by
    ext y; constructor
    · exact fun hy ↦ ⟨e.symm y, Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mp hy n,
        e.apply_symm_apply y⟩
    · rintro ⟨z, hz, rfl⟩; exact Set.mem_iInter.mpr fun n ↦ by simpa using Set.mem_iInter.mp hz n
  exact hinter ▸ hU_cpt.image e.continuous.seqContinuous

/-- Being a strict $q$-point is preserved and reflected by homeomorphisms. -/
theorem Homeomorph.isStrictQPoint_iff (e : X ≃ₜ Y) {x : X} :
    IsStrictQPoint (e x) ↔ IsStrictQPoint x :=
  ⟨fun hy ↦ by simpa using isStrictQPoint_of_homeomorph e.symm hy, isStrictQPoint_of_homeomorph e⟩

/-- Being a strict $q$-space is invariant under homeomorphisms. -/
theorem Homeomorph.isStrictQSpace_iff (e : X ≃ₜ Y) : IsStrictQSpace X ↔ IsStrictQSpace Y :=
  ⟨fun h y ↦ by simpa using (Homeomorph.isStrictQPoint_iff e (x := e.symm y)).mpr (h (e.symm y)),
   fun h x ↦ (Homeomorph.isStrictQPoint_iff e (x := x)).mp (h (e x))⟩

private lemma isStrongQPoint_of_homeomorph (e : X ≃ₜ Y) {x : X} (hx : IsStrongQPoint x) :
    IsStrongQPoint (e x) := by
  rcases hx with ⟨U, hU_open, hU_seq⟩
  refine ⟨fun n ↦ e.symm ⁻¹' U n,
    fun n ↦ ⟨(hU_open n).1.preimage e.symm.continuous, by simp [(hU_open n).2]⟩, fun s hs ↦ ?_⟩
  obtain ⟨a, φ, hφ, hlim⟩ := hU_seq (e.symm ∘ s) fun n ↦ hs n
  have hcomp : e ∘ ((e.symm ∘ s) ∘ φ) = s ∘ φ := by ext i; simp
  exact ⟨e a, φ, hφ, hcomp ▸ (e.continuous.tendsto a).comp hlim⟩

/-- Being a strong $q$-point is preserved and reflected by homeomorphisms. -/
theorem Homeomorph.isStrongQPoint_iff (e : X ≃ₜ Y) {x : X} :
    IsStrongQPoint (e x) ↔ IsStrongQPoint x :=
  ⟨fun hy ↦ by simpa using isStrongQPoint_of_homeomorph e.symm hy, isStrongQPoint_of_homeomorph e⟩

/-- Being a strong $q$-space is invariant under homeomorphisms. -/
theorem Homeomorph.isStrongQSpace_iff (e : X ≃ₜ Y) : IsStrongQSpace X ↔ IsStrongQSpace Y :=
  ⟨fun h y ↦ by simpa using (Homeomorph.isStrongQPoint_iff e (x := e.symm y)).mpr (h (e.symm y)),
   fun h x ↦ (Homeomorph.isStrongQPoint_iff e (x := x)).mp (h (e x))⟩

private lemma isPseudocompactnessPoint_of_homeomorph (e : X ≃ₜ Y) {x : X}
    (hx : IsPseudocompactnessPoint x) : IsPseudocompactnessPoint (e x) := by
  rcases hx with ⟨U, hU_open, hU_pp⟩
  refine ⟨fun n ↦ e.symm ⁻¹' U n,
    fun n ↦ ⟨(hU_open n).1.preimage e.symm.continuous, by simp [(hU_open n).2]⟩, fun V hV ↦ ?_⟩
  obtain ⟨a, ha⟩ := hU_pp (fun n ↦ e ⁻¹' V n) fun n ↦
    ⟨(hV n).1.preimage e.continuous,
      let ⟨y, hy⟩ := (hV n).2.1; ⟨e.symm y, by simpa using hy⟩,
      fun w hw ↦ by simpa using (hV n).2.2 hw⟩
  exact ⟨e a, fun W hW ↦ (ha (e ⁻¹' W) (e.continuous.continuousAt.preimage_mem_nhds hW)).mono
    fun n ⟨w, hwW, hwV⟩ ↦ ⟨e w, hwW, hwV⟩⟩

/-- Being a pseudocompactness point is preserved and reflected by homeomorphisms. -/
theorem Homeomorph.isPseudocompactnessPoint_iff (e : X ≃ₜ Y) {x : X} :
    IsPseudocompactnessPoint (e x) ↔ IsPseudocompactnessPoint x :=
  ⟨fun hy ↦ by simpa using isPseudocompactnessPoint_of_homeomorph e.symm hy,
   isPseudocompactnessPoint_of_homeomorph e⟩

/-- Being a pointwise pseudocompact space is invariant under homeomorphisms. -/
theorem Homeomorph.isPointwisePseudocompactSpace_iff (e : X ≃ₜ Y) :
    IsPointwisePseudocompactSpace X ↔ IsPointwisePseudocompactSpace Y :=
  ⟨fun h y ↦ by
    simpa using (Homeomorph.isPseudocompactnessPoint_iff e (x := e.symm y)).mpr (h (e.symm y)),
   fun h x ↦ (Homeomorph.isPseudocompactnessPoint_iff e (x := x)).mp (h (e x))⟩

private lemma exists_clusterPt_of_antitone_nhdsBase_countablyCompact {U : ℕ → Set X} {K : Set X}
    (hanti : Antitone U) (hbase : IsCountableNhdsBaseAt U K) (hK : IsCountablyCompact K)
    {s : ℕ → X} (hs : ∀ n, s n ∈ U n) : ∃ a : X, MapClusterPt a Filter.atTop s := by
  by_contra hno; push Not at hno
  let W : ℕ → Set X := fun m ↦ (closure (s '' Set.Ici m))ᶜ
  have hW_open : ∀ m, IsOpen (W m) := fun _ ↦ isClosed_closure.isOpen_compl
  have hW_dir : Directed (· ⊆ ·) W := Monotone.directed_le fun i j hij ↦
    Set.compl_subset_compl.mpr (closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr hij)))
  have hKW : K ⊆ ⋃ m, W m := fun a _ ↦ by
    have hnot := mt mapClusterPt_atTop_iff_forall_mem_closure.mpr (hno a)
    push Not at hnot; obtain ⟨m, hm⟩ := hnot; exact Set.mem_iUnion.mpr ⟨m, hm⟩
  obtain ⟨m, hm⟩ := hK.elim_directed_cover W hW_open hKW hW_dir
  obtain ⟨n, hn⟩ := hbase.2 (W m) (hW_open m) hm
  exact hn (hanti (le_max_left n m) (hs (max n m)))
    (subset_closure ⟨max n m, le_max_right n m, rfl⟩)

/-- Any point belonging to a countably compact subset of countable character is a $q$-point. -/
theorem isQPoint_of_mem_isCountablyCompact_hasCountableCharacter {x : X} {K : Set X}
    (hx : x ∈ K) (hK : IsCountablyCompact K) (hchar : HasCountableCharacter K) : IsQPoint x := by
  rcases hchar with ⟨U₀, hU₀⟩
  obtain ⟨hanti, hbase⟩ := hU₀.antitone_biInter
  exact ⟨fun n ↦ ⋂ k ≤ n, U₀ k, fun n ↦ ⟨(hbase.1 n).1, (hbase.1 n).2 hx⟩, fun s hs ↦
    exists_clusterPt_of_antitone_nhdsBase_countablyCompact hanti hbase hK hs⟩

/-- Every feathered topological group is a $q$-space. -/
theorem IsFeatheredGroup.isQSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsFeatheredGroup G) : IsQSpace G := by
  intro x
  rcases hG with ⟨K, ⟨k₀, hk₀⟩, hK_cpt, hK_char⟩
  let e := Homeomorph.mulLeft (x * k₀⁻¹)
  have hx_mem : x ∈ e '' K := ⟨k₀, hk₀, by simp [e]⟩
  exact isQPoint_of_mem_isCountablyCompact_hasCountableCharacter
    hx_mem (hK_cpt.image e.continuous).isCountablyCompact
    (hK_char.image_of_continuous_isOpenMap e.continuous e.isOpenMap)

/-! ### 4. Decreasing open sequences, $M$-spaces, and sequentially perfect preimages -/

/-- For an antitone sequence `U : ℕ → Set X` of open sets satisfying
`(⋂ n, U n) = ⋂ n, closure (U n)`, every sequence `x n ∈ U n` has a cluster point in `X` if and
only if `U` is a countable neighborhood base at `⋂ n, U n` and `⋂ n, U n` is countably compact. -/
theorem lemma_decreasing_open_seq_clusterPt_iff {U : ℕ → Set X}
    (hopen : ∀ n, IsOpen (U n)) (hanti : Antitone U)
    (hinter : (⋂ n, U n) = ⋂ n, closure (U n)) :
    (∀ x : ℕ → X, (∀ n, x n ∈ U n) → ∃ a : X, MapClusterPt a Filter.atTop x) ↔
      (IsCountableNhdsBaseAt U (⋂ n, U n) ∧ IsCountablyCompact (⋂ n, U n)) := by
  have cluster_mem : ∀ {x : ℕ → X} {a : X}, (∀ n, x n ∈ U n) →
      MapClusterPt a Filter.atTop x → a ∈ ⋂ n, U n := fun hx ha ↦ by
    rw [hinter, Set.mem_iInter]; intro m
    refine closure_mono ?_ ((mapClusterPt_atTop_iff_forall_mem_closure.mp ha) m)
    rintro _ ⟨k, hk, rfl⟩; exact hanti hk (hx k)
  refine ⟨fun hseq ↦ ⟨⟨fun n ↦ ⟨hopen n, Set.iInter_subset U n⟩, fun O hO hCO ↦ ?_⟩, ?_⟩,
    fun ⟨hbase, hcpt⟩ x hx ↦
      exists_clusterPt_of_antitone_nhdsBase_countablyCompact hanti hbase hcpt hx⟩
  · by_contra hnot; push Not at hnot
    choose x hx using fun n ↦
      Set.nonempty_iff_ne_empty.mpr fun heq ↦ hnot n (Set.sdiff_eq_empty.mp heq)
    obtain ⟨a, ha⟩ := hseq x fun n ↦ (hx n).1
    exact closure_minimal (by rintro _ ⟨k, _, rfl⟩; exact (hx k).2) hO.isClosed_compl
      ((mapClusterPt_atTop_iff_forall_mem_closure.mp ha) 0)
      (hCO (cluster_mem (fun n ↦ (hx n).1) ha))
  · refine IsCountablyCompact.of_seq_clusterPt fun y hy ↦ ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hy
    have hz : ∀ n, y (n + N) ∈ U n := fun n ↦ Set.mem_iInter.mp (hN _ (Nat.le_add_left N n)) n
    obtain ⟨a, haz⟩ := hseq (fun n ↦ y (n + N)) hz
    refine ⟨a, cluster_mem hz haz, mapClusterPt_atTop_iff_forall_mem_closure.mpr fun k ↦ ?_⟩
    refine closure_mono ?_ ((mapClusterPt_atTop_iff_forall_mem_closure.mp haz) k)
    rintro _ ⟨m, hm, rfl⟩; exact ⟨m + N, le_trans hm (Nat.le_add_right m N), rfl⟩

private theorem isQSequence_preimage_of_isQuasiPerfectMap {f : X → Y} (hf : IsQuasiPerfectMap f)
    {x : X} {U : ℕ → Set Y} (hU_mem : ∀ n, f x ∈ U n ∧ IsOpen (U n))
    (hU_basis : Filter.HasAntitoneBasis (nhds (f x)) U) :
    IsQSequence (fun n ↦ f ⁻¹' U n) x := by
  refine ⟨fun n ↦ ⟨(hU_mem n).2.preimage hf.1, (hU_mem n).1⟩, fun s hs ↦ ?_⟩
  have hfs_lim : Filter.Tendsto (f ∘ s) Filter.atTop (nhds (f x)) :=
    hU_basis.toHasBasis.tendsto_right_iff.mpr fun n _ ↦
      Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hU_basis.antitone hm (hs m)⟩
  have hfx_mem : ∀ k : ℕ, f x ∈ f '' closure (s '' Set.Ici k) := fun k ↦
    closure_minimal (Set.image_mono subset_closure) (hf.2.1 _ isClosed_closure) <|
      mem_closure_of_tendsto (hfs_lim.comp (Filter.tendsto_add_atTop_nat k)) <|
        Filter.Eventually.of_forall fun m ↦ ⟨s (m + k), ⟨m + k, Nat.le_add_left k m, rfl⟩, rfl⟩
  choose a ha_cl ha_eq using hfx_mem
  obtain ⟨a₀, _, ha₀_cl⟩ := (hf.2.2 (f x)).seq_clusterPt a (Filter.Eventually.of_forall ha_eq)
  refine ⟨a₀, mapClusterPt_atTop_iff_forall_mem_closure.mpr fun k ↦ ?_⟩
  refine closure_minimal ?_ isClosed_closure
    ((mapClusterPt_atTop_iff_forall_mem_closure.mp ha₀_cl) k)
  rintro _ ⟨m, hm, rfl⟩; exact closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr hm)) (ha_cl m)

/-- The domain of a quasi-perfect mapping into a first-countable space is a $q$-space. -/
theorem isQSpace_of_isQuasiPerfectMap_firstCountable [FirstCountableTopology Y]
    {f : X → Y} (hf : IsQuasiPerfectMap f) : IsQSpace X := by
  intro x
  obtain ⟨U, hU_mem, hU_basis⟩ := (nhds_basis_opens (f x)).exists_antitone_subbasis
  exact ⟨fun n ↦ f ⁻¹' U n, isQSequence_preimage_of_isQuasiPerfectMap hf hU_mem hU_basis⟩

/-- Every $M$-space is a $q$-space. -/
theorem IsMSpace.isQSpace {Z : Type u} [TopologicalSpace Z] (hZ : IsMSpace Z) : IsQSpace Z :=
  let ⟨_, _, _, _, _, hqp⟩ := hZ; isQSpace_of_isQuasiPerfectMap_firstCountable hqp

/-- Every open quasi-perfect preimage of a metrizable space is a $q$-space. -/
theorem IsOpenQuasiPerfectPreimageOfMetrizable.isQSpace {Z : Type u} [TopologicalSpace Z]
    (hZ : IsOpenQuasiPerfectPreimageOfMetrizable Z) : IsQSpace Z := hZ.isMSpace.isQSpace

/-- If `f : X → Y` is a sequentially perfect mapping into a first-countable space `Y`, then `X` is
a strict $q$-space. -/
theorem isStrictQSpace_of_isSeqPerfectMap_firstCountable [FirstCountableTopology Y]
    {f : X → Y} (hf : IsSeqPerfectMap f) : IsStrictQSpace X := by
  intro x
  obtain ⟨U, hU_mem, hU_basis⟩ := (nhds_basis_opens (f x)).exists_antitone_subbasis
  refine ⟨fun n ↦ f ⁻¹' U n,
    isQSequence_preimage_of_isQuasiPerfectMap hf.isQuasiPerfectMap hU_mem hU_basis, fun w hw ↦ ?_⟩
  have hfx_mem : ∀ k : ℕ, f x ∈ f '' closure {w k} := fun k ↦ by
    have hcl : f x ∈ closure {f (w k)} := mem_closure_iff_nhds.mpr fun W hW ↦ by
      obtain ⟨n, -, hnW⟩ := hU_basis.toHasBasis.mem_iff.mp hW
      exact ⟨f (w k), hnW (Set.mem_iInter.mp (hw k) n), rfl⟩
    exact closure_minimal (by rintro _ rfl; exact ⟨w k, subset_closure rfl, rfl⟩)
      (hf.2.1 _ isClosed_closure) hcl
  choose a ha_cl ha_eq using hfx_mem
  obtain ⟨a₀, ha₀_mem, φ, hφ, ha₀_lim⟩ := hf.2.2 (f x) ha_eq
  refine ⟨a₀, Set.mem_iInter.mpr fun n ↦ ?_, φ, hφ,
    Filter.tendsto_iff_forall_eventually_mem.mpr fun W hW ↦ ?_⟩
  · change f a₀ ∈ U n; rw [ha₀_mem]; exact (hU_mem n).1
  · obtain ⟨O, hOW, hO_open, ha₀O⟩ := mem_nhds_iff.mp hW
    refine (ha₀_lim.eventually (hO_open.mem_nhds ha₀O)).mono fun i hi ↦ ?_
    obtain ⟨_, hwO, hw_eq⟩ := mem_closure_iff.mp (ha_cl (φ i)) O hO_open hi
    rw [Set.mem_singleton_iff] at hw_eq; rw [hw_eq] at hwO; exact hOW hwO

/-- Every open sequentially perfect preimage of a metrizable space is a strict $q$-space. -/
theorem IsOpenSeqPerfectPreimageOfMetrizable.isStrictQSpace {Z : Type u} [TopologicalSpace Z]
    (hZ : IsOpenSeqPerfectPreimageOfMetrizable Z) : IsStrictQSpace Z :=
  let ⟨_, _, _, _, _, _, hsp⟩ := hZ; isStrictQSpace_of_isSeqPerfectMap_firstCountable hsp

private theorem isSeqCompact_insert_range_of_tendsto {u : ℕ → Y} {y₀ : Y}
    (hu : Filter.Tendsto u Filter.atTop (nhds y₀)) : IsSeqCompact (insert y₀ (Set.range u)) := by
  intro v hv
  by_cases hfreq : ∃ᶠ k in Filter.atTop, v k = y₀
  · obtain ⟨ψ, hψ_mono, hψ_eq⟩ := Filter.extraction_of_frequently_atTop hfreq
    exact ⟨y₀, Set.mem_insert y₀ _, ψ, hψ_mono, tendsto_const_nhds.congr fun j ↦ (hψ_eq j).symm⟩
  · obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (Filter.not_frequently.mp hfreq)
    choose m hm using fun k ↦ (hv (k + K₀)).resolve_left (hK₀ (k + K₀) (Nat.le_add_left K₀ k))
    by_cases hrep : ∃ r : ℕ, ∃ᶠ k in Filter.atTop, m k = r
    · obtain ⟨r, hr⟩ := hrep
      obtain ⟨ψ, hψ_mono, hψ_eq⟩ := Filter.extraction_of_frequently_atTop hr
      refine ⟨u r, Set.mem_insert_of_mem y₀ ⟨r, rfl⟩, fun j ↦ ψ j + K₀,
        fun i j hij ↦ Nat.add_lt_add_right (hψ_mono hij) K₀, tendsto_const_nhds.congr fun j ↦ ?_⟩
      change u r = v (ψ j + K₀); rw [← hm (ψ j), hψ_eq j]
    · push Not at hrep
      have hm_top : Filter.Tendsto m Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop.mpr fun N ↦
          ((Set.finite_lt_nat N).eventually_all.mpr fun r _ ↦
            Filter.not_frequently.mp (by simpa [Classical.not_not] using hrep r)).mono fun k hk ↦
              le_of_not_gt fun hlt ↦ hk (m k) hlt rfl
      exact ⟨y₀, Set.mem_insert y₀ _, fun k ↦ k + K₀,
        fun i j hij ↦ Nat.add_lt_add_right hij K₀, (hu.comp hm_top).congr fun k ↦ hm k⟩

/-- Backward direction of strong $q$-space invariance: if `f : X → Y` is strongly sequentially
perfect and `Y` is a strong $q$-space, then `X` is a strong $q$-space. -/
theorem isStrongQSpace_of_isStronglySeqPerfectMap {f : X → Y}
    (hf_ssp : IsStronglySeqPerfectMap f) (hY : IsStrongQSpace Y) : IsStrongQSpace X := by
  intro x
  obtain ⟨U, hU_open, hU_seq⟩ := hY (f x)
  refine ⟨fun n ↦ f ⁻¹' U n,
    fun n ↦ ⟨(hU_open n).1.preimage hf_ssp.1, (hU_open n).2⟩, fun s hs ↦ ?_⟩
  obtain ⟨y₀, φ, hφ, hy₀⟩ := hU_seq (f ∘ s) fun n ↦ hs n
  have hF_cpt := hf_ssp.2.2 _ (isSeqCompact_insert_range_of_tendsto hy₀)
  obtain ⟨a, _, ψ, hψ, ha_lim⟩ := hF_cpt (x := s ∘ φ) fun i ↦ Set.mem_insert_of_mem y₀ ⟨i, rfl⟩
  exact ⟨a, φ ∘ ψ, hφ.comp hψ, ha_lim⟩

/-- Backward direction of strong $q$-space invariance under open strongly sequentially perfect
mappings (retaining the source statement's `IsOpenMap f` hypothesis implicitly). -/
theorem isStrongQSpace_of_isOpenMap_isStronglySeqPerfectMap {f : X → Y}
    {_hf_open : IsOpenMap f} (hf_ssp : IsStronglySeqPerfectMap f) (hY : IsStrongQSpace Y) :
    IsStrongQSpace X := isStrongQSpace_of_isStronglySeqPerfectMap hf_ssp hY

/-- Forward direction of strong $q$-space transfer: a surjective continuous open image of a strong
$q$-space is a strong $q$-space. -/
theorem IsStrongQSpace.of_continuous_isOpenMap_surjective {f : X → Y}
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f)
    (hX : IsStrongQSpace X) : IsStrongQSpace Y := by
  intro y; obtain ⟨x, rfl⟩ := hf_surj y; obtain ⟨U, hU_open, hU_seq⟩ := hX x
  refine ⟨fun n ↦ f '' U n,
    fun n ↦ ⟨hf_open _ (hU_open n).1, ⟨x, (hU_open n).2, rfl⟩⟩, fun t ht ↦ ?_⟩
  choose s hs_mem hs_eq using ht
  obtain ⟨a, φ, hφ, ha_lim⟩ := hU_seq s hs_mem
  have hcomp : (f ∘ s) ∘ φ = t ∘ φ := funext fun i ↦ hs_eq (φ i)
  exact ⟨f a, φ, hφ, hcomp ▸ (hf_cont.tendsto a).comp ha_lim⟩

/-- For a surjective open strongly sequentially perfect mapping `f : X → Y`, `X` is a strong
$q$-space if and only if `Y` is a strong $q$-space. -/
theorem isStrongQSpace_iff_of_isOpenMap_isStronglySeqPerfectMap_surjective {f : X → Y}
    (hf_surj : Function.Surjective f) (hf_open : IsOpenMap f)
    (hf_ssp : IsStronglySeqPerfectMap f) : IsStrongQSpace X ↔ IsStrongQSpace Y :=
  ⟨IsStrongQSpace.of_continuous_isOpenMap_surjective hf_ssp.1 hf_open hf_surj,
   isStrongQSpace_of_isStronglySeqPerfectMap hf_ssp⟩

/-- Every open strongly sequentially perfect preimage of a metrizable space is a strong
$q$-space. -/
theorem IsOpenStronglySeqPerfectPreimageOfMetrizable.isStrongQSpace
    {Z : Type u} [TopologicalSpace Z] (hZ : IsOpenStronglySeqPerfectPreimageOfMetrizable Z) :
    IsStrongQSpace Z :=
  let ⟨_, _, _, _, _, _, hssp⟩ := hZ
  isStrongQSpace_of_isStronglySeqPerfectMap hssp FirstCountableTopology.isStrongQSpace

end QPointsAndPseudocompactness

/-! ### 5. Compact Hausdorff counterexample without surjectivity -/

section NonSurjectiveCounterexample

/-- The uncountable Cantor cube `2^(𝒫(ℕ) × 2^ℕ)`, a compact Hausdorff space that is not a strong
$q$-space. -/
abbrev UncountableCantorCube : Type := (Set ℕ × (ℕ → Bool)) → Bool

private lemma exists_set_nat_not_mem_of_countable {S : Set (Set ℕ)} (hS : S.Countable) :
    ∃ A₀ : Set ℕ, A₀ ∉ S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, Set.notMem_empty ∅⟩
  · obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
    refine ⟨{m : ℕ | m ∉ f m}, fun ⟨m, hm⟩ ↦ not_iff_self (a := m ∈ f m) ?_⟩
    conv_rhs => rw [hm]
    rfl

/-- `UncountableCantorCube` is a compact Hausdorff space that fails to be a strong $q$-space. -/
theorem not_isStrongQSpace_uncountableCantorCube : ¬ IsStrongQSpace UncountableCantorCube := by
  classical
  intro hstrong
  let x₀ : UncountableCantorCube := fun _ ↦ false
  obtain ⟨U, hU_open, hU_seq⟩ := hstrong x₀
  have hcyl : ∀ n : ℕ, ∃ I : Set (Set ℕ × (ℕ → Bool)),
      I.Finite ∧ {y : UncountableCantorCube | ∀ p ∈ I, y p = false} ⊆ U n := fun n ↦ by
    obtain ⟨I, hI_fin, t, ht_nhds, hIt_sub⟩ :=
      Filter.mem_pi.mp (nhds_pi (a := x₀) ▸ (hU_open n).1.mem_nhds (hU_open n).2)
    refine ⟨I, hI_fin, fun y hy ↦ hIt_sub fun p hp ↦ ?_⟩
    have hfalse : y p = x₀ p := hy p hp
    exact hfalse ▸ mem_of_mem_nhds (ht_nhds p)
  choose I hI_fin hI_sub using hcyl
  obtain ⟨A₀, hA₀⟩ := exists_set_nat_not_mem_of_countable
    (Set.countable_iUnion fun n ↦ (hI_fin n).countable.image Prod.fst)
  let s : ℕ → UncountableCantorCube := fun n p ↦ if p.1 = A₀ then p.2 n else false
  have hs_mem : ∀ n, s n ∈ U n := fun n ↦ hI_sub n fun p hp ↦ by
    have hp_ne : p.1 ≠ A₀ := fun heq ↦ hA₀ (Set.mem_iUnion.mpr ⟨n, p, hp, heq⟩)
    simp [s, hp_ne]
  obtain ⟨a, φ, hφ, ha_lim⟩ := hU_seq s hs_mem
  let g₀ : ℕ → Bool := fun m ↦
    if h : ∃ k, φ k = m then decide (Classical.choose h % 2 = 0) else false
  have hg₀_φ : ∀ k : ℕ, g₀ (φ k) = decide (k % 2 = 0) := fun k ↦ by
    have hex : ∃ k', φ k' = φ k := ⟨k, rfl⟩
    simp [g₀, hex, hφ.injective (Classical.choose_spec hex)]
  let p₀ : Set ℕ × (ℕ → Bool) := (A₀, g₀)
  have hosc : Filter.Tendsto (fun k : ℕ ↦ decide (k % 2 = 0)) Filter.atTop (nhds (a p₀)) :=
    (((continuous_apply p₀).tendsto a).comp ha_lim).congr fun k ↦ by
      change (if A₀ = A₀ then g₀ (φ k) else false) = _; simp [hg₀_φ k]
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp <|
    hosc.eventually ((isOpen_discrete ({a p₀} : Set Bool)).mem_nhds rfl)
  have heven : true = a p₀ := by simpa using hK (2 * K) (by omega)
  have hodd : false = a p₀ := by simpa using hK (2 * K + 1) (by omega)
  exact Bool.noConfusion (heven.trans hodd.symm)

/-- `Unit ⊕ UncountableCantorCube` fails to be a strong $q$-space. -/
theorem not_isStrongQSpace_unit_sum_uncountableCantorCube :
    ¬ IsStrongQSpace (Unit ⊕ UncountableCantorCube) := by
  intro hsum; apply not_isStrongQSpace_uncountableCantorCube; intro x
  obtain ⟨W, hW_open, hW_seq⟩ := hsum (Sum.inr x)
  refine ⟨fun n ↦ Sum.inr ⁻¹' W n,
    fun n ↦ ⟨(hW_open n).1.preimage continuous_inr, (hW_open n).2⟩, fun s hs ↦ ?_⟩
  obtain ⟨z, φ, hφ, hz_lim⟩ := hW_seq (Sum.inr ∘ s) fun n ↦ hs n
  obtain ⟨a, rfl⟩ : z ∈ Set.range (Sum.inr : UncountableCantorCube → _) :=
    IsClosed.mem_of_tendsto isClosed_range_inr hz_lim
      (Filter.Eventually.of_forall fun i ↦ ⟨s (φ i), rfl⟩)
  have hz_lim' : Filter.Tendsto (Sum.inr ∘ (s ∘ φ)) Filter.atTop (nhds (Sum.inr a)) := hz_lim
  exact ⟨a, φ, hφ, Topology.IsOpenEmbedding.inr.isInducing.tendsto_nhds_iff.mpr hz_lim'⟩

/-- Concrete compact Hausdorff counterexample showing that an open strongly sequentially perfect
map `f : X → Y` without surjectivity need not preserve `IsStrongQSpace`:
`Sum.inl : Unit → Unit ⊕ UncountableCantorCube` is open and strongly sequentially perfect between
compact Hausdorff spaces, `Unit` is a strong $q$-space, and `Unit ⊕ UncountableCantorCube` is not a
strong $q$-space. -/
theorem counterexample_open_stronglySeqPerfect_not_strongQSpace :
    CompactSpace Unit ∧ T2Space Unit ∧
      CompactSpace (Unit ⊕ UncountableCantorCube) ∧
      T2Space (Unit ⊕ UncountableCantorCube) ∧
      IsOpenMap (Sum.inl : Unit → Unit ⊕ UncountableCantorCube) ∧
      IsStronglySeqPerfectMap (Sum.inl : Unit → Unit ⊕ UncountableCantorCube) ∧
      IsStrongQSpace Unit ∧
      ¬ IsStrongQSpace (Unit ⊕ UncountableCantorCube) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    Topology.IsOpenEmbedding.inl.isOpenMap,
    ⟨continuous_inl, Topology.IsClosedEmbedding.inl.isClosedMap, fun _ _ u hu ↦
      ⟨(), Subsingleton.elim () (u 0) ▸ hu 0, id, strictMono_id,
        tendsto_const_nhds.congr fun n ↦ Subsingleton.elim () (u n)⟩⟩,
    FirstCountableTopology.isStrongQSpace, not_isStrongQSpace_unit_sum_uncountableCantorCube⟩

end NonSurjectiveCounterexample

/-! ### 6. Pseudometric separation quotients and relative pseudocompactness pullbacks -/

section PseudometricAndPseudocompactPullback

/-- In any pseudometric space `(X, d)`, two points have the same image in `SeparationQuotient X` if
and only if their pseudometric distance is zero, confirming that `SeparationQuotient X` models the
equivalence-class quotient `X / d` with the quotient topology. -/
theorem separationQuotientMk_eq_iff_dist_eq_zero {X : Type*} [PseudoMetricSpace X] {x y : X} :
    SeparationQuotient.mk x = SeparationQuotient.mk y ↔ dist x y = 0 :=
  SeparationQuotient.mk_eq_mk.trans Metric.inseparable_iff

/-- The separation quotient `SeparationQuotient X` of a pseudometric space is metrizable. -/
theorem metrizableSpace_separationQuotient (X : Type*) [PseudoMetricSpace X] :
    TopologicalSpace.MetrizableSpace (SeparationQuotient X) := inferInstance

/-- For a pseudometric space `X`, `SeparationQuotient.mk : X → SeparationQuotient X` is open. -/
theorem isOpenMap_separationQuotientMk (X : Type*) [PseudoMetricSpace X] :
    IsOpenMap (SeparationQuotient.mk : X → SeparationQuotient X) :=
  SeparationQuotient.isOpenMap_mk

/-- For any pseudometric space `X`, `SeparationQuotient.mk : X → SeparationQuotient X` pulls every
$r$-pseudocompact subset `F` of `SeparationQuotient X` back to an $r$-pseudocompact subset of `X`.
-/
theorem isRelPseudocompact_preimage_separationQuotientMk {X : Type*} [PseudoMetricSpace X]
    {F : Set (SeparationQuotient X)} (hF : IsRelPseudocompact F) :
    IsRelPseudocompact (SeparationQuotient.mk ⁻¹' F) := by
  intro γ hγ_inf hγ
  have hinj : Set.InjOn (fun U : Set X ↦ SeparationQuotient.mk '' U) γ := by
    intro U₁ hU₁ U₂ hU₂ heq
    have heq' : SeparationQuotient.mk '' U₁ = SeparationQuotient.mk '' U₂ := heq
    rw [← SeparationQuotient.preimage_image_mk_open (hγ U₁ hU₁).1,
        ← SeparationQuotient.preimage_image_mk_open (hγ U₂ hU₂).1, heq']
  obtain ⟨z, hzF, hz_acc⟩ := hF ((fun U ↦ SeparationQuotient.mk '' U) '' γ) (hγ_inf.image hinj) (by
    rintro V ⟨U, hU, rfl⟩
    obtain ⟨x, hxU, hpxF⟩ := (hγ U hU).2
    exact ⟨SeparationQuotient.isOpenMap_mk U (hγ U hU).1, SeparationQuotient.mk x, ⟨x, hxU, rfl⟩,
      hpxF⟩)
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk z
  refine ⟨a, hzF, fun W hW ↦ ?_⟩
  obtain ⟨W₀, hW₀W, hW₀_open, haW₀⟩ := mem_nhds_iff.mp hW
  have hinf' := hz_acc _ ((SeparationQuotient.isOpenMap_mk W₀ hW₀_open).mem_nhds ⟨a, haW₀, rfl⟩)
  have hsub : {V ∈ (fun U ↦ SeparationQuotient.mk '' U) '' γ |
      (SeparationQuotient.mk '' W₀ ∩ V).Nonempty} ⊆
      (fun U ↦ SeparationQuotient.mk '' U) '' {U ∈ γ | (W ∩ U).Nonempty} := by
    rintro V ⟨⟨U, hU, rfl⟩, ⟨_, ⟨w, hwW₀, rfl⟩, hw_pU⟩⟩
    have hmem : w ∈ SeparationQuotient.mk ⁻¹' (SeparationQuotient.mk '' U) := hw_pU
    rw [SeparationQuotient.preimage_image_mk_open (hγ U hU).1] at hmem
    exact ⟨U, ⟨hU, ⟨w, hW₀W hwW₀, hmem⟩⟩, rfl⟩
  by_contra hnot_inf
  exact hinf' (((Set.not_infinite.mp hnot_inf).image (fun U ↦ SeparationQuotient.mk '' U)).subset
    hsub)

/-- If a sequence `y : ℕ → Y` converges to `y₀ : Y`, then `Set.range y ∪ {y₀}` is relatively
pseudocompact in `Y`. -/
theorem isRelPseudocompact_range_union_singleton_of_tendsto {Y : Type*} [TopologicalSpace Y]
    {y : ℕ → Y} {y₀ : Y} (hy : Filter.Tendsto y Filter.atTop (nhds y₀)) :
    IsRelPseudocompact (Set.range y ∪ {y₀}) := by
  rw [isRelPseudocompact_iff_seq]
  intro O hO
  by_cases hy₀_acc : IsSetSeqAccPt y₀ O
  · exact ⟨y₀, Or.inr rfl, hy₀_acc⟩
  · simp only [isSetSeqAccPt_iff, not_forall] at hy₀_acc
    obtain ⟨W, hW_nhds, hW_not_freq⟩ := hy₀_acc
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Filter.not_frequently.mp hW_not_freq)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hy hW_nhds)
    have hfin_hit : ∀ n ≥ N₁, ∃ k < K, y k ∈ O n := fun n hn ↦ by
      obtain ⟨z, hzO, hz_mem⟩ := (hO n).2
      rcases hz_mem with ⟨k, rfl⟩ | h_eq
      · exact ⟨k, lt_of_not_ge fun hk_ge ↦ hN₁ n hn ⟨y k, hK k hk_ge, hzO⟩, hzO⟩
      · rw [Set.mem_singleton_iff] at h_eq
        exact (hN₁ n hn ⟨y₀, mem_of_mem_nhds hW_nhds, h_eq ▸ hzO⟩).elim
    have hex_freq : ∃ k < K, ∃ᶠ n in Filter.atTop, y k ∈ O n := by
      by_contra hnone; push Not at hnone
      have hall : ∀ᶠ n in Filter.atTop, ∀ k < K, y k ∉ O n :=
        (Set.finite_lt_nat K).eventually_all.mpr fun k hk ↦
          Filter.not_frequently.mp (by simpa using hnone k hk)
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hall
      obtain ⟨k, hk, hyk⟩ := hfin_hit (max N₁ N₂) (le_max_left N₁ N₂)
      exact hN₂ (max N₁ N₂) (le_max_right N₁ N₂) k hk hyk
    obtain ⟨k₀, _, hk₀_freq⟩ := hex_freq
    exact ⟨y k₀, Or.inl ⟨k₀, rfl⟩, fun V hV ↦
      hk₀_freq.mono fun n hn ↦ ⟨y k₀, mem_of_mem_nhds hV, hn⟩⟩

/-- If `f : X → Y` is a continuous mapping into a first-countable space `Y` such that `f ⁻¹' F` is
$r$-pseudocompact in `X` for every $r$-pseudocompact set `F ⊆ Y`, then `X` is pointwise
pseudocompact. -/
theorem isPointwisePseudocompactSpace_of_continuous_preimage_relPseudocompact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [FirstCountableTopology Y]
    {f : X → Y} (hf_cont : Continuous f)
    (hf_pull : ∀ F : Set Y, IsRelPseudocompact F → IsRelPseudocompact (f ⁻¹' F)) :
    IsPointwisePseudocompactSpace X := by
  intro x
  obtain ⟨U, hU_mem, hU_basis⟩ := (nhds_basis_opens (f x)).exists_antitone_subbasis
  refine ⟨fun n ↦ f ⁻¹' U n,
    fun n ↦ ⟨(hU_mem n).2.preimage hf_cont, (hU_mem n).1⟩, fun V hV ↦ ?_⟩
  choose s hsV using fun n ↦ (hV n).2.1
  let y : ℕ → Y := fun n ↦ f (s n)
  have hy_lim : Filter.Tendsto y Filter.atTop (nhds (f x)) :=
    hU_basis.toHasBasis.tendsto_right_iff.mpr fun n _ ↦
      Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hU_basis.antitone hm ((hV m).2.2 (hsV m))⟩
  have hF_pre := hf_pull _ (isRelPseudocompact_range_union_singleton_of_tendsto hy_lim)
  obtain ⟨a, _, ha_acc⟩ := isRelPseudocompact_iff_seq.mp hF_pre V fun n ↦
    ⟨(hV n).1, ⟨s n, hsV n, Or.inl ⟨n, rfl⟩⟩⟩
  exact ⟨a, ha_acc⟩

/-- If `f : X → Y` is a continuous open surjective mapping onto a first-countable space `Y`
pulling back $r$-pseudocompact subsets to $r$-pseudocompact subsets, then `X` is pointwise
pseudocompact. -/
theorem isPointwisePseudocompactSpace_of_isOpenMap_preimage_relPseudocompact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [FirstCountableTopology Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f)
    (hf_pull : ∀ F : Set Y, IsRelPseudocompact F → IsRelPseudocompact (f ⁻¹' F)) :
    IsPointwisePseudocompactSpace X := by
  intro x
  obtain ⟨U, hU_mem, hU_basis⟩ := (nhds_basis_opens (f x)).exists_antitone_subbasis
  refine ⟨fun n ↦ f ⁻¹' U n,
    fun n ↦ ⟨(hU_mem n).2.preimage hf_cont, (hU_mem n).1⟩, fun V hV ↦ ?_⟩
  have hopen_fV : ∀ n, IsOpen (f '' V n) ∧ (f '' V n).Nonempty ∧ f '' V n ⊆ U n := fun n ↦
    ⟨hf_open _ (hV n).1, (hV n).2.1.image f, Set.image_subset_iff.mpr (hV n).2.2⟩
  choose y hy_fV using fun n ↦ (hopen_fV n).2.1
  have hy_lim : Filter.Tendsto y Filter.atTop (nhds (f x)) :=
    hU_basis.toHasBasis.tendsto_right_iff.mpr fun n _ ↦
      Filter.eventually_atTop.mpr ⟨n, fun m hm ↦
        hU_basis.antitone hm ((hopen_fV m).2.2 (hy_fV m))⟩
  have hsurj_range : f '' (Set.univ : Set X) = Set.univ := Set.image_univ.trans hf_surj.range_eq
  have hF_rel : IsRelPseudocompact ((Set.range y ∪ {f x}) ∩ f '' Set.univ) := by
    rw [hsurj_range, Set.inter_univ]
    exact isRelPseudocompact_range_union_singleton_of_tendsto hy_lim
  obtain ⟨a, _, ha_acc⟩ := isRelPseudocompact_iff_seq.mp (hf_pull _ hF_rel) V fun n ↦ by
    obtain ⟨w, hwV, hfw⟩ := hy_fV n
    exact ⟨(hV n).1, ⟨w, hwV, Or.inl ⟨n, hfw.symm⟩, ⟨w, trivial, rfl⟩⟩⟩
  exact ⟨a, ha_acc⟩

/-- Surjective continuous open preimage of a metrizable space pulling back $r$-pseudocompact
subsets. -/
def IsOpenRelPseudocompactPreimageOfMetrizable (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (M : Type u) (_ : TopologicalSpace M), TopologicalSpace.MetrizableSpace M ∧
    ∃ f : X → M, Function.Surjective f ∧ Continuous f ∧ IsOpenMap f ∧
      ∀ F : Set M, IsRelPseudocompact F → IsRelPseudocompact (f ⁻¹' F)
lemma isOpenRelPseudocompactPreimageOfMetrizable_def (X : Type u) [TopologicalSpace X] :
    IsOpenRelPseudocompactPreimageOfMetrizable X = ∃ (M : Type u) (_ : TopologicalSpace M),
      TopologicalSpace.MetrizableSpace M ∧
        ∃ f : X → M, Function.Surjective f ∧ Continuous f ∧ IsOpenMap f ∧
          ∀ F : Set M, IsRelPseudocompact F → IsRelPseudocompact (f ⁻¹' F) := rfl
@[simp, grind =] lemma isOpenRelPseudocompactPreimageOfMetrizable_iff {X : Type u}
    [TopologicalSpace X] :
    IsOpenRelPseudocompactPreimageOfMetrizable X ↔ ∃ (M : Type u) (_ : TopologicalSpace M),
      TopologicalSpace.MetrizableSpace M ∧
        ∃ f : X → M, Function.Surjective f ∧ Continuous f ∧ IsOpenMap f ∧
          ∀ F : Set M, IsRelPseudocompact F → IsRelPseudocompact (f ⁻¹' F) := Iff.rfl

/-- Every space admitting a continuous open surjective map onto a metrizable space that pulls back
$r$-pseudocompact subsets is pointwise pseudocompact. -/
theorem IsOpenRelPseudocompactPreimageOfMetrizable.isPointwisePseudocompactSpace
    {X : Type u} [TopologicalSpace X] (hX : IsOpenRelPseudocompactPreimageOfMetrizable X) :
    IsPointwisePseudocompactSpace X :=
  let ⟨_, _, _, _, _, hf_cont, _, hf_pull⟩ := hX
  isPointwisePseudocompactSpace_of_continuous_preimage_relPseudocompact hf_cont hf_pull

private lemma isRelPseudocompact_image_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {A : Set X}
    (hA : IsRelPseudocompact A) : IsRelPseudocompact (e '' A) := by
  rw [isRelPseudocompact_iff_seq] at hA ⊢
  intro O hO
  obtain ⟨a, haA, ha_acc⟩ := hA (fun n ↦ e ⁻¹' O n) fun n ↦ by
    obtain ⟨_, hyO, x, hxA, rfl⟩ := (hO n).2
    exact ⟨(hO n).1.preimage e.continuous, ⟨x, hyO, hxA⟩⟩
  exact ⟨e a, ⟨a, haA, rfl⟩, fun W hW ↦
    (ha_acc (e ⁻¹' W) (e.continuous.continuousAt.preimage_mem_nhds hW)).mono
      fun n ⟨x, hxW, hxO⟩ ↦ ⟨e x, hxW, hxO⟩⟩

/-- Homeomorphisms preserve and reflect $r$-pseudocompactness of subsets. -/
theorem Homeomorph.isRelPseudocompact_image_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {A : Set X} :
    IsRelPseudocompact (e '' A) ↔ IsRelPseudocompact A :=
  ⟨fun h ↦ e.symm_image_image A ▸ isRelPseudocompact_image_of_homeomorph e.symm h,
   isRelPseudocompact_image_of_homeomorph e⟩

/-- `IsOpenRelPseudocompactPreimageOfMetrizable` is invariant under homeomorphisms. -/
theorem Homeomorph.isOpenRelPseudocompactPreimageOfMetrizable_iff {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsOpenRelPseudocompactPreimageOfMetrizable X ↔
      IsOpenRelPseudocompactPreimageOfMetrizable Y :=
  ⟨fun ⟨M, tM, hM, f, hs, hc, ho, hp⟩ ↦ ⟨M, tM, hM, f ∘ e.symm, hs.comp e.symm.surjective,
    hc.comp e.symm.continuous, ho.comp e.symm.isOpenMap, fun F hF ↦
      preimage_comp_homeomorph_eq f e.symm F ▸ isRelPseudocompact_image_of_homeomorph e (hp F hF)⟩,
   fun ⟨M, tM, hM, f, hs, hc, ho, hp⟩ ↦ ⟨M, tM, hM, f ∘ e, hs.comp e.surjective,
    hc.comp e.continuous, ho.comp e.isOpenMap, fun F hF ↦
      preimage_comp_homeomorph_eq f e F ▸ isRelPseudocompact_image_of_homeomorph e.symm (hp F hF)⟩⟩

end PseudometricAndPseudocompactPullback

end Papers.arxiv_2311_08814
