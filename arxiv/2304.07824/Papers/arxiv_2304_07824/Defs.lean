module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Balcerzak, Lubica Hola, Dusan Holy,
   "Properties of equi-Baire 1 and equi-Lebesgue families of functions", arXiv:2304.07824,
   https://arxiv.org/abs/2304.07824v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BaireOne
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# Definitions for Equi-Baire 1 and Equi-Lebesgue Families of Functions

Core definitions and API lemmas for the formalization of Marek Balcerzak, Ľubica Holá, and
Dušan Holý, *Properties of equi-Baire 1 and equi-Lebesgue families of functions*
(`arXiv:2304.07824`, `main.tex`).

Every definition reuses canonical `Mathlib` and `PaperLib` carriers (`Descriptive.IsBaireOne`,
`Descriptive.IsBoldfaceSigma0 2`, `IsGδ`, `Set.EquicontinuousAt`, `EquicontinuousOn`,
`Metric.ediam`, `Bornology.IsBounded`, `BaireSpace`, `ContinuousMap`), and metric diameter bounds
use `Metric.ediam` (guarded against unbounded sets where `Metric.diam` defaults to `0`).

## Main declarations

- `Papers.arxiv_2304_07824.IsEpsDiscrete`: $\varepsilon$-discrete subsets of a metric space.
- `Papers.arxiv_2304_07824.HasLebesgueProperty`: the Lebesgue closed-cover property for a map.
- `Papers.arxiv_2304_07824.HasLTZProperty`: the Lee–Tang–Zhao $\varepsilon$-$\delta$ property.
- `Papers.arxiv_2304_07824.IsHereditarilyBaire`: hereditarily Baire topological spaces.
- `Papers.arxiv_2304_07824.IsEquiBaireOne`: equi-Baire 1 families of functions.
- `Papers.arxiv_2304_07824.IsEquiLebesgue`: equi-Lebesgue families of functions.
- `Papers.arxiv_2304_07824.IsCliquishAt`, `Papers.arxiv_2304_07824.IsCliquish`:
  cliquishness at a point and globally.
- `Papers.arxiv_2304_07824.IsQuasiContinuousAt`, `Papers.arxiv_2304_07824.IsQuasiContinuous`:
  quasicontinuity at a point and globally.
- `Papers.arxiv_2304_07824.IsEquiCliquishAt`, `Papers.arxiv_2304_07824.IsEquiCliquish`:
  equi-cliquishness of a family of functions.
- `Papers.arxiv_2304_07824.equicontinuityPoints`,
  `Papers.arxiv_2304_07824.equicontinuityOpenSet`: the set $EC(\mathcal{F})$ of
  equicontinuity points and its open approximants $O(\varepsilon)$.
- `Papers.arxiv_2304_07824.IsAlmostEquicontinuous`: almost equicontinuity for families of
  continuous maps.

## Source correspondence

- `main.tex` (Sections 1–3 and 6):
  - Section 1 (`main.tex:90`): `IsEpsDiscrete`.
  - Section 2 (`main.tex:112,134-135`): `HasLebesgueProperty`.
  - Section 2 (`main.tex:162,166-167`): `HasLTZProperty`.
  - Section 2 (`main.tex:201`): `IsHereditarilyBaire`.
  - Section 3 (`main.tex:210-213`): `IsEquiBaireOne`.
  - Section 3 (`main.tex:228-231`): `IsEquiLebesgue`.
  - Section 6 (`main.tex:509-514`): `IsCliquishAt`, `IsCliquish`.
  - Section 6 (`main.tex:537-543`): `IsEquiCliquishAt`, `IsEquiCliquish`.
  - Section 6 (`main.tex:546-551`): `equicontinuityPoints`, `equicontinuityOpenSet`.
  - Section 6 (`main.tex:556-559`): `IsAlmostEquicontinuous`.
  - Section 6 (`main.tex:600-603`): `IsQuasiContinuousAt`, `IsQuasiContinuous`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set TopologicalSpace Topology
open scoped ENNReal

namespace Papers.arxiv_2304_07824

section DiameterHelpers

/-- Equivalence between `Metric.ediam s ≤ ENNReal.ofReal ε` and pointwise distance bounds
`dist x y ≤ ε` for non-negative `ε : ℝ`. -/
theorem ediam_le_ofReal_iff {Y : Type*} [PseudoMetricSpace Y] {s : Set Y} {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.ediam s ≤ ENNReal.ofReal ε ↔ ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ ε := by
  refine ⟨fun h x hx y hy ↦ ?_, Metric.ediam_le_of_forall_dist_le⟩
  have hed : edist x y ≤ ENNReal.ofReal ε := (Metric.edist_le_ediam_of_mem hx hy).trans h
  rw [edist_dist] at hed
  exact (ENNReal.ofReal_le_ofReal_iff hε).mp hed

/-- Equivalence between `Metric.ediam s ≤ ENNReal.ofReal ε` and boundedness plus `Metric.diam`
bound `Bornology.IsBounded s ∧ Metric.diam s ≤ ε` for non-negative `ε : ℝ`. -/
theorem ediam_le_ofReal_iff_isBounded_diam_le {Y : Type*} [PseudoMetricSpace Y] {s : Set Y}
    {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.ediam s ≤ ENNReal.ofReal ε ↔ Bornology.IsBounded s ∧ Metric.diam s ≤ ε := by
  refine ⟨fun h ↦ ⟨?_, ENNReal.toReal_le_of_le_ofReal hε h⟩, fun ⟨hb, hd⟩ ↦ ?_⟩
  · exact Metric.isBounded_iff_ediam_ne_top.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  · rw [Metric.diam] at hd
    rw [← ENNReal.ofReal_toReal hb.ediam_ne_top]
    exact ENNReal.ofReal_le_ofReal hd

end DiameterHelpers

section EpsDiscrete

/-- A subset `A` of a pseudometric space `Y` is **`ε`-discrete** (`IsEpsDiscrete ε A`) if any two
distinct points of `A` have distance at least `ε`. -/
def IsEpsDiscrete {Y : Type*} [PseudoMetricSpace Y] (ε : ℝ) (A : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ε ≤ dist x y

/-- Definitional unfolding of `IsEpsDiscrete`. -/
theorem isEpsDiscrete_def {Y : Type*} [PseudoMetricSpace Y] (ε : ℝ) (A : Set Y) :
    IsEpsDiscrete ε A = ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ε ≤ dist x y := by
  rfl

/-- Characterization of `IsEpsDiscrete`. -/
@[simp, grind =]
theorem isEpsDiscrete_iff {Y : Type*} [PseudoMetricSpace Y] {ε : ℝ} {A : Set Y} :
    IsEpsDiscrete ε A ↔ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ε ≤ dist x y := by
  rfl

end EpsDiscrete

section LebesgueAndLTZ

/-- A map `f : X → Y` from a topological space `X` to a pseudometric space `Y` has the
**Lebesgue property** (`HasLebesgueProperty f`) if for every `ε > 0` there is a countable cover
`C : ℕ → Set X` of `X` by closed sets such that `Metric.ediam (f '' C i) ≤ ENNReal.ofReal ε`
for every `i : ℕ`. -/
def HasLebesgueProperty {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℕ → Set X, (∀ i : ℕ, IsClosed (C i)) ∧ (⋃ i : ℕ, C i) = Set.univ ∧
      ∀ i : ℕ, Metric.ediam (f '' C i) ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `HasLebesgueProperty`. -/
theorem hasLebesgueProperty_def {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (f : X → Y) :
    HasLebesgueProperty f =
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℕ → Set X, (∀ i : ℕ, IsClosed (C i)) ∧ (⋃ i : ℕ, C i) = Set.univ ∧
          ∀ i : ℕ, Metric.ediam (f '' C i) ≤ ENNReal.ofReal ε := by
  rfl

/-- Characterization of `HasLebesgueProperty`. -/
@[grind =]
theorem hasLebesgueProperty_iff {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {f : X → Y} :
    HasLebesgueProperty f ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℕ → Set X, (∀ i : ℕ, IsClosed (C i)) ∧ (⋃ i : ℕ, C i) = Set.univ ∧
          ∀ i : ℕ, Metric.ediam (f '' C i) ≤ ENNReal.ofReal ε := by
  rfl

/-- Pointwise-distance characterization of `HasLebesgueProperty`. -/
theorem hasLebesgueProperty_iff_forall_dist_le {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {f : X → Y} :
    HasLebesgueProperty f ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℕ → Set X, (∀ i : ℕ, IsClosed (C i)) ∧ (⋃ i : ℕ, C i) = Set.univ ∧
          ∀ i : ℕ, ∀ x ∈ C i, ∀ y ∈ C i, dist (f x) (f y) ≤ ε := by
  refine ⟨fun hf ε hε ↦ ?_, fun hf ε hε ↦ ?_⟩
  · obtain ⟨C, hCc, hcov, hdiam⟩ := hf ε hε
    refine ⟨C, hCc, hcov, fun i x hx y hy ↦ ?_⟩
    exact (ediam_le_ofReal_iff hε.le).mp (hdiam i) (f x) (mem_image_of_mem f hx)
      (f y) (mem_image_of_mem f hy)
  · obtain ⟨C, hCc, hcov, hdist⟩ := hf ε hε
    refine ⟨C, hCc, hcov, fun i ↦ (ediam_le_ofReal_iff hε.le).mpr ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hdist i x hx y hy

/-- A map `f : X → Y` between pseudometric spaces has the **LTZ-property** (`HasLTZProperty f`)
if for every `ε > 0` there is a function `δ : X → ℝ` with `0 < δ x` for all `x` such that
`dist x y < min (δ x) (δ y)` implies `dist (f x) (f y) < ε`. -/
def HasLTZProperty {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : X → ℝ, (∀ x : X, 0 < δ x) ∧
    ∀ x y : X, dist x y < min (δ x) (δ y) → dist (f x) (f y) < ε

/-- Definitional unfolding of `HasLTZProperty`. -/
theorem hasLTZProperty_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) :
    HasLTZProperty f =
      ∀ ε : ℝ, 0 < ε → ∃ δ : X → ℝ, (∀ x : X, 0 < δ x) ∧
        ∀ x y : X, dist x y < min (δ x) (δ y) → dist (f x) (f y) < ε := by
  rfl

/-- Characterization of `HasLTZProperty`. -/
@[grind =]
theorem hasLTZProperty_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} :
    HasLTZProperty f ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : X → ℝ, (∀ x : X, 0 < δ x) ∧
        ∀ x y : X, dist x y < min (δ x) (δ y) → dist (f x) (f y) < ε := by
  rfl

/-- Non-strict inequality characterization of `HasLTZProperty`. -/
theorem hasLTZProperty_iff_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} :
    HasLTZProperty f ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : X → ℝ, (∀ x : X, 0 < δ x) ∧
        ∀ x y : X, dist x y < min (δ x) (δ y) → dist (f x) (f y) ≤ ε := by
  refine ⟨fun hf ε hε ↦ ?_, fun hf ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, h⟩ := hf ε hε
    exact ⟨δ, hδ, fun x y hxy ↦ (h x y hxy).le⟩
  · obtain ⟨δ, hδ, h⟩ := hf (ε / 2) (half_pos hε)
    exact ⟨δ, hδ, fun x y hxy ↦ (h x y hxy).trans_lt (half_lt_self hε)⟩

/-- A topological space `X` is **hereditarily Baire** (`IsHereditarilyBaire X`) if every closed
subset of `X`, equipped with the subspace topology, is a Baire space. -/
def IsHereditarilyBaire (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ F : Set X, IsClosed F → BaireSpace F

/-- Definitional unfolding of `IsHereditarilyBaire`. -/
theorem isHereditarilyBaire_def (X : Type*) [TopologicalSpace X] :
    IsHereditarilyBaire X = ∀ F : Set X, IsClosed F → BaireSpace F := by
  rfl

/-- Characterization of `IsHereditarilyBaire`. -/
@[simp, grind =]
theorem isHereditarilyBaire_iff {X : Type*} [TopologicalSpace X] :
    IsHereditarilyBaire X ↔ ∀ F : Set X, IsClosed F → BaireSpace F := by
  rfl

end LebesgueAndLTZ

section EquiFamilies

/-- A family `ℱ : Set (X → Y)` of functions between pseudometric spaces is **equi-Baire 1**
(`IsEquiBaireOne ℱ`) if for each `ε > 0` there exists `δ : X → ℝ` with `0 < δ x` for all `x` such
that `dist x y < min (δ x) (δ y)` implies `dist (f x) (f y) ≤ ε` for all `f ∈ ℱ`. -/
def IsEquiBaireOne {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ℱ : Set (X → Y)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : X → ℝ, (∀ x : X, 0 < δ x) ∧
    ∀ f ∈ ℱ, ∀ x y : X, dist x y < min (δ x) (δ y) → dist (f x) (f y) ≤ ε

/-- Definitional unfolding of `IsEquiBaireOne`. -/
theorem isEquiBaireOne_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ℱ : Set (X → Y)) :
    IsEquiBaireOne ℱ =
      ∀ ε : ℝ, 0 < ε → ∃ δ : X → ℝ, (∀ x : X, 0 < δ x) ∧
        ∀ f ∈ ℱ, ∀ x y : X, dist x y < min (δ x) (δ y) → dist (f x) (f y) ≤ ε := by
  rfl

/-- Characterization of `IsEquiBaireOne`. -/
@[grind =]
theorem isEquiBaireOne_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ℱ : Set (X → Y)} :
    IsEquiBaireOne ℱ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : X → ℝ, (∀ x : X, 0 < δ x) ∧
        ∀ f ∈ ℱ, ∀ x y : X, dist x y < min (δ x) (δ y) → dist (f x) (f y) ≤ ε := by
  rfl

/-- Strict-inequality characterization of `IsEquiBaireOne`. -/
theorem isEquiBaireOne_iff_lt {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ℱ : Set (X → Y)} :
    IsEquiBaireOne ℱ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : X → ℝ, (∀ x : X, 0 < δ x) ∧
        ∀ f ∈ ℱ, ∀ x y : X, dist x y < min (δ x) (δ y) → dist (f x) (f y) < ε := by
  refine ⟨fun h ℱε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hℱ⟩ := h (ℱε / 2) (half_pos hε)
    exact ⟨δ, hδ, fun f hf x y hxy ↦ (hℱ f hf x y hxy).trans_lt (half_lt_self hε)⟩
  · obtain ⟨δ, hδ, hℱ⟩ := h ε hε
    exact ⟨δ, hδ, fun f hf x y hxy ↦ (hℱ f hf x y hxy).le⟩

/-- The empty family of functions is equi-Baire 1. -/
@[simp]
theorem isEquiBaireOne_empty {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    IsEquiBaireOne (∅ : Set (X → Y)) :=
  fun _ _ ↦ ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun _ h ↦ h.elim⟩

/-- Any subfamily of an equi-Baire 1 family is equi-Baire 1. -/
theorem IsEquiBaireOne.mono {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ℱ 𝒢 : Set (X → Y)} (h𝒢ℱ : 𝒢 ⊆ ℱ) (hℱ : IsEquiBaireOne ℱ) : IsEquiBaireOne 𝒢 :=
  fun ε hε ↦
    let ⟨δ, hδ, h⟩ := hℱ ε hε
    ⟨δ, hδ, fun f hf ↦ h f (h𝒢ℱ hf)⟩

/-- A singleton family `{f}` is equi-Baire 1 if and only if `f` has the LTZ-property. -/
@[simp]
theorem isEquiBaireOne_singleton_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} : IsEquiBaireOne ({f} : Set (X → Y)) ↔ HasLTZProperty f := by
  rw [isEquiBaireOne_iff_lt, hasLTZProperty_iff]
  simp only [mem_singleton_iff, forall_eq]

/-- A family `ℱ : Set (X → Y)` of functions from a topological space `X` to a pseudometric space
`Y` is **equi-Lebesgue** (`IsEquiLebesgue ℱ`) if for every `ε > 0` there is a countable cover
`C : ℕ → Set X` of `X` by closed sets such that `Metric.ediam (f '' C i) ≤ ENNReal.ofReal ε`
for all `i : ℕ` and all `f ∈ ℱ`. -/
def IsEquiLebesgue {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (ℱ : Set (X → Y)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℕ → Set X, (∀ i : ℕ, IsClosed (C i)) ∧ (⋃ i : ℕ, C i) = Set.univ ∧
      ∀ i : ℕ, ∀ f ∈ ℱ, Metric.ediam (f '' C i) ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `IsEquiLebesgue`. -/
theorem isEquiLebesgue_def {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (ℱ : Set (X → Y)) :
    IsEquiLebesgue ℱ =
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℕ → Set X, (∀ i : ℕ, IsClosed (C i)) ∧ (⋃ i : ℕ, C i) = Set.univ ∧
          ∀ i : ℕ, ∀ f ∈ ℱ, Metric.ediam (f '' C i) ≤ ENNReal.ofReal ε := by
  rfl

/-- Characterization of `IsEquiLebesgue`. -/
@[grind =]
theorem isEquiLebesgue_iff {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {ℱ : Set (X → Y)} :
    IsEquiLebesgue ℱ ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℕ → Set X, (∀ i : ℕ, IsClosed (C i)) ∧ (⋃ i : ℕ, C i) = Set.univ ∧
          ∀ i : ℕ, ∀ f ∈ ℱ, Metric.ediam (f '' C i) ≤ ENNReal.ofReal ε := by
  rfl

/-- Pointwise-distance characterization of `IsEquiLebesgue`. -/
theorem isEquiLebesgue_iff_forall_dist_le {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {ℱ : Set (X → Y)} :
    IsEquiLebesgue ℱ ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℕ → Set X, (∀ i : ℕ, IsClosed (C i)) ∧ (⋃ i : ℕ, C i) = Set.univ ∧
          ∀ i : ℕ, ∀ f ∈ ℱ, ∀ x ∈ C i, ∀ y ∈ C i, dist (f x) (f y) ≤ ε := by
  refine ⟨fun hℱ ε hε ↦ ?_, fun hℱ ε hε ↦ ?_⟩
  · obtain ⟨C, hCc, hcov, hdiam⟩ := hℱ ε hε
    refine ⟨C, hCc, hcov, fun i f hf x hx y hy ↦ ?_⟩
    exact (ediam_le_ofReal_iff hε.le).mp (hdiam i f hf) (f x) (mem_image_of_mem f hx)
      (f y) (mem_image_of_mem f hy)
  · obtain ⟨C, hCc, hcov, hdist⟩ := hℱ ε hε
    refine ⟨C, hCc, hcov, fun i f hf ↦ (ediam_le_ofReal_iff hε.le).mpr ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hdist i f hf x hx y hy

/-- The empty family of functions is equi-Lebesgue. -/
@[simp]
theorem isEquiLebesgue_empty {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] :
    IsEquiLebesgue (∅ : Set (X → Y)) :=
  fun _ _ ↦ ⟨fun _ ↦ Set.univ, fun _ ↦ isClosed_univ, Set.iUnion_const _,
    fun _ _ h ↦ h.elim⟩

/-- Any subfamily of an equi-Lebesgue family is equi-Lebesgue. -/
theorem IsEquiLebesgue.mono {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {ℱ 𝒢 : Set (X → Y)} (h𝒢ℱ : 𝒢 ⊆ ℱ) (hℱ : IsEquiLebesgue ℱ) : IsEquiLebesgue 𝒢 :=
  fun ε hε ↦
    let ⟨C, hCc, hcov, hdiam⟩ := hℱ ε hε
    ⟨C, hCc, hcov, fun i f hf ↦ hdiam i f (h𝒢ℱ hf)⟩

/-- A singleton family `{f}` is equi-Lebesgue if and only if `f` has the Lebesgue property. -/
@[simp]
theorem isEquiLebesgue_singleton_iff {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {f : X → Y} : IsEquiLebesgue ({f} : Set (X → Y)) ↔ HasLebesgueProperty f := by
  simp only [isEquiLebesgue_iff, hasLebesgueProperty_iff, mem_singleton_iff, forall_eq]

/-- Every member of an equi-Lebesgue family has the Lebesgue property. -/
theorem IsEquiLebesgue.hasLebesgueProperty {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {ℱ : Set (X → Y)} (hℱ : IsEquiLebesgue ℱ) {f : X → Y}
    (hf : f ∈ ℱ) : HasLebesgueProperty f :=
  isEquiLebesgue_singleton_iff.mp (hℱ.mono (singleton_subset_iff.mpr hf))

/-- Every member of an equi-Baire 1 family has the LTZ-property. -/
theorem IsEquiBaireOne.hasLTZProperty {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ℱ : Set (X → Y)} (hℱ : IsEquiBaireOne ℱ) {f : X → Y} (hf : f ∈ ℱ) :
    HasLTZProperty f :=
  isEquiBaireOne_singleton_iff.mp (hℱ.mono (singleton_subset_iff.mpr hf))

end EquiFamilies

section CliquishAndEquicontinuity

/-- A map `f : X → Y` from a topological space `X` to a pseudometric space `Y` is
**cliquish at `x : X`** (`IsCliquishAt f x`) if for every `ε > 0` and every open neighborhood `U`
of `x`, there is a nonempty open subset `G ⊆ U` such that `dist (f p) (f q) < ε` for all
`p, q ∈ G`. -/
def IsCliquishAt {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (x : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ G : Set X, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧ ∀ p ∈ G, ∀ q ∈ G, dist (f p) (f q) < ε

/-- Definitional unfolding of `IsCliquishAt`. -/
theorem isCliquishAt_def {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (x : X) :
    IsCliquishAt f x =
      ∀ ε : ℝ, 0 < ε → ∀ U : Set X, IsOpen U → x ∈ U →
        ∃ G : Set X, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧ ∀ p ∈ G, ∀ q ∈ G, dist (f p) (f q) < ε := by
  rfl

/-- Characterization of `IsCliquishAt`. -/
@[simp, grind =]
theorem isCliquishAt_iff {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {x : X} :
    IsCliquishAt f x ↔
      ∀ ε : ℝ, 0 < ε → ∀ U : Set X, IsOpen U → x ∈ U →
        ∃ G : Set X, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧ ∀ p ∈ G, ∀ q ∈ G, dist (f p) (f q) < ε := by
  rfl

/-- Extended-diameter characterization of `IsCliquishAt`. -/
theorem isCliquishAt_iff_ediam_le {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {x : X} :
    IsCliquishAt f x ↔
      ∀ ε : ℝ, 0 < ε → ∀ U ∈ 𝓝 x,
        ∃ G : Set X, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧
          Metric.ediam (f '' G) ≤ ENNReal.ofReal ε := by
  refine ⟨fun h ε hε U hU ↦ ?_, fun h ε hε U hUo hxU ↦ ?_⟩
  · obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    obtain ⟨G, hGo, hGne, hGV, hdist⟩ := h ε hε V hVo hxV
    refine ⟨G, hGo, hGne, hGV.trans hVU, (ediam_le_ofReal_iff hε.le).mpr ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact (hdist p hp q hq).le
  · obtain ⟨G, hGo, hGne, hGU, hdiam⟩ := h (ε / 2) (half_pos hε) U (hUo.mem_nhds hxU)
    refine ⟨G, hGo, hGne, hGU, fun p hp q hq ↦ ?_⟩
    have hle := (ediam_le_ofReal_iff (half_pos hε).le).mp hdiam
      (f p) (mem_image_of_mem f hp) (f q) (mem_image_of_mem f hq)
    exact hle.trans_lt (half_lt_self hε)

/-- A map `f : X → Y` is **cliquish** (`IsCliquish f`) if it is cliquish at every point `x : X`. -/
def IsCliquish {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] (f : X → Y) : Prop :=
  ∀ x : X, IsCliquishAt f x

/-- Definitional unfolding of `IsCliquish`. -/
theorem isCliquish_def {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] (f : X → Y) :
    IsCliquish f = ∀ x : X, IsCliquishAt f x := by
  rfl

/-- Characterization of `IsCliquish`. -/
@[simp, grind =]
theorem isCliquish_iff {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] {f : X → Y} :
    IsCliquish f ↔ ∀ x : X, IsCliquishAt f x := by
  rfl

/-- A map `f : X → Y` between topological spaces is **quasicontinuous at `x : X`**
(`IsQuasiContinuousAt f x`) if for every open neighborhood `U` of `x` and every open neighborhood
`V` of `f x`, there is a nonempty open subset `G ⊆ U` such that `f '' G ⊆ V`. -/
def IsQuasiContinuousAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → ∀ V : Set Y, IsOpen V → f x ∈ V →
    ∃ G : Set X, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧ f '' G ⊆ V

/-- Definitional unfolding of `IsQuasiContinuousAt`. -/
theorem isQuasiContinuousAt_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (x : X) :
    IsQuasiContinuousAt f x =
      ∀ U : Set X, IsOpen U → x ∈ U → ∀ V : Set Y, IsOpen V → f x ∈ V →
        ∃ G : Set X, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧ f '' G ⊆ V := by
  rfl

/-- Characterization of `IsQuasiContinuousAt`. -/
@[simp, grind =]
theorem isQuasiContinuousAt_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} :
    IsQuasiContinuousAt f x ↔
      ∀ U : Set X, IsOpen U → x ∈ U → ∀ V : Set Y, IsOpen V → f x ∈ V →
        ∃ G : Set X, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧ f '' G ⊆ V := by
  rfl

/-- A map `f : X → Y` is **quasicontinuous** (`IsQuasiContinuous f`) if it is quasicontinuous at
every point `x : X`. -/
def IsQuasiContinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∀ x : X, IsQuasiContinuousAt f x

/-- Definitional unfolding of `IsQuasiContinuous`. -/
theorem isQuasiContinuous_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : IsQuasiContinuous f = ∀ x : X, IsQuasiContinuousAt f x := by
  rfl

/-- Characterization of `IsQuasiContinuous`. -/
@[simp, grind =]
theorem isQuasiContinuous_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} : IsQuasiContinuous f ↔ ∀ x : X, IsQuasiContinuousAt f x := by
  rfl

/-- Every point of continuity of `f` is a point of quasicontinuity. -/
theorem isQuasiContinuousAt_of_continuousAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {x : X} (hf : ContinuousAt f x) :
    IsQuasiContinuousAt f x := by
  intro U hUo hxU V hVo hfxV
  obtain ⟨W, hWpre, hWo, hxW⟩ := mem_nhds_iff.mp (hf.preimage_mem_nhds (hVo.mem_nhds hfxV))
  exact ⟨U ∩ W, hUo.inter hWo, ⟨x, hxU, hxW⟩, inter_subset_left,
    (image_mono inter_subset_right).trans (image_subset_iff.mpr hWpre)⟩

/-- A family `ℱ : Set (X → Y)` is **equi-cliquish at `x : X`** (`IsEquiCliquishAt ℱ x`) if for
every `ε > 0` and every neighborhood `U ∈ 𝓝 x`, there is a nonempty open set `G ⊆ U` such that
`Metric.ediam (f '' G) ≤ ENNReal.ofReal ε` for all `f ∈ ℱ`. -/
def IsEquiCliquishAt {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (ℱ : Set (X → Y)) (x : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ U ∈ 𝓝 x,
    ∃ G : Set X, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧
      ∀ f ∈ ℱ, Metric.ediam (f '' G) ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `IsEquiCliquishAt`. -/
theorem isEquiCliquishAt_def {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (ℱ : Set (X → Y)) (x : X) :
    IsEquiCliquishAt ℱ x =
      ∀ ε : ℝ, 0 < ε → ∀ U ∈ 𝓝 x,
        ∃ G : Set X, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧
          ∀ f ∈ ℱ, Metric.ediam (f '' G) ≤ ENNReal.ofReal ε := by
  rfl

/-- Characterization of `IsEquiCliquishAt`. -/
@[simp, grind =]
theorem isEquiCliquishAt_iff {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {ℱ : Set (X → Y)} {x : X} :
    IsEquiCliquishAt ℱ x ↔
      ∀ ε : ℝ, 0 < ε → ∀ U ∈ 𝓝 x,
        ∃ G : Set X, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧
          ∀ f ∈ ℱ, Metric.ediam (f '' G) ≤ ENNReal.ofReal ε := by
  rfl

/-- Open-neighborhood characterization of `IsEquiCliquishAt`. -/
theorem isEquiCliquishAt_iff_isOpen {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {ℱ : Set (X → Y)} {x : X} :
    IsEquiCliquishAt ℱ x ↔
      ∀ ε : ℝ, 0 < ε → ∀ U : Set X, IsOpen U → x ∈ U →
        ∃ G : Set X, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧
          ∀ f ∈ ℱ, Metric.ediam (f '' G) ≤ ENNReal.ofReal ε := by
  refine ⟨fun h ε hε U hUo hxU ↦ h ε hε U (hUo.mem_nhds hxU), fun h ε hε U hU ↦ ?_⟩
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨G, hGo, hGne, hGV, hdiam⟩ := h ε hε V hVo hxV
  exact ⟨G, hGo, hGne, hGV.trans hVU, hdiam⟩

/-- A family `ℱ : Set (X → Y)` is **equi-cliquish** (`IsEquiCliquish ℱ`) if it is equi-cliquish
at every point `x : X`. -/
def IsEquiCliquish {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (ℱ : Set (X → Y)) : Prop :=
  ∀ x : X, IsEquiCliquishAt ℱ x

/-- Definitional unfolding of `IsEquiCliquish`. -/
theorem isEquiCliquish_def {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (ℱ : Set (X → Y)) : IsEquiCliquish ℱ = ∀ x : X, IsEquiCliquishAt ℱ x := by
  rfl

/-- Characterization of `IsEquiCliquish`. -/
@[simp, grind =]
theorem isEquiCliquish_iff {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {ℱ : Set (X → Y)} : IsEquiCliquish ℱ ↔ ∀ x : X, IsEquiCliquishAt ℱ x := by
  rfl

/-- The set `equicontinuityPoints ℱ` ($EC(\mathcal{F})$) of points of `X` at which the family
`ℱ : Set (X → Y)` is equicontinuous (`Set.EquicontinuousAt ℱ x`). -/
def equicontinuityPoints {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    (ℱ : Set (X → Y)) : Set X :=
  {x : X | ℱ.EquicontinuousAt x}

/-- Definitional unfolding of `equicontinuityPoints`. -/
theorem equicontinuityPoints_def {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    (ℱ : Set (X → Y)) : equicontinuityPoints ℱ = {x : X | ℱ.EquicontinuousAt x} := by
  rfl

/-- Membership characterization of `equicontinuityPoints`. -/
@[simp, grind =]
theorem mem_equicontinuityPoints_iff {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {ℱ : Set (X → Y)} {x : X} : x ∈ equicontinuityPoints ℱ ↔ ℱ.EquicontinuousAt x := by
  rfl

/-- The open union `O(ε)` of all nonempty open sets `U ⊆ X` on which every `f ∈ ℱ` has image of
extended diameter strictly less than `ENNReal.ofReal ε`. -/
def equicontinuityOpenSet {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (ℱ : Set (X → Y)) (ε : ℝ) : Set X :=
  ⋃₀ {U : Set X | IsOpen U ∧ U.Nonempty ∧ ∀ f ∈ ℱ, Metric.ediam (f '' U) < ENNReal.ofReal ε}

/-- Definitional unfolding of `equicontinuityOpenSet`. -/
theorem equicontinuityOpenSet_def {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (ℱ : Set (X → Y)) (ε : ℝ) :
    equicontinuityOpenSet ℱ ε =
      ⋃₀ {U : Set X |
        IsOpen U ∧ U.Nonempty ∧ ∀ f ∈ ℱ, Metric.ediam (f '' U) < ENNReal.ofReal ε} := by
  rfl

/-- Membership characterization of `equicontinuityOpenSet`. -/
@[simp, grind =]
theorem mem_equicontinuityOpenSet_iff {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {ℱ : Set (X → Y)} {ε : ℝ} {x : X} :
    x ∈ equicontinuityOpenSet ℱ ε ↔
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∀ f ∈ ℱ, Metric.ediam (f '' U) < ENNReal.ofReal ε := by
  refine ⟨?_, ?_⟩
  · rintro ⟨U, ⟨hUo, _, hUdiam⟩, hxU⟩
    exact ⟨U, hUo, hxU, hUdiam⟩
  · rintro ⟨U, hUo, hxU, hUdiam⟩
    exact ⟨U, ⟨hUo, ⟨x, hxU⟩, hUdiam⟩, hxU⟩

/-- For every `ε : ℝ`, `equicontinuityOpenSet ℱ ε` is open in `X`. -/
theorem isOpen_equicontinuityOpenSet {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (ℱ : Set (X → Y)) (ε : ℝ) : IsOpen (equicontinuityOpenSet ℱ ε) :=
  isOpen_sUnion fun _ hU ↦ hU.1

/-- A subset `G : Set C(X, M)` of continuous functions is **almost equicontinuous**
(`IsAlmostEquicontinuous G`) if `G` is equicontinuous on a dense subset of `X`. -/
def IsAlmostEquicontinuous {X M : Type*} [TopologicalSpace X] [UniformSpace M]
    (G : Set C(X, M)) : Prop :=
  ∃ D : Set X, Dense D ∧ EquicontinuousOn (fun (g : G) (x : X) ↦ g.1 x) D

/-- Definitional unfolding of `IsAlmostEquicontinuous`. -/
theorem isAlmostEquicontinuous_def {X M : Type*} [TopologicalSpace X] [UniformSpace M]
    (G : Set C(X, M)) :
    IsAlmostEquicontinuous G =
      ∃ D : Set X, Dense D ∧ EquicontinuousOn (fun (g : G) (x : X) ↦ g.1 x) D := by
  rfl

/-- Characterization of `IsAlmostEquicontinuous`. -/
@[simp, grind =]
theorem isAlmostEquicontinuous_iff {X M : Type*} [TopologicalSpace X] [UniformSpace M]
    {G : Set C(X, M)} :
    IsAlmostEquicontinuous G ↔
      ∃ D : Set X, Dense D ∧ EquicontinuousOn (fun (g : G) (x : X) ↦ g.1 x) D := by
  rfl

end CliquishAndEquicontinuity

end Papers.arxiv_2304_07824
