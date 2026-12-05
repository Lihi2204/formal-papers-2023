module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Basarik, Jana Borzová, Lenka
   Halčinová, Jaroslav Šupina, "Conditional aggregation-based Choquet integral on discrete
   space", arXiv:2306.12889, https://arxiv.org/abs/2306.12889. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Greedy
public import PaperLib.Optimization.Combinatorial.LovaszExtension
public import PaperLib.Statistics.InferentialModel.Possibility
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Foundations: Collections, Monotone Measures, FCAs, and Generalized Survival Functions

This module defines the discrete space setup, monotone measures on collections, families of
conditional aggregation operators (FCAs), the generalized survival function, interval helpers on
`WithTop ℝ`, nondecreasing enumerations `E_*` and `F_*`, the index permutation `(·)` with inverse
`⟨·⟩`, and the standard discrete Choquet integral bridged to `lovaszExtension`.

## Main declarations

- `IsCollection`, `complCollection`, `IsMonotoneMeasure`, `IsCapacity`, `IsSymmetricMeasure`:
  collections of subsets containing `∅` and `Finset.univ`, monotone measures, and capacities.
- `IsFCA`, `IsSetMonotoneFCA`, `condMax`, `condMin`, `condSum`: families of conditional
  aggregation operators and canonical examples.
- `gsf`, `gsf_nonneg`, `gsf_antitoneOn`, `gsf_eq_zero_of_le`: generalized survival function and
  its elementary properties.
- `halfOpen`, `seqWithTop`, `prefixMinLe`, `prefixMinLt`: `WithTop ℝ` half-open interval and
  prefix-minimum infrastructure capturing the `+∞` endpoint convention.
- `IsNondecSetEnum`, `IsNondecMeasEnum`, `exists_nondecSetEnum`, `exists_nondecMeasEnum`,
  `compPerm`: nondecreasing enumerations of `ℰ` and `complCollection ℰ`, and the complement-index
  permutation `(·)` with inverse `compPerm.symm`.
- `stdChoquet`, `stdChoquet_eq_lovaszExtension`: discrete Choquet integral and its identity with
  `lovaszExtension` for nonnegative score vectors.

## Source correspondence

Formalizes Section 2,
the enumeration and permutation setup of Section 3 and Section 4.1, and the discrete Choquet
integral
formula of `arXiv:2306.12889`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2306_12889

/-! ### Collections and Monotone Measures -/

section CollectionsAndMeasures

variable {ι : Type*} [Fintype ι]

/-- A subcollection `ℰ` of finite subsets of `ι` containing both `∅` and `Finset.univ`. -/
def IsCollection (ℰ : Finset (Finset ι)) : Prop :=
  ∅ ∈ ℰ ∧ Finset.univ ∈ ℰ

/-- Definitional unfolding of `IsCollection`. -/
theorem isCollection_def (ℰ : Finset (Finset ι)) :
    IsCollection ℰ = (∅ ∈ ℰ ∧ Finset.univ ∈ ℰ) := rfl

/-- Characterization of `IsCollection`. -/
@[simp, grind =]
theorem isCollection_iff {ℰ : Finset (Finset ι)} :
    IsCollection ℰ ↔ ∅ ∈ ℰ ∧ Finset.univ ∈ ℰ := Iff.rfl

/-- Membership of `∅` in a collection. -/
theorem IsCollection.empty_mem {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ) : ∅ ∈ ℰ :=
  hℰ.1

/-- Membership of `Finset.univ` in a collection. -/
theorem IsCollection.univ_mem {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ) : Finset.univ ∈ ℰ :=
  hℰ.2

/-- Any collection over a nonempty index type has at least two elements (`∅ ≠ Finset.univ`). -/
theorem IsCollection.two_le_card [Nonempty ι] {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ) :
    2 ≤ ℰ.card := by
  classical
  have hne : (∅ : Finset ι) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
  have hsub : ({∅, Finset.univ} : Finset (Finset ι)) ⊆ ℰ := by
    intro E hE
    simp only [Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE with rfl | rfl <;> [exact hℰ.1; exact hℰ.2]
  simpa [Finset.card_pair hne] using Finset.card_le_card hsub

/-- The collection of complements `ℰ̂ = {Eᶜ | E ∈ ℰ}`. -/
def complCollection [DecidableEq ι] (ℰ : Finset (Finset ι)) : Finset (Finset ι) :=
  ℰ.image (·ᶜ)

/-- Definitional unfolding of `complCollection`. -/
theorem complCollection_def [DecidableEq ι] (ℰ : Finset (Finset ι)) :
    complCollection ℰ = ℰ.image (·ᶜ) := rfl

/-- Membership characterization for `complCollection`. -/
@[simp, grind =]
theorem mem_complCollection_iff [DecidableEq ι] {ℰ : Finset (Finset ι)} {F : Finset ι} :
    F ∈ complCollection ℰ ↔ Fᶜ ∈ ℰ := by
  simp only [complCollection_def, Finset.mem_image]
  exact ⟨fun ⟨E, hE, hEc⟩ ↦ by subst hEc; simpa using hE,
    fun hFc ↦ ⟨Fᶜ, hFc, compl_compl F⟩⟩

/-- Complementing preserves collection axioms. -/
theorem IsCollection.complCollection [DecidableEq ι] {ℰ : Finset (Finset ι)}
    (hℰ : IsCollection ℰ) : IsCollection (complCollection ℰ) := by
  refine ⟨?_, ?_⟩
  · simp [mem_complCollection_iff, hℰ.univ_mem]
  · simp [mem_complCollection_iff, hℰ.empty_mem]

/-- Taking complements gives an equivalence `↥ℰ ≃ ↥(complCollection ℰ)`. -/
def complEquiv [DecidableEq ι] (ℰ : Finset (Finset ι)) :
    {E : Finset ι // E ∈ ℰ} ≃ {F : Finset ι // F ∈ complCollection ℰ} where
  toFun E := ⟨E.1ᶜ, mem_complCollection_iff.mpr (by simp)⟩
  invFun F := ⟨F.1ᶜ, mem_complCollection_iff.mp F.2⟩
  left_inv E := Subtype.ext (compl_compl E.1)
  right_inv F := Subtype.ext (compl_compl F.1)

/-- Forward evaluation of `complEquiv`. -/
@[simp, grind =]
theorem complEquiv_apply [DecidableEq ι] (ℰ : Finset (Finset ι)) (E : {E // E ∈ ℰ}) :
    (complEquiv ℰ E).1 = E.1ᶜ := rfl

/-- Inverse evaluation of `complEquiv`. -/
@[simp, grind =]
theorem complEquiv_symm_apply [DecidableEq ι] (ℰ : Finset (Finset ι))
    (F : {F // F ∈ complCollection ℰ}) :
    ((complEquiv ℰ).symm F).1 = F.1ᶜ := rfl

/-- Cardinality of `complCollection ℰ` equals `ℰ.card`. -/
@[simp]
theorem card_complCollection [DecidableEq ι] (ℰ : Finset (Finset ι)) :
    (complCollection ℰ).card = ℰ.card := by
  rw [complCollection_def, Finset.card_image_of_injective _ compl_injective]

/-- A set function `μ : Finset ι → ℝ` is a monotone measure on `𝒮` if it is nonnegative on `𝒮`,
vanishes at `∅`, is monotone with respect to `⊆` on `𝒮`, and satisfies `0 < μ Finset.univ` when
`Finset.univ ∈ 𝒮`. -/
def IsMonotoneMeasure (𝒮 : Finset (Finset ι)) (μ : Finset ι → ℝ) : Prop :=
  (∀ F ∈ 𝒮, 0 ≤ μ F) ∧ μ ∅ = 0 ∧ (∀ E ∈ 𝒮, ∀ F ∈ 𝒮, E ⊆ F → μ E ≤ μ F) ∧
    (Finset.univ ∈ 𝒮 → 0 < μ Finset.univ)

/-- Definitional unfolding of `IsMonotoneMeasure`. -/
theorem isMonotoneMeasure_def (𝒮 : Finset (Finset ι)) (μ : Finset ι → ℝ) :
    IsMonotoneMeasure 𝒮 μ =
      ((∀ F ∈ 𝒮, 0 ≤ μ F) ∧ μ ∅ = 0 ∧ (∀ E ∈ 𝒮, ∀ F ∈ 𝒮, E ⊆ F → μ E ≤ μ F) ∧
        (Finset.univ ∈ 𝒮 → 0 < μ Finset.univ)) := rfl

/-- Characterization of `IsMonotoneMeasure`. -/
@[simp, grind =]
theorem isMonotoneMeasure_iff {𝒮 : Finset (Finset ι)} {μ : Finset ι → ℝ} :
    IsMonotoneMeasure 𝒮 μ ↔
      (∀ F ∈ 𝒮, 0 ≤ μ F) ∧ μ ∅ = 0 ∧ (∀ E ∈ 𝒮, ∀ F ∈ 𝒮, E ⊆ F → μ E ≤ μ F) ∧
        (Finset.univ ∈ 𝒮 → 0 < μ Finset.univ) := Iff.rfl

/-- Nonnegativity of a monotone measure on members of `𝒮`. -/
theorem IsMonotoneMeasure.nonneg {𝒮 : Finset (Finset ι)} {μ : Finset ι → ℝ}
    (hμ : IsMonotoneMeasure 𝒮 μ) {F : Finset ι} (hF : F ∈ 𝒮) : 0 ≤ μ F :=
  hμ.1 F hF

/-- A monotone measure vanishes on `∅`. -/
theorem IsMonotoneMeasure.map_empty {𝒮 : Finset (Finset ι)} {μ : Finset ι → ℝ}
    (hμ : IsMonotoneMeasure 𝒮 μ) : μ ∅ = 0 :=
  hμ.2.1

/-- Monotonicity of a monotone measure on `𝒮`. -/
theorem IsMonotoneMeasure.mono {𝒮 : Finset (Finset ι)} {μ : Finset ι → ℝ}
    (hμ : IsMonotoneMeasure 𝒮 μ) {E F : Finset ι} (hE : E ∈ 𝒮) (hF : F ∈ 𝒮) (hEF : E ⊆ F) :
    μ E ≤ μ F :=
  hμ.2.2.1 E hE F hF hEF

/-- Strict positivity of a monotone measure on `Finset.univ` when `Finset.univ ∈ 𝒮`. -/
theorem IsMonotoneMeasure.univ_pos {𝒮 : Finset (Finset ι)} {μ : Finset ι → ℝ}
    (hμ : IsMonotoneMeasure 𝒮 μ) (hu : Finset.univ ∈ 𝒮) : 0 < μ Finset.univ :=
  hμ.2.2.2 hu

/-- A capacity (normalized monotone measure) on `𝒮`, satisfying `IsMonotoneMeasure 𝒮 μ` and
`μ Finset.univ = 1`. -/
def IsCapacity (𝒮 : Finset (Finset ι)) (μ : Finset ι → ℝ) : Prop :=
  IsMonotoneMeasure 𝒮 μ ∧ μ Finset.univ = 1

/-- Definitional unfolding of `IsCapacity`. -/
theorem isCapacity_def (𝒮 : Finset (Finset ι)) (μ : Finset ι → ℝ) :
    IsCapacity 𝒮 μ = (IsMonotoneMeasure 𝒮 μ ∧ μ Finset.univ = 1) := rfl

/-- Characterization of `IsCapacity`. -/
@[simp, grind =]
theorem isCapacity_iff {𝒮 : Finset (Finset ι)} {μ : Finset ι → ℝ} :
    IsCapacity 𝒮 μ ↔ IsMonotoneMeasure 𝒮 μ ∧ μ Finset.univ = 1 := Iff.rfl

end CollectionsAndMeasures

section SymmetricMeasure

variable {ι : Type*}

/-- A set function on `Finset ι` is symmetric if it depends only on cardinality. -/
def IsSymmetricMeasure (μ : Finset ι → ℝ) : Prop :=
  ∀ F G : Finset ι, F.card = G.card → μ F = μ G

/-- Definitional unfolding of `IsSymmetricMeasure`. -/
theorem isSymmetricMeasure_def (μ : Finset ι → ℝ) :
    IsSymmetricMeasure μ = (∀ F G : Finset ι, F.card = G.card → μ F = μ G) := rfl

/-- Characterization of `IsSymmetricMeasure`. -/
@[simp, grind =]
theorem isSymmetricMeasure_iff {μ : Finset ι → ℝ} :
    IsSymmetricMeasure μ ↔ ∀ F G : Finset ι, F.card = G.card → μ F = μ G := Iff.rfl

end SymmetricMeasure

/-! ### Conditional Aggregation Operators (FCAs) -/

section FCA

variable {ι : Type*}

/-- A family of conditional aggregation operators (FCA) on a collection `ℰ`: each `A E` maps
nonnegative score vectors to `[0, +∞)`, is coordinatewise monotone on `E`, satisfies
`A E 1_{Eᶜ} = 0` for `E ≠ ∅`, and vanishes for `E = ∅`. -/
def IsFCA (ℰ : Finset (Finset ι)) (A : Finset ι → (ι → ℝ) → ℝ) : Prop :=
  (∀ E ∈ ℰ, ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ A E x) ∧
  (∀ E ∈ ℰ, E.Nonempty → ∀ x y : ι → ℝ,
    (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → (∀ i ∈ E, x i ≤ y i) → A E x ≤ A E y) ∧
  (∀ E ∈ ℰ, E.Nonempty → A E ((E : Set ι)ᶜ.indicator fun _ ↦ 1) = 0) ∧
  (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → A ∅ x = 0)

/-- Definitional unfolding of `IsFCA`. -/
theorem isFCA_def (ℰ : Finset (Finset ι)) (A : Finset ι → (ι → ℝ) → ℝ) :
    IsFCA ℰ A =
      ((∀ E ∈ ℰ, ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ A E x) ∧
      (∀ E ∈ ℰ, E.Nonempty → ∀ x y : ι → ℝ,
        (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → (∀ i ∈ E, x i ≤ y i) → A E x ≤ A E y) ∧
      (∀ E ∈ ℰ, E.Nonempty → A E ((E : Set ι)ᶜ.indicator fun _ ↦ 1) = 0) ∧
      (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → A ∅ x = 0)) := rfl

/-- Characterization of `IsFCA`. -/
@[simp, grind =]
theorem isFCA_iff {ℰ : Finset (Finset ι)} {A : Finset ι → (ι → ℝ) → ℝ} :
    IsFCA ℰ A ↔
      (∀ E ∈ ℰ, ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ A E x) ∧
      (∀ E ∈ ℰ, E.Nonempty → ∀ x y : ι → ℝ,
        (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → (∀ i ∈ E, x i ≤ y i) → A E x ≤ A E y) ∧
      (∀ E ∈ ℰ, E.Nonempty → A E ((E : Set ι)ᶜ.indicator fun _ ↦ 1) = 0) ∧
      (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → A ∅ x = 0) := Iff.rfl

/-- Nonnegativity of an FCA evaluated on a nonnegative vector and `E ∈ ℰ`. -/
theorem IsFCA.apply_nonneg {ℰ : Finset (Finset ι)} {A : Finset ι → (ι → ℝ) → ℝ}
    (hA : IsFCA ℰ A) {E : Finset ι} (hE : E ∈ ℰ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ A E x :=
  hA.1 E hE x hx

/-- Coordinatewise monotonicity of an FCA on `E ∈ ℰ`. -/
theorem IsFCA.mono_on {ℰ : Finset (Finset ι)} {A : Finset ι → (ι → ℝ) → ℝ}
    (hA : IsFCA ℰ A) {E : Finset ι} (hE : E ∈ ℰ) (hne : E.Nonempty) {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i ∈ E, x i ≤ y i) :
    A E x ≤ A E y :=
  hA.2.1 E hE hne x y hx hy hxy

/-- An FCA vanishes on the indicator of `Eᶜ` when `E ∈ ℰ` is nonempty. -/
theorem IsFCA.apply_indicator_compl {ℰ : Finset (Finset ι)} {A : Finset ι → (ι → ℝ) → ℝ}
    (hA : IsFCA ℰ A) {E : Finset ι} (hE : E ∈ ℰ) (hne : E.Nonempty) :
    A E ((E : Set ι)ᶜ.indicator fun _ ↦ 1) = 0 :=
  hA.2.2.1 E hE hne

/-- An FCA vanishes on the `if`-encoded indicator of `Eᶜ` when `E ∈ ℰ` is nonempty. -/
theorem IsFCA.apply_indicator_compl_ite [DecidableEq ι] {ℰ : Finset (Finset ι)}
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) {E : Finset ι} (hE : E ∈ ℰ) (hne : E.Nonempty) :
    A E (fun i ↦ if i ∈ E then 0 else 1) = 0 := by
  convert hA.apply_indicator_compl hE hne using 2
  ext i
  by_cases hi : i ∈ E <;> simp [hi]

/-- An FCA vanishes on `∅` for any nonnegative vector. -/
theorem IsFCA.apply_empty {ℰ : Finset (Finset ι)} {A : Finset ι → (ι → ℝ) → ℝ}
    (hA : IsFCA ℰ A) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) : A ∅ x = 0 :=
  hA.2.2.2 x hx

/-- If `x` and `y` agree on `E ∈ ℰ`, then `A E x = A E y`. -/
theorem IsFCA.apply_congr_on {ℰ : Finset (Finset ι)} {A : Finset ι → (ι → ℝ) → ℝ}
    (hA : IsFCA ℰ A) {E : Finset ι} (hE : E ∈ ℰ) {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (heq : ∀ i ∈ E, x i = y i) :
    A E x = A E y := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · rw [hA.apply_empty hx, hA.apply_empty hy]
  · exact le_antisymm
      (hA.mono_on hE hne hx hy fun i hi ↦ (heq i hi).le)
      (hA.mono_on hE hne hy hx fun i hi ↦ (heq i hi).ge)

/-- An FCA is nondecreasing with respect to sets on `ℰ` if `E ⊆ F → A E x ≤ A F x`. -/
def IsSetMonotoneFCA (ℰ : Finset (Finset ι)) (A : Finset ι → (ι → ℝ) → ℝ) : Prop :=
  IsFCA ℰ A ∧
    ∀ E ∈ ℰ, ∀ F ∈ ℰ, E ⊆ F → ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → A E x ≤ A F x

/-- Definitional unfolding of `IsSetMonotoneFCA`. -/
theorem isSetMonotoneFCA_def (ℰ : Finset (Finset ι)) (A : Finset ι → (ι → ℝ) → ℝ) :
    IsSetMonotoneFCA ℰ A =
      (IsFCA ℰ A ∧
        ∀ E ∈ ℰ, ∀ F ∈ ℰ, E ⊆ F → ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → A E x ≤ A F x) := rfl

/-- Characterization of `IsSetMonotoneFCA`. -/
@[simp, grind =]
theorem isSetMonotoneFCA_iff {ℰ : Finset (Finset ι)} {A : Finset ι → (ι → ℝ) → ℝ} :
    IsSetMonotoneFCA ℰ A ↔
      IsFCA ℰ A ∧
        ∀ E ∈ ℰ, ∀ F ∈ ℰ, E ⊆ F → ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → A E x ≤ A F x := Iff.rfl

/-- Extract `IsFCA` from `IsSetMonotoneFCA`. -/
theorem IsSetMonotoneFCA.toIsFCA {ℰ : Finset (Finset ι)} {A : Finset ι → (ι → ℝ) → ℝ}
    (hA : IsSetMonotoneFCA ℰ A) : IsFCA ℰ A := hA.1

/-- Set monotonicity extracted from `IsSetMonotoneFCA`. -/
theorem IsSetMonotoneFCA.set_mono {ℰ : Finset (Finset ι)} {A : Finset ι → (ι → ℝ) → ℝ}
    (hA : IsSetMonotoneFCA ℰ A) {E F : Finset ι} (hE : E ∈ ℰ) (hF : F ∈ ℰ) (hEF : E ⊆ F)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) : A E x ≤ A F x :=
  hA.2 E hE F hF hEF x hx

/-- Conditional maximum operator `A^max(x | E) = max_{i ∈ E} x_i` (`0` for `E = ∅`). -/
def condMax (E : Finset ι) (x : ι → ℝ) : ℝ :=
  if h : E.Nonempty then E.sup' h x else 0

/-- Definitional unfolding of `condMax`. -/
theorem condMax_def (E : Finset ι) (x : ι → ℝ) :
    condMax E x = if h : E.Nonempty then E.sup' h x else 0 := rfl

/-- `condMax` on `∅` vanishes. -/
@[simp, grind =]
theorem condMax_empty (x : ι → ℝ) : condMax ∅ x = 0 := by
  simp [condMax_def]

/-- `condMax` on a nonempty finite set equals `E.sup' h x`. -/
theorem condMax_of_nonempty {E : Finset ι} (h : E.Nonempty) (x : ι → ℝ) :
    condMax E x = E.sup' h x := by
  simp [condMax_def, h]

/-- `condMax` is an FCA on every collection `ℰ`. -/
theorem isFCA_condMax (ℰ : Finset (Finset ι)) : IsFCA ℰ condMax := by
  refine ⟨fun E _ x hx ↦ ?_, fun E _ hne x y _ _ hxy ↦ ?_, fun E _ hne ↦ ?_,
    fun _ _ ↦ condMax_empty _⟩
  · rcases E.eq_empty_or_nonempty with rfl | hne
    · simp
    · have ⟨i, hi⟩ := hne
      rw [condMax_of_nonempty hne]
      exact (hx i).trans (Finset.le_sup' x hi)
  · rw [condMax_of_nonempty hne, condMax_of_nonempty hne]
    exact Finset.sup'_le hne x fun i hi ↦ (hxy i hi).trans (Finset.le_sup' y hi)
  · rw [condMax_of_nonempty hne]
    have ⟨i, hi⟩ := hne
    refine le_antisymm
      (Finset.sup'_le hne _ fun k hk ↦ by simp [hk])
      (by simpa [hi] using Finset.le_sup' ((E : Set ι)ᶜ.indicator fun _ ↦ (1 : ℝ)) hi)

/-- `condMax` is set-monotone on every collection `ℰ`. -/
theorem isSetMonotoneFCA_condMax (ℰ : Finset (Finset ι)) : IsSetMonotoneFCA ℰ condMax := by
  refine ⟨isFCA_condMax ℰ, fun E _ F hF hEF x hx ↦ ?_⟩
  rcases E.eq_empty_or_nonempty with rfl | hE
  · rw [condMax_empty]
    exact (isFCA_condMax ℰ).apply_nonneg hF hx
  · have hFn : F.Nonempty := hE.mono hEF
    rw [condMax_of_nonempty hE, condMax_of_nonempty hFn]
    exact Finset.sup'_le hE x fun i hi ↦ Finset.le_sup' x (hEF hi)

/-- Conditional minimum operator `A^min(x | E) = min_{i ∈ E} x_i` (`0` for `E = ∅`). -/
def condMin (E : Finset ι) (x : ι → ℝ) : ℝ :=
  if h : E.Nonempty then E.inf' h x else 0

/-- Definitional unfolding of `condMin`. -/
theorem condMin_def (E : Finset ι) (x : ι → ℝ) :
    condMin E x = if h : E.Nonempty then E.inf' h x else 0 := rfl

/-- `condMin` on `∅` vanishes. -/
@[simp, grind =]
theorem condMin_empty (x : ι → ℝ) : condMin ∅ x = 0 := by
  simp [condMin_def]

/-- `condMin` on a nonempty finite set equals `E.inf' h x`. -/
theorem condMin_of_nonempty {E : Finset ι} (h : E.Nonempty) (x : ι → ℝ) :
    condMin E x = E.inf' h x := by
  simp [condMin_def, h]

/-- `condMin` is an FCA on every collection `ℰ`. -/
theorem isFCA_condMin (ℰ : Finset (Finset ι)) : IsFCA ℰ condMin := by
  refine ⟨fun E _ x hx ↦ ?_, fun E _ hne x y _ _ hxy ↦ ?_, fun E _ hne ↦ ?_,
    fun _ _ ↦ condMin_empty _⟩
  · rcases E.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [condMin_of_nonempty hne]
      exact Finset.le_inf' hne x fun i _ ↦ hx i
  · rw [condMin_of_nonempty hne, condMin_of_nonempty hne]
    exact Finset.le_inf' hne y fun i hi ↦ (Finset.inf'_le x hi).trans (hxy i hi)
  · rw [condMin_of_nonempty hne]
    have ⟨i, hi⟩ := hne
    refine le_antisymm ?_ (Finset.le_inf' hne _ fun j hj ↦ by simp [hj])
    simpa [hi] using Finset.inf'_le ((E : Set ι)ᶜ.indicator fun _ ↦ (1 : ℝ)) hi

/-- Conditional sum operator `A^sum(x | E) = ∑ i ∈ E, x_i`. -/
def condSum (E : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ i ∈ E, x i

/-- Definitional unfolding of `condSum`. -/
theorem condSum_def (E : Finset ι) (x : ι → ℝ) :
    condSum E x = ∑ i ∈ E, x i := rfl

/-- `condSum` on `∅` vanishes. -/
@[simp, grind =]
theorem condSum_empty (x : ι → ℝ) : condSum ∅ x = 0 := by
  simp [condSum_def]

/-- `condSum` is an FCA on every collection `ℰ`. -/
theorem isFCA_condSum (ℰ : Finset (Finset ι)) : IsFCA ℰ condSum := by
  refine ⟨fun _ _ _ hx ↦ Finset.sum_nonneg fun i _ ↦ hx i,
    fun _ _ _ _ _ _ _ hxy ↦ Finset.sum_le_sum hxy,
    fun E _ _ ↦ Finset.sum_eq_zero fun i hi ↦ by simp [hi],
    fun _ _ ↦ condSum_empty _⟩

/-- `condSum` is set-monotone on every collection `ℰ`. -/
theorem isSetMonotoneFCA_condSum (ℰ : Finset (Finset ι)) : IsSetMonotoneFCA ℰ condSum :=
  ⟨isFCA_condSum ℰ, fun _ _ _ _ hEF _ hx ↦
    Finset.sum_le_sum_of_subset_of_nonneg hEF fun i _ _ ↦ hx i⟩

end FCA

/-! ### Generalized Survival Function -/

section GSF

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The generalized survival function `μ_A(x, α) = min {μ(Eᶜ) : A(x | E) ≤ α, E ∈ ℰ}`. -/
noncomputable def gsf (ℰ : Finset (Finset ι)) (A : Finset ι → (ι → ℝ) → ℝ)
    (μ : Finset ι → ℝ) (x : ι → ℝ) (α : ℝ) : ℝ :=
  sInf ((fun E ↦ μ Eᶜ) '' {E ∈ ℰ | A E x ≤ α})

/-- Definitional unfolding of `gsf`. -/
theorem gsf_def (ℰ : Finset (Finset ι)) (A : Finset ι → (ι → ℝ) → ℝ)
    (μ : Finset ι → ℝ) (x : ι → ℝ) (α : ℝ) :
    gsf ℰ A μ x α = sInf ((fun E ↦ μ Eᶜ) '' {E ∈ ℰ | A E x ≤ α}) := rfl

private lemma gsf_image_nonempty {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {α : ℝ} (hα : 0 ≤ α) :
    ((fun E ↦ μ Eᶜ) '' {E ∈ ℰ | A E x ≤ α}).Nonempty := by
  refine ⟨μ (∅ : Finset ι)ᶜ, ∅, ?_, rfl⟩
  simp only [Set.mem_ofPred_eq]
  exact ⟨hℰ.empty_mem, by rw [hA.apply_empty hx]; exact hα⟩

private lemma gsf_image_bddBelow (ℰ : Finset (Finset ι)) (A : Finset ι → (ι → ℝ) → ℝ)
    (μ : Finset ι → ℝ) (x : ι → ℝ) (α : ℝ) :
    BddBelow ((fun E ↦ μ Eᶜ) '' {E ∈ ℰ | A E x ≤ α}) := by
  have hsub : {E : Finset ι | E ∈ ℰ ∧ A E x ≤ α} ⊆ (ℰ : Set (Finset ι)) := fun _ hE ↦ hE.1
  exact (((Finset.finite_toSet ℰ).subset hsub).image fun E ↦ μ Eᶜ).bddBelow

/-- Upper bound on `gsf` from any admissible `E ∈ ℰ` satisfying `A E x ≤ α`. -/
theorem gsf_le_of_mem {ℰ : Finset (Finset ι)} (A : Finset ι → (ι → ℝ) → ℝ)
    (μ : Finset ι → ℝ) {x : ι → ℝ} {α : ℝ} {E : Finset ι} (hE : E ∈ ℰ) (hAE : A E x ≤ α) :
    gsf ℰ A μ x α ≤ μ Eᶜ :=
  csInf_le (gsf_image_bddBelow ℰ A μ x α) ⟨E, ⟨hE, hAE⟩, rfl⟩

/-- Lower bound characterization of `gsf` when `α ≥ 0`. -/
theorem le_gsf_iff {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {α : ℝ} (hα : 0 ≤ α) {c : ℝ} :
    c ≤ gsf ℰ A μ x α ↔ ∀ E ∈ ℰ, A E x ≤ α → c ≤ μ Eᶜ := by
  rw [gsf_def, le_csInf_iff (gsf_image_bddBelow ℰ A μ x α) (gsf_image_nonempty hℰ hA μ hx hα)]
  constructor
  · intro h E hE hAE
    exact h (μ Eᶜ) ⟨E, ⟨hE, hAE⟩, rfl⟩
  · rintro h _ ⟨E, ⟨hE, hAE⟩, rfl⟩
    exact h E hE hAE

/-- The minimum defining `gsf` is attained at some admissible `E ∈ ℰ`. -/
theorem exists_mem_eq_gsf {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {α : ℝ} (hα : 0 ≤ α) :
    ∃ E ∈ ℰ, A E x ≤ α ∧ gsf ℰ A μ x α = μ Eᶜ := by
  classical
  let s : Finset ℝ := (ℰ.filter fun E ↦ A E x ≤ α).image fun E ↦ μ Eᶜ
  have hs : s.Nonempty := ⟨μ (∅ : Finset ι)ᶜ, Finset.mem_image.mpr
    ⟨∅, Finset.mem_filter.mpr ⟨hℰ.empty_mem, by rw [hA.apply_empty hx]; exact hα⟩, rfl⟩⟩
  obtain ⟨E, hE_mem, hE_eq⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
  rw [Finset.mem_filter] at hE_mem
  refine ⟨E, hE_mem.1, hE_mem.2, ?_⟩
  rw [hE_eq, gsf_def]
  have himg : ((fun E ↦ μ Eᶜ) '' {E ∈ ℰ | A E x ≤ α}) = (s : Set ℝ) := by
    ext r
    simp [s]
  rw [himg]
  exact le_antisymm (csInf_le s.bddBelow (Finset.min'_mem s hs))
    (le_csInf hs fun y hy ↦ Finset.min'_le s y hy)

/-- `gsf` is nonnegative on `[0, +∞)`. -/
theorem gsf_nonneg {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ gsf ℰ A μ x α :=
  (le_gsf_iff hℰ hA μ hx hα).mpr fun E hE _ ↦
    hμ.nonneg (mem_complCollection_iff.mpr (by simpa using hE))

/-- `gsf` is bounded above by `μ Finset.univ` on `[0, +∞)`. -/
theorem gsf_le_univ {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α ≤ μ Finset.univ := by
  have h : gsf ℰ A μ x α ≤ μ (∅ : Finset ι)ᶜ :=
    gsf_le_of_mem A μ hℰ.empty_mem (show A ∅ x ≤ α by rw [hA.apply_empty hx]; exact hα)
  simpa using h

/-- `gsf` is antitone on `[0, +∞)`. -/
theorem gsf_antitoneOn {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    AntitoneOn (gsf ℰ A μ x) (Set.Ici 0) := by
  intro α hα β _ hαβ
  exact (le_gsf_iff hℰ hA μ hx hα).mpr fun E hE hAE ↦
    gsf_le_of_mem A μ hE (show A E x ≤ β from hAE.trans hαβ)

/-- For a collection `ℰ`, an FCA `A`, a monotone measure `μ` on `complCollection ℰ`, and `x ≥ 0`,
`gsf ℰ A μ x α = 0` whenever `A Finset.univ x ≤ α`. -/
theorem gsf_eq_zero_of_le {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {α : ℝ} (hα : A Finset.univ x ≤ α) :
    gsf ℰ A μ x α = 0 := by
  have hα0 : 0 ≤ α := (hA.apply_nonneg hℰ.univ_mem hx).trans hα
  refine le_antisymm ?_ (gsf_nonneg hℰ hA hμ hx hα0)
  have hle := gsf_le_of_mem A μ hℰ.univ_mem hα
  simpa [hμ.map_empty] using hle

end GSF

/-! ### Half-Open Intervals and Prefix Minima on `WithTop ℝ` -/

section HalfOpenIntervals

/-- Half-open interval `[a, b)` in `ℝ` with extended-real endpoints in `WithTop ℝ`. -/
def halfOpen (a b : WithTop ℝ) : Set ℝ :=
  {α : ℝ | a ≤ (α : WithTop ℝ) ∧ (α : WithTop ℝ) < b}

/-- Definitional unfolding of `halfOpen`. -/
theorem halfOpen_def (a b : WithTop ℝ) :
    halfOpen a b = {α : ℝ | a ≤ (α : WithTop ℝ) ∧ (α : WithTop ℝ) < b} := rfl

/-- Membership characterization for `halfOpen`. -/
@[simp, grind =]
theorem mem_halfOpen_iff {a b : WithTop ℝ} {α : ℝ} :
    α ∈ halfOpen a b ↔ a ≤ (α : WithTop ℝ) ∧ (α : WithTop ℝ) < b := Iff.rfl

/-- With two finite endpoints, `halfOpen` reduces to `Set.Ico`. -/
theorem halfOpen_coe_coe (a b : ℝ) :
    halfOpen (a : WithTop ℝ) (b : WithTop ℝ) = Set.Ico a b := by
  ext α
  simp [WithTop.coe_le_coe, WithTop.coe_lt_coe]

/-- With finite left endpoint and `⊤` right endpoint, `halfOpen` reduces to `Set.Ici`. -/
theorem halfOpen_coe_top (a : ℝ) :
    halfOpen (a : WithTop ℝ) ⊤ = Set.Ici a := by
  ext α
  simp [WithTop.coe_le_coe, WithTop.coe_lt_top]

/-- With `⊤` left endpoint, `halfOpen` is empty. -/
@[simp]
theorem halfOpen_top_left (b : WithTop ℝ) : halfOpen ⊤ b = ∅ := by
  ext α
  simp

/-- `halfOpen a b` is empty whenever `b ≤ a`. -/
theorem halfOpen_eq_empty_of_le {a b : WithTop ℝ} (h : b ≤ a) : halfOpen a b = ∅ := by
  ext α
  simp only [mem_halfOpen_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro ha
  exact h.trans ha

/-- `halfOpen a b = ∅` if and only if `b ≤ a`. -/
theorem halfOpen_eq_empty_iff {a b : WithTop ℝ} : halfOpen a b = ∅ ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    cases a with
    | top => exact absurd hlt (not_lt_of_ge le_top)
    | coe a₀ =>
      have hne : a₀ ∈ halfOpen (a₀ : WithTop ℝ) b := ⟨le_rfl, hlt⟩
      rw [h] at hne
      exact hne
  · exact halfOpen_eq_empty_of_le

/-- Every `halfOpen a b` is Borel measurable. -/
theorem measurableSet_halfOpen (a b : WithTop ℝ) : MeasurableSet (halfOpen a b) := by
  cases a with
  | top => simp
  | coe a₀ =>
    cases b with
    | top => rw [halfOpen_coe_top]; exact measurableSet_Ici
    | coe b₀ => rw [halfOpen_coe_coe]; exact measurableSet_Ico

/-- Adjacent half-open intervals union when `a ≤ b ≤ c`. -/
theorem halfOpen_union_halfOpen {a b c : WithTop ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    halfOpen a b ∪ halfOpen b c = halfOpen a c := by
  ext α
  simp only [mem_union, mem_halfOpen_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans_le hbc⟩
    · exact ⟨hab.trans h1, h2⟩
  · intro ⟨h1, h2⟩
    rcases lt_or_ge (α : WithTop ℝ) b with h | h
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨h, h2⟩

/-- Extended sequence `ℕ → WithTop ℝ` with value `⊤` from index `κ` onward. -/
def seqWithTop {κ : ℕ} (f : Fin κ → ℝ) (k : ℕ) : WithTop ℝ :=
  if h : k < κ then (f ⟨k, h⟩ : WithTop ℝ) else ⊤

/-- Definitional unfolding of `seqWithTop`. -/
theorem seqWithTop_def {κ : ℕ} (f : Fin κ → ℝ) (k : ℕ) :
    seqWithTop f k = if h : k < κ then (f ⟨k, h⟩ : WithTop ℝ) else ⊤ := rfl

/-- Evaluation of `seqWithTop` at `i : Fin κ`. -/
@[simp, grind =]
theorem seqWithTop_fin {κ : ℕ} (f : Fin κ → ℝ) (i : Fin κ) :
    seqWithTop f i.1 = (f i : WithTop ℝ) := by
  simp [seqWithTop_def, i.2]

/-- Evaluation of `seqWithTop` at `k ≥ κ`. -/
@[simp, grind =]
theorem seqWithTop_of_le {κ : ℕ} (f : Fin κ → ℝ) {k : ℕ} (hk : κ ≤ k) :
    seqWithTop f k = ⊤ := by
  simp [seqWithTop_def, not_lt.mpr hk]

/-- Monotonicity of `f` lifts to `seqWithTop f`. -/
theorem monotone_seqWithTop {κ : ℕ} {f : Fin κ → ℝ} (hf : Monotone f) :
    Monotone (seqWithTop f) := by
  intro a b hab
  by_cases hb : b < κ
  · have ha : a < κ := hab.trans_lt hb
    simp only [seqWithTop_def, ha, hb, ↓reduceDIte, WithTop.coe_le_coe]
    exact hf (Fin.mk_le_mk.mpr hab)
  · rw [seqWithTop_of_le f (not_lt.mp hb)]
    exact le_top

/-- Prefix minimum over `{k : Fin κ | k.1 ≤ j}` in `WithTop ℝ`. -/
noncomputable def prefixMinLe {κ : ℕ} (g : Fin κ → ℝ) (j : ℕ) : WithTop ℝ :=
  ((Finset.univ.filter fun k : Fin κ ↦ k.1 ≤ j).image g).min

/-- Definitional unfolding of `prefixMinLe`. -/
theorem prefixMinLe_def {κ : ℕ} (g : Fin κ → ℝ) (j : ℕ) :
    prefixMinLe g j = ((Finset.univ.filter fun k : Fin κ ↦ k.1 ≤ j).image g).min := rfl

/-- Prefix minimum over `{k : Fin κ | k.1 < j}` in `WithTop ℝ` (`⊤` when `j = 0`). -/
noncomputable def prefixMinLt {κ : ℕ} (g : Fin κ → ℝ) (j : ℕ) : WithTop ℝ :=
  ((Finset.univ.filter fun k : Fin κ ↦ k.1 < j).image g).min

/-- Definitional unfolding of `prefixMinLt`. -/
theorem prefixMinLt_def {κ : ℕ} (g : Fin κ → ℝ) (j : ℕ) :
    prefixMinLt g j = ((Finset.univ.filter fun k : Fin κ ↦ k.1 < j).image g).min := rfl

/-- At `j = 0`, `prefixMinLt g 0 = ⊤`. -/
@[simp, grind =]
theorem prefixMinLt_zero {κ : ℕ} (g : Fin κ → ℝ) : prefixMinLt g 0 = ⊤ := by
  simp [prefixMinLt_def]

/-- `prefixMinLt g (j + 1)` equals `prefixMinLe g j`. -/
@[simp, grind =]
theorem prefixMinLt_succ {κ : ℕ} (g : Fin κ → ℝ) (j : ℕ) :
    prefixMinLt g (j + 1) = prefixMinLe g j := by
  simp only [prefixMinLt_def, prefixMinLe_def]
  rw [show (Finset.univ.filter fun k : Fin κ ↦ k.1 < j + 1) =
    Finset.univ.filter fun k : Fin κ ↦ k.1 ≤ j from
    Finset.filter_congr fun k _ ↦ Nat.lt_succ_iff]

/-- `prefixMinLe g` is antitone. -/
theorem antitone_prefixMinLe {κ : ℕ} (g : Fin κ → ℝ) : Antitone (prefixMinLe g) := by
  intro a b hab
  refine Finset.min_mono (Finset.image_subset_image ?_)
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hk.trans hab

/-- `prefixMinLt g` is antitone. -/
theorem antitone_prefixMinLt {κ : ℕ} (g : Fin κ → ℝ) : Antitone (prefixMinLt g) := by
  intro a b hab
  refine Finset.min_mono (Finset.image_subset_image ?_)
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hk.trans_le hab

/-- `prefixMinLe g j ≤ prefixMinLt g j`. -/
theorem prefixMinLe_le_prefixMinLt {κ : ℕ} (g : Fin κ → ℝ) (j : ℕ) :
    prefixMinLe g j ≤ prefixMinLt g j := by
  refine Finset.min_mono (Finset.image_subset_image ?_)
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hk.le

/-- Any `k ≤ j` gives `(g k : WithTop ℝ) ≥ prefixMinLe g j`. -/
theorem prefixMinLe_le_of_le {κ : ℕ} (g : Fin κ → ℝ) {j : ℕ} {k : Fin κ} (hk : k.1 ≤ j) :
    prefixMinLe g j ≤ (g k : WithTop ℝ) :=
  Finset.min_le (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)

/-- Upper bound characterization for `prefixMinLe`. -/
theorem le_prefixMinLe_iff {κ : ℕ} (g : Fin κ → ℝ) (j : ℕ) (a : WithTop ℝ) :
    a ≤ prefixMinLe g j ↔ ∀ k : Fin κ, k.1 ≤ j → a ≤ (g k : WithTop ℝ) := by
  rw [prefixMinLe_def, Finset.le_min_iff]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h k hk ↦ h (g k) ⟨k, hk, rfl⟩, by rintro h _ ⟨k, hk, rfl⟩; exact h k hk⟩

/-- Upper bound characterization for `prefixMinLt`. -/
theorem le_prefixMinLt_iff {κ : ℕ} (g : Fin κ → ℝ) (j : ℕ) (a : WithTop ℝ) :
    a ≤ prefixMinLt g j ↔ ∀ k : Fin κ, k.1 < j → a ≤ (g k : WithTop ℝ) := by
  rw [prefixMinLt_def, Finset.le_min_iff]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h k hk ↦ h (g k) ⟨k, hk, rfl⟩, by rintro h _ ⟨k, hk, rfl⟩; exact h k hk⟩

/-- For `j : Fin κ`, `prefixMinLe g j.1` is finite (attained by some `k ≤ j`). -/
theorem exists_eq_prefixMinLe {κ : ℕ} (g : Fin κ → ℝ) (j : Fin κ) :
    ∃ k : Fin κ, k ≤ j ∧ prefixMinLe g j.1 = (g k : WithTop ℝ) := by
  let s := Finset.univ.filter fun k : Fin κ ↦ k.1 ≤ j.1
  have hs : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have himg : (s.image g).Nonempty := hs.image g
  obtain ⟨m, hm_mem, hm_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (s.image g) himg)
  refine ⟨m, Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hm_mem).2, ?_⟩
  rw [prefixMinLe_def, ← Finset.coe_min' himg, hm_eq]

/-- For `j ≥ κ`, `prefixMinLe g j` equals the global minimum over `Fin κ`. -/
theorem prefixMinLe_of_ge {κ : ℕ} (g : Fin κ → ℝ) {j : ℕ} (hj : κ ≤ j) :
    prefixMinLe g j = (Finset.univ.image g).min := by
  simp only [prefixMinLe_def]
  congr 2
  ext k
  simp [k.2.le.trans hj]

end HalfOpenIntervals

/-! ### Enumerations `E_*`, `F_*`, and Complement Permutation `(·)` -/

section Enumerations

section SetEnum

variable {ι : Type*}

/-- Nondecreasing enumeration `E_* : Fin κ ≃ ↥ℰ` sorted by `i ↦ A (E_* i).1 x`. -/
def IsNondecSetEnum (ℰ : Finset (Finset ι)) (A : Finset ι → (ι → ℝ) → ℝ) (x : ι → ℝ)
    {κ : ℕ} (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) : Prop :=
  Monotone fun i : Fin κ ↦ A (E_ i).1 x

/-- Definitional unfolding of `IsNondecSetEnum`. -/
theorem isNondecSetEnum_def (ℰ : Finset (Finset ι)) (A : Finset ι → (ι → ℝ) → ℝ) (x : ι → ℝ)
    {κ : ℕ} (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) :
    IsNondecSetEnum ℰ A x E_ = Monotone (fun i : Fin κ ↦ A (E_ i).1 x) := rfl

/-- Characterization of `IsNondecSetEnum`. -/
@[simp, grind =]
theorem isNondecSetEnum_iff {ℰ : Finset (Finset ι)} {A : Finset ι → (ι → ℝ) → ℝ} {x : ι → ℝ}
    {κ : ℕ} {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} :
    IsNondecSetEnum ℰ A x E_ ↔ Monotone (fun i : Fin κ ↦ A (E_ i).1 x) := Iff.rfl

/-- Every collection and vector admits a nondecreasing enumeration `E_* : Fin ℰ.card ≃ ↥ℰ`. -/
theorem exists_nondecSetEnum (ℰ : Finset (Finset ι)) (A : Finset ι → (ι → ℝ) → ℝ) (x : ι → ℝ) :
    ∃ E_ : Fin ℰ.card ≃ {E : Finset ι // E ∈ ℰ}, IsNondecSetEnum ℰ A x E_ := by
  have hcard : Fintype.card {E : Finset ι // E ∈ ℰ} = ℰ.card := Fintype.card_coe ℰ
  obtain ⟨τ, hτ⟩ := exists_equiv_monotone (fun E : {E : Finset ι // E ∈ ℰ} ↦ A E.1 x)
  exact ⟨(Fin.castOrderIso hcard.symm).toEquiv.trans τ, fun i j hij ↦ hτ (by simpa using hij)⟩

/-- For any nondecreasing enumeration `E_*` on an FCA, the initial value at `0` is `0`. -/
theorem IsNondecSetEnum.apply_zero [Fintype ι] {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {κ : ℕ} [NeZero κ] {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}}
    (hE_ : IsNondecSetEnum ℰ A x E_) : A (E_ 0).1 x = 0 := by
  refine le_antisymm ?_ (hA.apply_nonneg (E_ 0).2 hx)
  let i0 := E_.symm ⟨∅, hℰ.empty_mem⟩
  have hle := hE_ (Fin.zero_le i0)
  simpa [i0, hA.apply_empty hx] using hle

end SetEnum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nondecreasing enumeration `F_* : Fin κ ≃ ↥(complCollection ℰ)` sorted by `j ↦ μ (F_* j).1`. -/
def IsNondecMeasEnum (ℰ : Finset (Finset ι)) (μ : Finset ι → ℝ)
    {κ : ℕ} (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) : Prop :=
  Monotone fun j : Fin κ ↦ μ (F_ j).1

/-- Definitional unfolding of `IsNondecMeasEnum`. -/
theorem isNondecMeasEnum_def (ℰ : Finset (Finset ι)) (μ : Finset ι → ℝ)
    {κ : ℕ} (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) :
    IsNondecMeasEnum ℰ μ F_ = Monotone (fun j : Fin κ ↦ μ (F_ j).1) := rfl

/-- Characterization of `IsNondecMeasEnum`. -/
@[simp, grind =]
theorem isNondecMeasEnum_iff {ℰ : Finset (Finset ι)} {μ : Finset ι → ℝ}
    {κ : ℕ} {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}} :
    IsNondecMeasEnum ℰ μ F_ ↔ Monotone (fun j : Fin κ ↦ μ (F_ j).1) := Iff.rfl

/-- Every collection and measure admits a nondecreasing enumeration `F_*`. -/
theorem exists_nondecMeasEnum (ℰ : Finset (Finset ι)) (μ : Finset ι → ℝ) :
    ∃ F_ : Fin ℰ.card ≃ {F : Finset ι // F ∈ complCollection ℰ},
      IsNondecMeasEnum ℰ μ F_ := by
  have hcard : Fintype.card {F : Finset ι // F ∈ complCollection ℰ} = ℰ.card := by
    rw [Fintype.card_coe, card_complCollection]
  obtain ⟨τ, hτ⟩ := exists_equiv_monotone (fun F : {F : Finset ι // F ∈ complCollection ℰ} ↦ μ F.1)
  exact ⟨(Fin.castOrderIso hcard.symm).toEquiv.trans τ, fun i j hij ↦ hτ (by simpa using hij)⟩

/-- For any nondecreasing enumeration `F_*` of a monotone measure, `μ (F_* 0) = 0`. -/
theorem IsNondecMeasEnum.apply_zero {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {κ : ℕ} [NeZero κ] {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) : μ (F_ 0).1 = 0 := by
  refine le_antisymm ?_ (hμ.nonneg (F_ 0).2)
  let j0 := F_.symm ⟨∅, hℰ.complCollection.empty_mem⟩
  have hle := hF_ (Fin.zero_le j0)
  simpa [j0, hμ.map_empty] using hle

/-- The index permutation `(·) : Equiv.Perm (Fin κ)` satisfying `F_* (compPerm i) = (E_* i)ᶜ`. -/
def compPerm {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) : Equiv.Perm (Fin κ) :=
  (E_.trans (complEquiv ℰ)).trans F_.symm

/-- Definitional characterization: `F_* (compPerm E_ F_ i) = (E_* i)ᶜ`. -/
@[simp, grind =]
theorem val_F_compPerm {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (i : Fin κ) :
    (F_ (compPerm E_ F_ i)).1 = (E_ i).1ᶜ := by
  simp [compPerm]

/-- Inverse permutation `⟨·⟩ := (compPerm E_ F_).symm`: `E_* (⟨j⟩) = (F_* j)ᶜ`. -/
@[simp, grind =]
theorem val_E_compPerm_symm {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) :
    (E_ ((compPerm E_ F_).symm j)).1 = (F_ j).1ᶜ := by
  simp [compPerm]

/-- Shortcut equality `μ (E_* i)ᶜ = μ (F_* (compPerm i))`. -/
theorem mu_compl_E_eq {ℰ : Finset (Finset ι)} (μ : Finset ι → ℝ) {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (i : Fin κ) :
    μ (E_ i).1ᶜ = μ (F_ (compPerm E_ F_ i)).1 := by
  rw [val_F_compPerm]

/-- Shortcut equality `A (F_* j)ᶜ x = A (E_* (compPerm.symm j)) x`. -/
theorem agg_compl_F_eq {ℰ : Finset (Finset ι)} (A : Finset ι → (ι → ℝ) → ℝ) (x : ι → ℝ) {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) :
    A (F_ j).1ᶜ x = A (E_ ((compPerm E_ F_).symm j)).1 x := by
  rw [val_E_compPerm_symm]

end Enumerations

/-! ### Standard Discrete Choquet Integral and `lovaszExtension` Bridge -/

section StandardChoquet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Standard discrete Choquet integral along a sorted permutation `σ : Fin n ≃ ι`:
`∑ i, μ {σ k | i ≤ k} * (x (σ i) - prev)`. -/
noncomputable def stdChoquet (μ : Finset ι → ℝ) (x : ι → ℝ) : ℝ :=
  let n := Fintype.card ι
  let σ : Fin n ≃ ι := (exists_equiv_monotone x).choose
  ∑ i : Fin n,
    μ (Finset.univ.filter (fun j : Fin n ↦ i ≤ j) |>.image σ) *
      (x (σ i) - if _ : 0 < i.1 then x (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)
        else 0)

private lemma sum_by_parts_fin (n : ℕ) (a b : Fin n → ℝ) :
    (∑ i : Fin n, b i * (a i - if _ : 0 < i.1 then
      a ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else 0)) =
      ∑ i : Fin n, a i * (b i - if h : i.1 + 1 < n then b ⟨i.1 + 1, h⟩ else 0) := by
  cases n with
  | zero => simp
  | succ m =>
    have hL : (∑ i : Fin (m + 1), b i * (a i - if _ : 0 < i.1 then
        a ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else 0)) =
        (∑ i : Fin (m + 1), a i * b i) - ∑ k : Fin m, a k.castSucc * b k.succ := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, sub_zero, Fin.val_succ,
        Nat.succ_pos', Nat.add_one_sub_one, mul_sub, Finset.sum_sub_distrib]
      have hpos : b 0 * a 0 + ∑ k : Fin m, b k.succ * a k.succ = ∑ i : Fin (m + 1), a i * b i := by
        rw [Fin.sum_univ_succ, mul_comm (b 0) (a 0)]
        exact congrArg (a 0 * b 0 + ·) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
      have hneg : ∑ k : Fin m, b k.succ * a ⟨k.1, Nat.lt_of_le_of_lt (Nat.le_succ _) k.succ.2⟩ =
          ∑ k : Fin m, a k.castSucc * b k.succ :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hneg]; linarith
    have hR : (∑ i : Fin (m + 1), a i * (b i - if h : i.1 + 1 < m + 1 then
        b ⟨i.1 + 1, h⟩ else 0)) =
        (∑ i : Fin (m + 1), a i * b i) - ∑ k : Fin m, a k.castSucc * b k.succ := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, sub_zero, mul_sub,
        Finset.sum_sub_distrib]
      have hpos : (∑ k : Fin m, a k.castSucc * b k.castSucc) + a (Fin.last m) * b (Fin.last m) =
          ∑ i : Fin (m + 1), a i * b i :=
        (Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) ↦ a i * b i)).symm
      have hneg : ∑ k : Fin m, a k.castSucc * (if h : k.castSucc.1 + 1 < m + 1 then
          b ⟨k.castSucc.1 + 1, h⟩ else 0) = ∑ k : Fin m, a k.castSucc * b k.succ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : k.castSucc.1 + 1 < m + 1 := Nat.succ_lt_succ k.2
        simp only [hk, ↓reduceDIte]
        rfl
      rw [hneg]; linarith
    rw [hL, hR]

omit [Fintype ι] in
private lemma chainPrefix_rev_eq {n : ℕ} (ρ : Fin n ≃ ι) (k : Fin n) :
    chainPrefix (Fin.revPerm.trans ρ) k.rev.succ =
      (Finset.univ.filter (fun j : Fin n ↦ k ≤ j)).image ρ := by
  ext e
  simp only [mem_chainPrefix_iff, Equiv.symm_trans_apply,
    Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_succ, Fin.val_rev, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨ρ.symm e, ?_, ρ.apply_symm_apply e⟩
    rw [Fin.le_iff_val_le_val]
    have hlt := (ρ.symm e).2
    have hlt' := k.2
    omega
  · rintro ⟨j, hj, rfl⟩
    rw [Equiv.symm_apply_apply]
    rw [Fin.le_iff_val_le_val] at hj
    have hlt := j.2
    have hlt' := k.2
    omega

omit [Fintype ι] in
private lemma chainPrefix_rev_castSucc_eq {n : ℕ} (ρ : Fin n ≃ ι) (k : Fin n) :
    chainPrefix (Fin.revPerm.trans ρ) k.rev.castSucc =
      if h : k.1 + 1 < n then
        (Finset.univ.filter (fun j : Fin n ↦ ⟨k.1 + 1, h⟩ ≤ j)).image ρ
      else ∅ := by
  split_ifs with hk
  · ext e
    simp only [mem_chainPrefix_iff, Equiv.symm_trans_apply,
      Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_castSucc, Fin.val_rev, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨ρ.symm e, ?_, ρ.apply_symm_apply e⟩
      rw [Fin.le_iff_val_le_val]
      dsimp only
      have hlt := (ρ.symm e).2
      have hlt' := k.2
      omega
    · rintro ⟨j, hj, rfl⟩
      rw [Equiv.symm_apply_apply]
      rw [Fin.le_iff_val_le_val] at hj
      dsimp only at hj
      have hlt := j.2
      have hlt' := k.2
      omega
  · ext e
    simp only [mem_chainPrefix_iff, Equiv.symm_trans_apply,
      Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_castSucc, Fin.val_rev, Finset.notMem_empty,
      iff_false, not_lt]
    have hlt := (ρ.symm e).2
    have hle := k.2
    omega

/-- When `μ ∅ = 0`, the standard discrete Choquet integral agrees with `lovaszExtension μ x`. -/
theorem stdChoquet_eq_lovaszExtension (μ : Finset ι → ℝ) (h0 : μ ∅ = 0) (x : ι → ℝ) :
    stdChoquet μ x = lovaszExtension μ x := by
  dsimp only [stdChoquet]
  let n := Fintype.card ι
  let τ : Fin n ≃ ι := (exists_equiv_monotone x).choose
  have hτ : Monotone (x ∘ τ) := (exists_equiv_monotone x).choose_spec
  let σ : Fin n ≃ ι := Fin.revPerm.trans τ
  have hσ : Antitone (x ∘ σ) := fun i j hij ↦ hτ (Fin.rev_le_rev.mpr hij)
  rw [lovaszExtension_eq_sum_greedyVec μ hσ, sum_by_parts_fin n (fun i ↦ x (τ i))]
  rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrev_app : σ i.rev = τ i := by simp [σ]
  have hgv : greedyVec μ σ (τ i) =
      μ (Finset.univ.filter (fun j : Fin n ↦ i ≤ j) |>.image τ) -
        if h : i.1 + 1 < n then
          μ (Finset.univ.filter (fun j : Fin n ↦ ⟨i.1 + 1, h⟩ ≤ j) |>.image τ) else 0 := by
    rw [← hrev_app, greedyVec_sigma, chainPrefix_rev_eq, chainPrefix_rev_castSucc_eq]
    split_ifs <;> simp [h0]
  rw [hgv]

/-- Any nondecreasing permutation `σ : Fin (Fintype.card ι) ≃ ι` of `x` computes `stdChoquet μ x`
as the sum of upper-tail measures weighted by adjacent score differences when `μ ∅ = 0`. -/
theorem stdChoquet_eq_sum_of_monotone (μ : Finset ι → ℝ) (h0 : μ ∅ = 0) {x : ι → ℝ}
    {σ : Fin (Fintype.card ι) ≃ ι} (hσ : Monotone (x ∘ σ)) :
    stdChoquet μ x =
      ∑ i : Fin (Fintype.card ι),
        μ (Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ i ≤ j) |>.image σ) *
          (x (σ i) - if _ : 0 < i.1 then
            x (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) else 0) := by
  rw [stdChoquet_eq_lovaszExtension μ h0 x]
  let n := Fintype.card ι
  let ρ : Fin n ≃ ι := Fin.revPerm.trans σ
  have hρ : Antitone (x ∘ ρ) := fun i j hij ↦ hσ (Fin.rev_le_rev.mpr hij)
  rw [lovaszExtension_eq_sum_greedyVec μ hρ, sum_by_parts_fin n (fun i ↦ x (σ i)),
    ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrev_app : ρ i.rev = σ i := by simp [ρ]
  have hgv : greedyVec μ ρ (σ i) =
      μ (Finset.univ.filter (fun j : Fin n ↦ i ≤ j) |>.image σ) -
        if h : i.1 + 1 < n then
          μ (Finset.univ.filter (fun j : Fin n ↦ ⟨i.1 + 1, h⟩ ≤ j) |>.image σ) else 0 := by
    rw [← hrev_app, greedyVec_sigma, chainPrefix_rev_eq, chainPrefix_rev_castSucc_eq]
    split_ifs <;> simp [h0]
  rw [hgv]

end StandardChoquet

end Papers.arxiv_2306_12889
