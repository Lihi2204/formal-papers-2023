module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato, "Normed spaces using
   intrinsically Lipschitz sections and Extension Theorem for the intrinsically H\"older
   sections", arXiv:2301.01735 (v1), https://arxiv.org/abs/2301.01735. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Maps.OpenQuotient
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Intrinsically Hölder and Intrinsically Lipschitz Sections

This module formalizes the foundational definitions and characterizations of intrinsically Hölder
and intrinsically Lipschitz sections from the first two sections of Daniela Di Donato,
*Normed spaces using intrinsically Lipschitz sections and Extension Theorem for the intrinsically
H\"older sections* (`arXiv:2301.01735v1`), verified under standard Lean axioms.

## Main declarations

* `IsSection`: right-inverse section predicate `π ∘ φ = id` (`Function.LeftInverse π φ`).
* `IsIntrinsicHolderSection`: intrinsically `(L, α)`-Hölder sections of `π : X → Y` from a
  pseudometric space `X` to `Y`, together with range characterization and automatic continuity for
  open quotient maps (`IsOpenQuotientMap π`).
* `IsIntrinsicLipschitzSection`: intrinsically `L`-Lipschitz sections (`α = 1`), with comparison to
  `(L, 1)`-Hölder and `(L + 1)`-Lipschitz constants and automatic continuity.
* `isIntrinsicHolderSection_of_dist_le_mul_rpow` and
  `exists_dist_le_mul_rpow_of_isIntrinsicHolderSection`: equivalence between the additive `(L, α)`
  intrinsic Hölder inequality and a single-power bound `dist (φ y₁) (φ y₂) ≤ K * infDist ^ α`
  under `Bornology.IsBounded (Set.range φ)` (with corollaries for `BoundedSpace X` and
  `CompactSpace Y` under `IsOpenQuotientMap π`).
* `exists_counterexample_prop_bounded_target`: counterexample on `X = ℝ`, `Y = Set.Ioo (0 : ℝ) 1`
  showing that `BoundedSpace Y` on a metric target `Y` alone does not suffice for the single-power
  equivalence without boundedness of `Set.range φ`.
* `intrinsicCone`, `isIntrinsicHolderSection_iff_disjoint_intrinsicCone`: cone-avoidance
  characterization of intrinsically `(L, α)`-Hölder sections.
* `relativeIntrinsicCone`, `IsIntrinsicHolderWrt`, `isIntrinsicHolderWrt_iff_exists_eq`: relative
  intrinsic cones and intrinsically `(L, α)`-Hölder sections with respect to a reference section
  `ψ` at a point `xHat`.

## Source correspondence

* Definition 1.1 (`Normed.tex`, lines 176–190): `IsSection`, `IsIntrinsicHolderSection`,
  `IsIntrinsicLipschitzSection`, `isIntrinsicHolderSection_iff_range`, and automatic continuity
  under `IsOpenQuotientMap π` (line 169).
* Proposition 2.1 (`Normed.tex`, lines 237–249): `isIntrinsicHolderSection_of_dist_le_mul_rpow`,
  `exists_dist_le_mul_rpow_of_isIntrinsicHolderSection`, and boundedness/compactness corollaries.
* Proposition 2.2 (`Normed.tex`, lines 264–282): `intrinsicCone` and
  `isIntrinsicHolderSection_iff_disjoint_intrinsicCone`.
* Definition 2.3 and Remark 2.4 (`Normed.tex`, lines 292–321): `relativeIntrinsicCone`,
  `IsIntrinsicHolderWrt`, `IsIntrinsicHolderWrt.dist_le_of_mem_range`, and
  `isIntrinsicHolderWrt_iff_exists_eq`.

## Statement adjustments

Proposition 1 of `arXiv:2301.01735v1` states the equivalence between the additive `(L, α)`
intrinsic Hölder inequality and the single-power inequality `d(φ y₁, φ y₂) ≤ K d(φ y₁, π⁻¹ y₂)^α`
under the assumption that `Y` is a bounded topological space. When `Y` is a bounded metric space
(`BoundedSpace Y`), the single-power condition still fails if `Set.range φ` is unbounded in `X`, as
witnessed by `exists_counterexample_prop_bounded_target` with `X = ℝ`, `Y = (0, 1)`, and
`π x = 1 / 2 + arctan x / π`. Adding `Bornology.IsBounded (Set.range φ)` (which follows from
`BoundedSpace X`, or from `CompactSpace Y` when `π` is an open quotient map) restores the
equivalence.
-/

@[expose] public section

namespace Papers.arxiv_2301_01735

section IntrinsicDefinitions

/-- A map `φ : Y → X` is a *section* of `π : X → Y` if `π (φ y) = y` for every `y : Y`. -/
def IsSection {X Y : Type*} (π : X → Y) (φ : Y → X) : Prop :=
  Function.LeftInverse π φ

/-- Definitional equality for `IsSection`. -/
theorem isSection_def {X Y : Type*} (π : X → Y) (φ : Y → X) :
    IsSection π φ = Function.LeftInverse π φ := rfl

/-- A map `φ : Y → X` is a section of `π : X → Y` iff `π (φ y) = y` for all `y : Y`. -/
@[simp, grind =]
theorem isSection_iff {X Y : Type*} (π : X → Y) (φ : Y → X) :
    IsSection π φ ↔ ∀ y : Y, π (φ y) = y := Iff.rfl

/-- Applying `π` to `φ y` recovers `y` when `φ` is a section of `π`. -/
theorem IsSection.apply {X Y : Type*} {π : X → Y} {φ : Y → X}
    (hφ : IsSection π φ) (y : Y) : π (φ y) = y := hφ y

/-- Every section `φ` of `π` is injective. -/
theorem IsSection.injective {X Y : Type*} {π : X → Y} {φ : Y → X}
    (hφ : IsSection π φ) : Function.Injective φ :=
  Function.LeftInverse.injective hφ

/-- For any section `φ` of `π` and any `y : Y`, `φ y` belongs to the fiber `π ⁻¹' {y}`. -/
theorem IsSection.mem_preimage {X Y : Type*} {π : X → Y} {φ : Y → X}
    (hφ : IsSection π φ) (y : Y) : φ y ∈ π ⁻¹' {y} :=
  hφ.apply y

/-- Every fiber `π ⁻¹' {y}` is nonempty whenever `π` admits a section `φ`. -/
theorem IsSection.preimage_nonempty {X Y : Type*} {π : X → Y} {φ : Y → X}
    (hφ : IsSection π φ) (y : Y) : (π ⁻¹' {y}).Nonempty :=
  ⟨φ y, hφ.mem_preimage y⟩

/-- A map `φ : Y → X` is an *intrinsically `(L, α)`-Hölder section* of `π : X → Y` if it is a
section of `π` satisfying
`dist (φ y₁) (φ y₂) ≤ L * (Metric.infDist (φ y₁) (π ⁻¹' {y₂})) ^ α +
Metric.infDist (φ y₁) (π ⁻¹' {y₂})` for all `y₁, y₂ : Y`. -/
def IsIntrinsicHolderSection {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (L α : ℝ) (φ : Y → X) : Prop :=
  IsSection π φ ∧
    ∀ y₁ y₂ : Y,
      dist (φ y₁) (φ y₂) ≤
        L * (Metric.infDist (φ y₁) (π ⁻¹' {y₂})) ^ α +
          Metric.infDist (φ y₁) (π ⁻¹' {y₂})

/-- Definitional equality for `IsIntrinsicHolderSection`. -/
theorem isIntrinsicHolderSection_def {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (L α : ℝ) (φ : Y → X) :
    IsIntrinsicHolderSection π L α φ =
      (IsSection π φ ∧
        ∀ y₁ y₂ : Y,
          dist (φ y₁) (φ y₂) ≤
            L * (Metric.infDist (φ y₁) (π ⁻¹' {y₂})) ^ α +
              Metric.infDist (φ y₁) (π ⁻¹' {y₂})) := rfl

/-- Unfolding equivalence for `IsIntrinsicHolderSection`. -/
@[simp, grind =]
theorem isIntrinsicHolderSection_iff {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (L α : ℝ) (φ : Y → X) :
    IsIntrinsicHolderSection π L α φ ↔
      IsSection π φ ∧
        ∀ y₁ y₂ : Y,
          dist (φ y₁) (φ y₂) ≤
            L * (Metric.infDist (φ y₁) (π ⁻¹' {y₂})) ^ α +
              Metric.infDist (φ y₁) (π ⁻¹' {y₂}) := Iff.rfl

/-- An intrinsically `(L, α)`-Hölder section is in particular a section of `π`. -/
theorem IsIntrinsicHolderSection.isSection {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {L α : ℝ} {φ : Y → X}
    (hφ : IsIntrinsicHolderSection π L α φ) : IsSection π φ := hφ.1

/-- Pointwise intrinsic `(L, α)`-Hölder distance bound for `φ`. -/
theorem IsIntrinsicHolderSection.dist_le {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {L α : ℝ} {φ : Y → X}
    (hφ : IsIntrinsicHolderSection π L α φ) (y₁ y₂ : Y) :
    dist (φ y₁) (φ y₂) ≤
      L * (Metric.infDist (φ y₁) (π ⁻¹' {y₂})) ^ α +
        Metric.infDist (φ y₁) (π ⁻¹' {y₂}) := hφ.2 y₁ y₂

/-- Monotonicity of `IsIntrinsicHolderSection` in the constant `L`. -/
theorem IsIntrinsicHolderSection.mono_const {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {L₁ L₂ α : ℝ} {φ : Y → X}
    (hL : L₁ ≤ L₂) (hφ : IsIntrinsicHolderSection π L₁ α φ) :
    IsIntrinsicHolderSection π L₂ α φ := by
  refine ⟨hφ.isSection, fun y₁ y₂ ↦ (hφ.dist_le y₁ y₂).trans ?_⟩
  have hrpow : 0 ≤ (Metric.infDist (φ y₁) (π ⁻¹' {y₂})) ^ α :=
    Real.rpow_nonneg Metric.infDist_nonneg α
  have hmul :
      L₁ * (Metric.infDist (φ y₁) (π ⁻¹' {y₂})) ^ α ≤
        L₂ * (Metric.infDist (φ y₁) (π ⁻¹' {y₂})) ^ α :=
    mul_le_mul_of_nonneg_right hL hrpow
  linarith

/-- Range characterization of intrinsically `(L, α)`-Hölder sections. -/
theorem isIntrinsicHolderSection_iff_range {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (L α : ℝ) (φ : Y → X) :
    IsIntrinsicHolderSection π L α φ ↔
      IsSection π φ ∧
        ∀ x₁ ∈ Set.range φ, ∀ x₂ ∈ Set.range φ,
          dist x₁ x₂ ≤
            L * (Metric.infDist x₁ (π ⁻¹' {π x₂})) ^ α +
              Metric.infDist x₁ (π ⁻¹' {π x₂}) := by
  constructor
  · intro hφ
    refine ⟨hφ.isSection, ?_⟩
    rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩
    simpa only [hφ.isSection.apply y₂] using hφ.dist_le y₁ y₂
  · rintro ⟨hsec, hrange⟩
    refine ⟨hsec, fun y₁ y₂ ↦ ?_⟩
    simpa only [hsec.apply y₂] using hrange (φ y₁) ⟨y₁, rfl⟩ (φ y₂) ⟨y₂, rfl⟩

/-- A map `φ : Y → X` is an *intrinsically `L`-Lipschitz section* of `π : X → Y` if it is a
section of `π` satisfying `dist (φ y₁) (φ y₂) ≤ L * Metric.infDist (φ y₁) (π ⁻¹' {y₂})` for all
`y₁, y₂ : Y`. -/
def IsIntrinsicLipschitzSection {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (L : ℝ) (φ : Y → X) : Prop :=
  IsSection π φ ∧
    ∀ y₁ y₂ : Y, dist (φ y₁) (φ y₂) ≤ L * Metric.infDist (φ y₁) (π ⁻¹' {y₂})

/-- Definitional equality for `IsIntrinsicLipschitzSection`. -/
theorem isIntrinsicLipschitzSection_def {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (L : ℝ) (φ : Y → X) :
    IsIntrinsicLipschitzSection π L φ =
      (IsSection π φ ∧
        ∀ y₁ y₂ : Y, dist (φ y₁) (φ y₂) ≤ L * Metric.infDist (φ y₁) (π ⁻¹' {y₂})) := rfl

/-- Unfolding equivalence for `IsIntrinsicLipschitzSection`. -/
@[simp, grind =]
theorem isIntrinsicLipschitzSection_iff {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (L : ℝ) (φ : Y → X) :
    IsIntrinsicLipschitzSection π L φ ↔
      IsSection π φ ∧
        ∀ y₁ y₂ : Y, dist (φ y₁) (φ y₂) ≤ L * Metric.infDist (φ y₁) (π ⁻¹' {y₂}) := Iff.rfl

/-- An intrinsically `L`-Lipschitz section is a section of `π`. -/
theorem IsIntrinsicLipschitzSection.isSection {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {L : ℝ} {φ : Y → X}
    (hφ : IsIntrinsicLipschitzSection π L φ) : IsSection π φ := hφ.1

/-- Pointwise intrinsic `L`-Lipschitz distance bound for `φ`. -/
theorem IsIntrinsicLipschitzSection.dist_le {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {L : ℝ} {φ : Y → X}
    (hφ : IsIntrinsicLipschitzSection π L φ) (y₁ y₂ : Y) :
    dist (φ y₁) (φ y₂) ≤ L * Metric.infDist (φ y₁) (π ⁻¹' {y₂}) := hφ.2 y₁ y₂

/-- Monotonicity of `IsIntrinsicLipschitzSection` in the constant `L`. -/
theorem IsIntrinsicLipschitzSection.mono_const {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {L₁ L₂ : ℝ} {φ : Y → X}
    (hL : L₁ ≤ L₂) (hφ : IsIntrinsicLipschitzSection π L₁ φ) :
    IsIntrinsicLipschitzSection π L₂ φ := by
  refine ⟨hφ.isSection, fun y₁ y₂ ↦ (hφ.dist_le y₁ y₂).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hL Metric.infDist_nonneg

/-- Every intrinsically `L`-Lipschitz section is intrinsically `(L, 1)`-Hölder. -/
theorem IsIntrinsicLipschitzSection.isIntrinsicHolderSection_one
    {X Y : Type*} [PseudoMetricSpace X] {π : X → Y} {L : ℝ} {φ : Y → X}
    (hφ : IsIntrinsicLipschitzSection π L φ) :
    IsIntrinsicHolderSection π L 1 φ := by
  refine ⟨hφ.isSection, fun y₁ y₂ ↦ ?_⟩
  rw [Real.rpow_one]
  exact (hφ.dist_le y₁ y₂).trans (le_add_of_nonneg_right Metric.infDist_nonneg)

/-- Every intrinsically `(L, 1)`-Hölder section is intrinsically `(L + 1)`-Lipschitz. -/
theorem IsIntrinsicHolderSection.isIntrinsicLipschitzSection_of_one
    {X Y : Type*} [PseudoMetricSpace X] {π : X → Y} {L : ℝ} {φ : Y → X}
    (hφ : IsIntrinsicHolderSection π L 1 φ) :
    IsIntrinsicLipschitzSection π (L + 1) φ := by
  refine ⟨hφ.isSection, fun y₁ y₂ ↦ ?_⟩
  have h := hφ.dist_le y₁ y₂
  rw [Real.rpow_one] at h
  linarith

/-- An intrinsically `(L, α)`-Hölder section of an open quotient map with `0 ≤ L` and `0 < α` is
automatically continuous. -/
theorem IsIntrinsicHolderSection.continuous
    {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    {π : X → Y} {L α : ℝ} {φ : Y → X}
    (hφ : IsIntrinsicHolderSection π L α φ) (hπ : IsOpenQuotientMap π)
    (hL : 0 ≤ L) (hα : 0 < α) :
    Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min (ε / 2) ((ε / (2 * (L + 1))) ^ α⁻¹)
  have hL1 : 0 < L + 1 := by linarith
  have hεL : 0 < ε / (2 * (L + 1)) := by positivity
  have hδ : 0 < δ := lt_min (half_pos hε) (Real.rpow_pos_of_pos hεL α⁻¹)
  have hU : π '' Metric.ball (φ y₀) δ ∈ nhds y₀ :=
    (hπ.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨φ y₀, Metric.mem_ball_self hδ, hφ.isSection.apply y₀⟩
  refine Filter.mem_of_superset hU ?_
  rintro y ⟨x, hx, rfl⟩
  have hx' : dist (φ y₀) x < δ := by simpa [Metric.mem_ball, dist_comm] using hx
  have hinf_lt : Metric.infDist (φ y₀) (π ⁻¹' {π x}) < δ :=
    (Metric.infDist_le_dist_of_mem (Set.mem_preimage.mpr rfl)).trans_lt hx'
  have hinf_nonneg : 0 ≤ Metric.infDist (φ y₀) (π ⁻¹' {π x}) := Metric.infDist_nonneg
  have hrpow :
      (Metric.infDist (φ y₀) (π ⁻¹' {π x})) ^ α ≤ ε / (2 * (L + 1)) := by
    calc
      (Metric.infDist (φ y₀) (π ⁻¹' {π x})) ^ α
          ≤ δ ^ α := Real.rpow_le_rpow hinf_nonneg hinf_lt.le hα.le
      _ ≤ ((ε / (2 * (L + 1))) ^ α⁻¹) ^ α :=
        Real.rpow_le_rpow hδ.le (min_le_right _ _) hα.le
      _ = ε / (2 * (L + 1)) := by
        rw [← Real.rpow_mul hεL.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  have hterm1 :
      L * (Metric.infDist (φ y₀) (π ⁻¹' {π x})) ^ α ≤ ε / 2 := by
    calc
      L * (Metric.infDist (φ y₀) (π ⁻¹' {π x})) ^ α
          ≤ L * (ε / (2 * (L + 1))) := mul_le_mul_of_nonneg_left hrpow hL
      _ ≤ (L + 1) * (ε / (2 * (L + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) hεL.le
      _ = ε / 2 := by field_simp [hL1.ne']
  have hterm2 : Metric.infDist (φ y₀) (π ⁻¹' {π x}) < ε / 2 :=
    hinf_lt.trans_le (min_le_left _ _)
  change dist (φ (π x)) (φ y₀) < ε
  rw [dist_comm]
  exact (hφ.dist_le y₀ (π x)).trans_lt (by linarith)

/-- An intrinsically `L`-Lipschitz section of an open quotient map with `0 ≤ L` is automatically
continuous. -/
theorem IsIntrinsicLipschitzSection.continuous
    {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    {π : X → Y} {L : ℝ} {φ : Y → X}
    (hφ : IsIntrinsicLipschitzSection π L φ) (hπ : IsOpenQuotientMap π)
    (hL : 0 ≤ L) :
    Continuous φ :=
  hφ.isIntrinsicHolderSection_one.continuous hπ hL zero_lt_one

end IntrinsicDefinitions

section BoundedEquivalence

/-- A section satisfying the single-power bound `dist (φ y₁) (φ y₂) ≤ K * infDist ^ α` is
intrinsically `(K, α)`-Hölder unconditionally. -/
theorem isIntrinsicHolderSection_of_dist_le_mul_rpow
    {X Y : Type*} [PseudoMetricSpace X] {π : X → Y} {K α : ℝ} {φ : Y → X}
    (hsec : IsSection π φ)
    (h : ∀ y₁ y₂ : Y,
      dist (φ y₁) (φ y₂) ≤ K * (Metric.infDist (φ y₁) (π ⁻¹' {y₂})) ^ α) :
    IsIntrinsicHolderSection π K α φ :=
  ⟨hsec, fun y₁ y₂ ↦ (h y₁ y₂).trans (le_add_of_nonneg_right Metric.infDist_nonneg)⟩

/-- An intrinsically `(L, α)`-Hölder section with `α ∈ (0, 1]` and bounded image satisfies a
single-power bound `dist (φ y₁) (φ y₂) ≤ K * infDist ^ α` for some `K ≥ 1`. -/
theorem exists_dist_le_mul_rpow_of_isIntrinsicHolderSection
    {X Y : Type*} [PseudoMetricSpace X] {π : X → Y} {L α : ℝ} {φ : Y → X}
    (hφ : IsIntrinsicHolderSection π L α φ) (hbd : Bornology.IsBounded (Set.range φ))
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ K ≥ (1 : ℝ), ∀ y₁ y₂ : Y,
      dist (φ y₁) (φ y₂) ≤ K * (Metric.infDist (φ y₁) (π ⁻¹' {y₂})) ^ α := by
  refine ⟨max 1 (L + (Metric.diam (Set.range φ)) ^ (1 - α)), le_max_left _ _, fun y₁ y₂ ↦ ?_⟩
  set d : ℝ := Metric.infDist (φ y₁) (π ⁻¹' {y₂})
  set D : ℝ := Metric.diam (Set.range φ)
  have hd_nonneg : 0 ≤ d := Metric.infDist_nonneg
  have hd_le_D : d ≤ D :=
    (Metric.infDist_le_dist_of_mem (hφ.isSection.mem_preimage y₂)).trans
      (Metric.dist_le_diam_of_mem hbd ⟨y₁, rfl⟩ ⟨y₂, rfl⟩)
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
  · have hle : dist (φ y₁) (φ y₂) ≤ L * d ^ α + d := hφ.dist_le y₁ y₂
    rw [← hd0, Real.zero_rpow hα.1.ne', mul_zero, add_zero] at hle
    simpa [d, ← hd0, Real.zero_rpow hα.1.ne'] using hle
  · have hpow_le : d ^ (1 - α) ≤ D ^ (1 - α) :=
      Real.rpow_le_rpow hd_pos.le hd_le_D (sub_nonneg.mpr hα.2)
    have hd_eq : d = d ^ (1 - α) * d ^ α := by
      rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
    have hK_le : L + d ^ (1 - α) ≤ max 1 (L + D ^ (1 - α)) :=
      le_trans (by linarith) (le_max_right _ _)
    calc
      dist (φ y₁) (φ y₂) ≤ L * d ^ α + d := hφ.dist_le y₁ y₂
      _ = (L + d ^ (1 - α)) * d ^ α := by rw [add_mul, ← hd_eq]
      _ ≤ max 1 (L + D ^ (1 - α)) * d ^ α :=
        mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hd_nonneg α)

/-- Equivalence between the additive intrinsic `(L, α)`-Hölder condition and the single-power
condition when `Set.range φ` is bounded and `α ∈ (0, 1]`. -/
theorem isIntrinsicHolderSection_iff_exists_rpow_of_isBounded
    {X Y : Type*} [PseudoMetricSpace X] {π : X → Y} {α : ℝ} {φ : Y → X}
    (hsec : IsSection π φ) (hbd : Bornology.IsBounded (Set.range φ))
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    (∃ L > (0 : ℝ), IsIntrinsicHolderSection π L α φ) ↔
      ∃ K ≥ (1 : ℝ), ∀ y₁ y₂ : Y,
        dist (φ y₁) (φ y₂) ≤ K * (Metric.infDist (φ y₁) (π ⁻¹' {y₂})) ^ α := by
  constructor
  · rintro ⟨L, _, hφ⟩
    exact exists_dist_le_mul_rpow_of_isIntrinsicHolderSection hφ hbd hα
  · rintro ⟨K, hK, hdist⟩
    exact ⟨K, by linarith, isIntrinsicHolderSection_of_dist_le_mul_rpow hsec hdist⟩

/-- Equivalence between the additive intrinsic `(L, α)`-Hölder condition and the single-power
condition when the total space `X` is bounded (`BoundedSpace X`). -/
theorem isIntrinsicHolderSection_iff_exists_rpow_of_boundedSpace
    {X Y : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    {π : X → Y} {α : ℝ} {φ : Y → X}
    (hsec : IsSection π φ) (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    (∃ L > (0 : ℝ), IsIntrinsicHolderSection π L α φ) ↔
      ∃ K ≥ (1 : ℝ), ∀ y₁ y₂ : Y,
        dist (φ y₁) (φ y₂) ≤ K * (Metric.infDist (φ y₁) (π ⁻¹' {y₂})) ^ α :=
  isIntrinsicHolderSection_iff_exists_rpow_of_isBounded hsec
    ((Bornology.isBounded_univ.mpr inferInstance).subset (Set.subset_univ _)) hα

/-- Equivalence between the additive intrinsic `(L, α)`-Hölder condition and the single-power
condition when `Y` is compact and `π` is an open quotient map. -/
theorem isIntrinsicHolderSection_iff_exists_rpow_of_compactSpace
    {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {α : ℝ} {φ : Y → X}
    (hsec : IsSection π φ) (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    (∃ L > (0 : ℝ), IsIntrinsicHolderSection π L α φ) ↔
      ∃ K ≥ (1 : ℝ), ∀ y₁ y₂ : Y,
        dist (φ y₁) (φ y₂) ≤ K * (Metric.infDist (φ y₁) (π ⁻¹' {y₂})) ^ α := by
  constructor
  · rintro ⟨L, hL, hφ⟩
    have hcont : Continuous φ := hφ.continuous hπ hL.le hα.1
    have hbd : Bornology.IsBounded (Set.range φ) := (isCompact_range hcont).isBounded
    exact exists_dist_le_mul_rpow_of_isIntrinsicHolderSection hφ hbd hα
  · rintro ⟨K, hK, hdist⟩
    exact ⟨K, by linarith, isIntrinsicHolderSection_of_dist_le_mul_rpow hsec hdist⟩

private noncomputable def arctanProj (x : ℝ) : Set.Ioo (0 : ℝ) 1 :=
  ⟨1 / 2 + Real.arctan x / Real.pi, by
    have h1 := Real.neg_pi_div_two_lt_arctan x
    have h2 := Real.arctan_lt_pi_div_two x
    have hpi := Real.pi_pos
    constructor
    · have hlt : -(1 / 2 : ℝ) < Real.arctan x / Real.pi := by
        rw [lt_div_iff₀ hpi]
        linarith
      linarith
    · have hlt : Real.arctan x / Real.pi < 1 / 2 := by
        rw [div_lt_iff₀ hpi]
        linarith
      linarith⟩

private noncomputable def tanSec (y : Set.Ioo (0 : ℝ) 1) : ℝ :=
  Real.tan (Real.pi * (y.1 - 1 / 2))

private lemma arctanProj_tanSec (y : Set.Ioo (0 : ℝ) 1) :
    arctanProj (tanSec y) = y := by
  ext
  have hpi := Real.pi_pos
  have hlo : -(Real.pi / 2) < Real.pi * (y.1 - 1 / 2) := by
    nlinarith [y.2.1, hpi]
  have hhi : Real.pi * (y.1 - 1 / 2) < Real.pi / 2 := by
    nlinarith [y.2.2, hpi]
  simp only [arctanProj, tanSec, Real.arctan_tan hlo hhi]
  field_simp [Real.pi_ne_zero]
  ring

private lemma tanSec_arctanProj (x : ℝ) :
    tanSec (arctanProj x) = x := by
  simp only [tanSec, arctanProj]
  have harg : Real.pi * (1 / 2 + Real.arctan x / Real.pi - 1 / 2) = Real.arctan x := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [harg, Real.tan_arctan]

private lemma continuous_arctanProj : Continuous arctanProj :=
  Continuous.subtype_mk (by fun_prop) _

private lemma continuous_tanSec : Continuous tanSec := by
  refine Real.continuousOn_tan_Ioo.comp_continuous (by fun_prop) fun y ↦ ?_
  have hpi := Real.pi_pos
  exact ⟨by nlinarith [y.2.1, hpi], by nlinarith [y.2.2, hpi]⟩

private lemma isOpenQuotientMap_arctanProj : IsOpenQuotientMap arctanProj where
  surjective y := ⟨tanSec y, arctanProj_tanSec y⟩
  continuous := continuous_arctanProj
  isOpenMap U hU := by
    have himg : arctanProj '' U = tanSec ⁻¹' U := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [Set.mem_preimage, tanSec_arctanProj] using hx
      · intro hy
        exact ⟨tanSec y, hy, arctanProj_tanSec y⟩
    rw [himg]
    exact hU.preimage continuous_tanSec

private lemma preimage_singleton_arctanProj (y : Set.Ioo (0 : ℝ) 1) :
    arctanProj ⁻¹' {y} = {tanSec y} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h
    rw [← h, tanSec_arctanProj]
  · rintro rfl
    exact arctanProj_tanSec y

/-- Even when `Y` is a bounded metric space (`BoundedSpace Y`) and `π : X → Y` is an open quotient
map, an intrinsically `(L, α)`-Hölder section `φ : Y → X` with unbounded range need not satisfy
any single-power bound `dist (φ y₁) (φ y₂) ≤ K * (Metric.infDist (φ y₁) (π ⁻¹' {y₂})) ^ α`. -/
theorem exists_counterexample_prop_bounded_target :
    ∃ (X Y : Type) (_ : MetricSpace X) (_ : MetricSpace Y) (_ : BoundedSpace Y)
      (π : X → Y) (φ : Y → X) (α L : ℝ),
      IsOpenQuotientMap π ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < L ∧
        IsIntrinsicHolderSection π L α φ ∧
        ¬ ∃ K ≥ (1 : ℝ), ∀ y₁ y₂ : Y,
          dist (φ y₁) (φ y₂) ≤ K * (Metric.infDist (φ y₁) (π ⁻¹' {y₂})) ^ α := by
  have hbY : BoundedSpace (Set.Ioo (0 : ℝ) 1) :=
    (Metric.isBounded_Ioo (0 : ℝ) 1).boundedSpace_val
  refine ⟨ℝ, Set.Ioo (0 : ℝ) 1, inferInstance, inferInstance, hbY,
    arctanProj, tanSec, 1 / 2, 1, isOpenQuotientMap_arctanProj,
    ⟨by norm_num, by norm_num⟩, zero_lt_one, ?_, ?_⟩
  · refine ⟨arctanProj_tanSec, fun y₁ y₂ ↦ ?_⟩
    rw [preimage_singleton_arctanProj, Metric.infDist_singleton]
    have hnonneg :
        0 ≤ 1 * (dist (tanSec y₁) (tanSec y₂)) ^ (1 / 2 : ℝ) :=
      mul_nonneg zero_le_one (Real.rpow_nonneg dist_nonneg _)
    linarith
  · rintro ⟨K, hK1, hK⟩
    have hle := hK (arctanProj 0) (arctanProj (K ^ 2 + 1))
    rw [preimage_singleton_arctanProj, Metric.infDist_singleton,
      tanSec_arctanProj, tanSec_arctanProj] at hle
    have hdist : dist (0 : ℝ) (K ^ 2 + 1) = K ^ 2 + 1 := by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]
    rw [hdist] at hle
    set d : ℝ := K ^ 2 + 1
    have hd_pos : 0 < d := by positivity
    have hhalf_pos : 0 < d ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hd_pos _
    have hd_split : d = d ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hd_pos]
      norm_num
    have hhalf_le : d ^ (1 / 2 : ℝ) ≤ K := by
      apply le_of_mul_le_mul_right _ hhalf_pos
      simpa only [← hd_split] using hle
    have hsq : (d ^ (1 / 2 : ℝ)) ^ 2 ≤ K ^ 2 :=
      pow_le_pow_left₀ hhalf_pos.le hhalf_le 2
    have hsq_eq : (d ^ (1 / 2 : ℝ)) ^ 2 = d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
      norm_num
    rw [hsq_eq] at hsq
    dsimp [d] at hsq
    linarith

end BoundedEquivalence

section IntrinsicCones

/-- The intrinsic `(L, α)`-cone at `x : X` with respect to `π : X → Y`. -/
def intrinsicCone {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (L α : ℝ) (x : X) : Set X :=
  {x' : X |
    L * (Metric.infDist x' (π ⁻¹' {π x})) ^ α +
      Metric.infDist x' (π ⁻¹' {π x}) < dist x' x}

/-- Membership characterization for `intrinsicCone`. -/
@[simp, grind =]
theorem mem_intrinsicCone_iff {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (L α : ℝ) (x x' : X) :
    x' ∈ intrinsicCone π L α x ↔
      L * (Metric.infDist x' (π ⁻¹' {π x})) ^ α +
        Metric.infDist x' (π ⁻¹' {π x}) < dist x' x := by rfl

/-- A section `φ` of `π` is intrinsically `(L, α)`-Hölder iff its range is disjoint from
`intrinsicCone π L α x` for every `x ∈ Set.range φ`. -/
theorem isIntrinsicHolderSection_iff_disjoint_intrinsicCone
    {X Y : Type*} [PseudoMetricSpace X] {π : X → Y} {L α : ℝ} {φ : Y → X}
    (hsec : IsSection π φ) :
    IsIntrinsicHolderSection π L α φ ↔
      ∀ x ∈ Set.range φ, Disjoint (Set.range φ) (intrinsicCone π L α x) := by
  rw [isIntrinsicHolderSection_iff_range]
  constructor
  · rintro ⟨_, hrange⟩ x hx
    rw [Set.disjoint_left]
    intro x' hx' hcone
    rw [mem_intrinsicCone_iff] at hcone
    exact hcone.not_ge (hrange x' hx' x hx)
  · intro hdisj
    refine ⟨hsec, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    have hnot : x₁ ∉ intrinsicCone π L α x₂ :=
      Set.disjoint_left.mp (hdisj x₂ hx₂) hx₁
    rwa [mem_intrinsicCone_iff, not_lt] at hnot

end IntrinsicCones

section RelativeHolder

/-- The relative intrinsic `(L, α)`-cone at `xHat : X` with respect to a reference map
`ψ : Y → X` and `π : X → Y`. -/
def relativeIntrinsicCone {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (ψ : Y → X) (L α : ℝ) (xHat : X) : Set X :=
  {x : X |
    L * (dist xHat (ψ (π x))) ^ α + dist xHat (ψ (π x)) < dist x (ψ (π x))}

/-- Membership characterization for `relativeIntrinsicCone`. -/
@[simp, grind =]
theorem mem_relativeIntrinsicCone_iff {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (ψ : Y → X) (L α : ℝ) (xHat x : X) :
    x ∈ relativeIntrinsicCone π ψ L α xHat ↔
      L * (dist xHat (ψ (π x))) ^ α + dist xHat (ψ (π x)) <
        dist x (ψ (π x)) := by rfl

/-- A map `φ : Y → X` is *intrinsically `(L, α)`-Hölder with respect to `ψ` at `xHat`* if `φ`
is a section of `π`, `xHat ∈ Set.range ψ ∩ Set.range φ`, and `Set.range φ` is disjoint from
`relativeIntrinsicCone π ψ L α xHat`. -/
def IsIntrinsicHolderWrt {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (ψ : Y → X) (L α : ℝ) (xHat : X) (φ : Y → X) : Prop :=
  IsSection π φ ∧ xHat ∈ Set.range ψ ∩ Set.range φ ∧
    Disjoint (Set.range φ) (relativeIntrinsicCone π ψ L α xHat)

/-- Definitional equality for `IsIntrinsicHolderWrt`. -/
theorem isIntrinsicHolderWrt_def {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (ψ : Y → X) (L α : ℝ) (xHat : X) (φ : Y → X) :
    IsIntrinsicHolderWrt π ψ L α xHat φ =
      (IsSection π φ ∧ xHat ∈ Set.range ψ ∩ Set.range φ ∧
        Disjoint (Set.range φ) (relativeIntrinsicCone π ψ L α xHat)) := by rfl

/-- Unfolding equivalence for `IsIntrinsicHolderWrt`. -/
@[simp, grind =]
theorem isIntrinsicHolderWrt_iff {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (ψ : Y → X) (L α : ℝ) (xHat : X) (φ : Y → X) :
    IsIntrinsicHolderWrt π ψ L α xHat φ ↔
      IsSection π φ ∧ xHat ∈ Set.range ψ ∩ Set.range φ ∧
        Disjoint (Set.range φ) (relativeIntrinsicCone π ψ L α xHat) := by rfl

/-- An intrinsically `(L, α)`-Hölder map with respect to `ψ` at `xHat` is a section of `π`. -/
theorem IsIntrinsicHolderWrt.isSection {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {ψ : Y → X} {L α : ℝ} {xHat : X} {φ : Y → X}
    (hφ : IsIntrinsicHolderWrt π ψ L α xHat φ) : IsSection π φ := hφ.1

/-- The basepoint `xHat` lies in `Set.range ψ`. -/
theorem IsIntrinsicHolderWrt.mem_range_left {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {ψ : Y → X} {L α : ℝ} {xHat : X} {φ : Y → X}
    (hφ : IsIntrinsicHolderWrt π ψ L α xHat φ) : xHat ∈ Set.range ψ := hφ.2.1.1

/-- The basepoint `xHat` lies in `Set.range φ`. -/
theorem IsIntrinsicHolderWrt.mem_range_right {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {ψ : Y → X} {L α : ℝ} {xHat : X} {φ : Y → X}
    (hφ : IsIntrinsicHolderWrt π ψ L α xHat φ) : xHat ∈ Set.range φ := hφ.2.1.2

/-- Range inequality characterizing points of `Set.range φ` when `φ` is intrinsically
`(L, α)`-Hölder with respect to `ψ` at `xHat`. -/
theorem IsIntrinsicHolderWrt.dist_le_of_mem_range {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {ψ : Y → X} {L α : ℝ} {xHat : X} {φ : Y → X}
    (hφ : IsIntrinsicHolderWrt π ψ L α xHat φ) {x : X} (hx : x ∈ Set.range φ) :
    dist x (ψ (π x)) ≤
      L * (dist xHat (ψ (π x))) ^ α + dist xHat (ψ (π x)) := by
  have hnot : x ∉ relativeIntrinsicCone π ψ L α xHat :=
    Set.disjoint_left.mp hφ.2.2 hx
  rwa [mem_relativeIntrinsicCone_iff, not_lt] at hnot

/-- Parametrized characterization of `IsIntrinsicHolderWrt` when `ψ` is a section of `π`. -/
theorem isIntrinsicHolderWrt_iff_exists_eq {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {ψ : Y → X} {L α : ℝ} {xHat : X} {φ : Y → X}
    (hψ : IsSection π ψ) :
    IsIntrinsicHolderWrt π ψ L α xHat φ ↔
      IsSection π φ ∧ ∃ yHat : Y, xHat = φ yHat ∧ xHat = ψ yHat ∧
        ∀ y : Y, dist (φ y) (ψ y) ≤
          L * (dist (ψ yHat) (ψ y)) ^ α + dist (ψ yHat) (ψ y) := by
  constructor
  · intro hφ
    refine ⟨hφ.isSection, ?_⟩
    obtain ⟨y₁, hy₁⟩ := hφ.mem_range_left
    obtain ⟨y₂, hy₂⟩ := hφ.mem_range_right
    have hy_eq : y₁ = y₂ := by
      calc
        y₁ = π (ψ y₁) := (hψ.apply y₁).symm
        _ = π xHat := by rw [hy₁]
        _ = π (φ y₂) := by rw [hy₂]
        _ = y₂ := hφ.isSection.apply y₂
    refine ⟨y₁, hy_eq ▸ hy₂.symm, hy₁.symm, fun y ↦ ?_⟩
    have hle := hφ.dist_le_of_mem_range (Set.mem_range_self y)
    simpa only [hφ.isSection.apply y, ← hy₁] using hle
  · rintro ⟨hsec, yHat, hφy, hψy, hdist⟩
    refine ⟨hsec, ⟨⟨yHat, hψy.symm⟩, ⟨yHat, hφy.symm⟩⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ hcone
    rw [mem_relativeIntrinsicCone_iff] at hcone
    have hle := hdist y
    rw [← hψy] at hle
    rw [hsec.apply y] at hcone
    exact hcone.not_ge hle

/-- Monotonicity of `IsIntrinsicHolderWrt` in the constant `L`. -/
theorem IsIntrinsicHolderWrt.mono_const {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {ψ : Y → X} {L₁ L₂ α : ℝ} {xHat : X} {φ : Y → X}
    (hL : L₁ ≤ L₂) (hφ : IsIntrinsicHolderWrt π ψ L₁ α xHat φ) :
    IsIntrinsicHolderWrt π ψ L₂ α xHat φ := by
  refine ⟨hφ.isSection, ⟨hφ.mem_range_left, hφ.mem_range_right⟩, ?_⟩
  rw [Set.disjoint_left]
  intro x hx hcone
  rw [mem_relativeIntrinsicCone_iff] at hcone
  have hle := hφ.dist_le_of_mem_range hx
  have hrpow : 0 ≤ (dist xHat (ψ (π x))) ^ α := Real.rpow_nonneg dist_nonneg α
  have hmul :
      L₁ * (dist xHat (ψ (π x))) ^ α ≤ L₂ * (dist xHat (ψ (π x))) ^ α :=
    mul_le_mul_of_nonneg_right hL hrpow
  exact hcone.not_ge (hle.trans (by linarith))

end RelativeHolder

end Papers.arxiv_2301_01735
