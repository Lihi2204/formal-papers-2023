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

public import Papers.arxiv_2301_01735.IntrinsicHolder
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Relative Intrinsic Hölder Cones and Vertical Subspaces

This module formalizes Proposition 2.5, Definition 2.6, and Theorem 2.7 of Daniela Di Donato,
*Normed spaces using intrinsically Lipschitz sections and Extension Theorem for the intrinsically
H\"older sections* (`arXiv:2301.01735v1`, `Normed.tex` lines 326–406), verified under standard
Lean axioms, together with counterexamples and repaired positive formulations for the statement
discrepancies in those results.

## Main declarations

* `isIntrinsicHolderSection_of_forall_isIntrinsicHolderWrt`,
  `forall_isIntrinsicHolderWrt_of_isIntrinsicHolderSection`,
  `isIntrinsicHolderSection_iff_forall_isIntrinsicHolderWrt` (and `BoundedSpace` /
  `CompactSpace` variants): repaired equivalence and exponent-product bounds linking global
  and relative intrinsic Hölder sections.
* `exists_counterexample_prop_link_exponent_mismatch` and
  `exists_counterexample_prop_link_exponent_product`: Erratum #2 counterexamples for independent
  exponents `α, β, γ ∈ (0, 1)` in Proposition 2.5.
* `intrinsicHolderSet`, `scaledIntrinsicHolderSet`, `intrinsicHolderConeSet`: relative Hölder
  set `H_{ψ, xHat, α}`, rescaled slices for `r⁻¹ • π`, and pointed positive-ray union.
* `exists_counterexample_unscaled_pi_empty`, `exists_counterexample_cone_not_neg_closed`,
  `exists_counterexample_cone_not_complex_smul_closed`,
  `exists_counterexample_signed_union_not_add_closed`: Erratum #3 counterexamples for Theorem 2.7.
* `intrinsicHolderCone`, `verticalRelativeHolderSubmodule`: repaired `ConvexCone ℝ (Y → X)`
  and `𝕜`-linear (`[RCLike 𝕜]`, covering `ℝ` and `ℂ`) vertical `Submodule 𝕜 (Y → X)`, plus
  non-vacuity witness `exists_nondegenerate_intrinsicHolderCone_and_verticalSubmodule`.

## Source correspondence

* Proposition 2.5 (`\label{linkintrinsicocneelip}`, `Normed.tex` lines 326–334):
  `isIntrinsicHolderSection_of_forall_isIntrinsicHolderWrt`,
  `isIntrinsicHolderSection_of_forall_isIntrinsicHolderWrt_of_boundedSpace`,
  `isIntrinsicHolderSection_of_forall_isIntrinsicHolderWrt_of_compactSpace`,
  `isIntrinsicHolderSection_of_forall_isIntrinsicHolderWrt_one`,
  `forall_isIntrinsicHolderWrt_of_isIntrinsicHolderSection`,
  `isIntrinsicHolderSection_iff_forall_isIntrinsicHolderWrt`,
  `isIntrinsicHolderSection_iff_forall_isIntrinsicHolderWrt_of_boundedSpace`,
  `isIntrinsicHolderSection_iff_forall_isIntrinsicHolderWrt_of_compactSpace`,
  `exists_counterexample_prop_link_exponent_mismatch`, and
  `exists_counterexample_prop_link_exponent_product`.
* Definition 2.6 (`\label{defwrtpsinew.9apr.23}`, `Normed.tex` lines 340–347):
  `intrinsicHolderSet`, `intrinsicHolderSet_def`, and `mem_intrinsicHolderSet_iff`.
* Theorem 2.7 (`\label{theorem24}`, `Normed.tex` lines 380–383):
  `scaledIntrinsicHolderSet`, `intrinsicHolderConeSet`, `intrinsicHolderCone`,
  `verticalRelativeHolderSubmodule`,
  `add_mem_intrinsicHolderSet_of_mem_verticalRelativeHolderSubmodule`,
  `sub_mem_verticalRelativeHolderSubmodule_of_mem_intrinsicHolderSet`,
  `mem_intrinsicHolderSet_one_iff_sub_mem_verticalRelativeHolderSubmodule`,
  `exists_counterexample_unscaled_pi_empty`,
  `exists_counterexample_cone_not_neg_closed`,
  `exists_counterexample_cone_not_complex_smul_closed`,
  `exists_counterexample_signed_union_not_add_closed`, and
  `exists_nondegenerate_intrinsicHolderCone_and_verticalSubmodule`.

## Statement adjustments

* **Proposition 3**: Claims equivalence for independent `α, β, γ ∈ (0, 1)`. Both
  directions fail when `γ ≠ α * β` (`exists_counterexample_prop_link_exponent_mismatch`,
  `exists_counterexample_prop_link_exponent_product`). Forward implication yields `α * β`,
  converse requires `β ≤ γ` and uniformly bounded `ψ x` ranges, and `α = 1, β = γ` equivalence
  holds under `BoundedSpace X` or `CompactSpace Y` with `IsOpenQuotientMap π`.
* **Theorem 2.1**: Claims `⋃_{λ ∈ ℝ⁺} H_{λ ψ, λ xHat, α} ∪ {0}` is an `ℝ`- or
  `ℂ`-vector space. Unscaled `π` leaves `λ ≠ 1` slices empty; rescaling `π` to `λ⁻¹ • π` yields
  only a `ConvexCone ℝ` (not closed under `-1 • ·` or `Complex.I • ·`, and the `r ≠ 0` union is
  not additively closed). Subtracting `ψ` yields the `𝕜`-vector space
  `verticalRelativeHolderSubmodule`.
-/

public section

namespace Papers.arxiv_2301_01735

section RelativeHolderEquivalence

private lemma rpow_split_le {d D : ℝ} (p q : ℝ) (hd : 0 < d) (hdD : d ≤ D) (hp : 0 ≤ p) :
    d ^ (p + q) ≤ D ^ p * d ^ q := by
  rw [Real.rpow_add hd]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.le hdD hp)
    (Real.rpow_nonneg hd.le _)

/-- If `φ` is a section with bounded image that is intrinsically `(L₁, β)`-Hölder at every
`x ∈ Set.range φ` with respect to an intrinsically `(L, α)`-Hölder section `ψ x`, then `φ` is
intrinsically `(L₂, α * β)`-Hölder for some `L₂ > 0`. -/
theorem isIntrinsicHolderSection_of_forall_isIntrinsicHolderWrt
    {X Y : Type*} [PseudoMetricSpace X] {π : X → Y} {α β L L₁ : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hL : 0 ≤ L) (hL₁ : 0 < L₁) {ψ : X → Y → X} {φ : Y → X}
    (hsec : IsSection π φ) (hbd : Bornology.IsBounded (Set.range φ))
    (hψ : ∀ x ∈ Set.range φ, IsIntrinsicHolderSection π L α (ψ x))
    (hφ : ∀ x ∈ Set.range φ, IsIntrinsicHolderWrt π (ψ x) L₁ β x φ) :
    ∃ L₂ > (0 : ℝ), IsIntrinsicHolderSection π L₂ (α * β) φ := by
  set D : ℝ := Metric.diam (Set.range φ)
  set A : ℝ := L + D ^ (1 - α)
  set L₂ : ℝ := max 1 (L₁ * A ^ β + 2 * A * D ^ (α * (1 - β)))
  have hA : 0 ≤ A := add_nonneg hL (Real.rpow_nonneg Metric.diam_nonneg _)
  have hL₂ : 0 < L₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨L₂, hL₂, ?_⟩
  rw [isIntrinsicHolderSection_iff]
  refine ⟨hsec, fun y₁ y₂ ↦ ?_⟩
  have hψ₁ := hψ (φ y₁) ⟨y₁, rfl⟩
  obtain ⟨_, yHat, hφy, hψy, hbound⟩ :=
    (isIntrinsicHolderWrt_iff_exists_eq hψ₁.isSection).mp (hφ (φ y₁) ⟨y₁, rfl⟩)
  obtain rfl : y₁ = yHat := hsec.injective hφy
  set d : ℝ := Metric.infDist (φ y₁) (π ⁻¹' {y₂})
  set s : ℝ := dist (φ y₁) (ψ (φ y₁) y₂)
  have hd_le_D : d ≤ D := (Metric.infDist_le_dist_of_mem (hsec.mem_preimage y₂)).trans
    (Metric.dist_le_diam_of_mem hbd ⟨y₁, rfl⟩ ⟨y₂, rfl⟩)
  have hs_le : s ≤ L * d ^ α + d := by simpa only [s, d, ← hψy] using hψ₁.dist_le y₁ y₂
  have htri : dist (φ y₁) (φ y₂) ≤ L₁ * s ^ β + 2 * s := by
    have h1 : dist (φ y₁) (φ y₂) ≤ s + dist (φ y₂) (ψ (φ y₁) y₂) := by
      simpa only [dist_comm (φ y₂)] using dist_triangle (φ y₁) (ψ (φ y₁) y₂) (φ y₂)
    have h2 : dist (φ y₂) (ψ (φ y₁) y₂) ≤ L₁ * s ^ β + s := by
      simpa only [s, ← hψy, dist_comm (φ y₁)] using hbound y₂
    linarith
  rcases eq_or_lt_of_le (Metric.infDist_nonneg : 0 ≤ d) with hd0 | hd_pos
  · have hd0' : d = 0 := hd0.symm
    rw [hd0', Real.zero_rpow hα.1.ne', mul_zero, add_zero] at hs_le
    have hs0 : s = 0 := le_antisymm hs_le dist_nonneg
    rw [hs0, Real.zero_rpow hβ.1.ne', mul_zero, mul_zero, add_zero] at htri
    linarith [mul_nonneg hL₂.le (Real.rpow_nonneg (Metric.infDist_nonneg : 0 ≤ d) (α * β)),
      (Metric.infDist_nonneg : 0 ≤ d)]
  · have hd_pow : d ≤ D ^ (1 - α) * d ^ α := by
      simpa [sub_add_cancel, Real.rpow_one] using
        rpow_split_le (1 - α) α hd_pos hd_le_D (sub_nonneg.mpr hα.2)
    have hs_le_A : s ≤ A * d ^ α := by
      calc s ≤ L * d ^ α + d := hs_le
        _ ≤ L * d ^ α + D ^ (1 - α) * d ^ α := by linarith
        _ = A * d ^ α := by ring
    have hs_pow : s ^ β ≤ A ^ β * d ^ (α * β) := by
      have h1 := Real.rpow_le_rpow dist_nonneg hs_le_A hβ.1.le
      rwa [Real.mul_rpow hA (Real.rpow_nonneg hd_pos.le _), ← Real.rpow_mul hd_pos.le] at h1
    have hdα_le : d ^ α ≤ D ^ (α * (1 - β)) * d ^ (α * β) := by
      simpa [show α * (1 - β) + α * β = α by ring] using
        rpow_split_le (α * (1 - β)) (α * β) hd_pos hd_le_D
          (mul_nonneg hα.1.le (sub_nonneg.mpr hβ.2))
    have hmul1 : L₁ * s ^ β ≤ L₁ * A ^ β * d ^ (α * β) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hs_pow hL₁.le
    have hmul2 : s ≤ A * D ^ (α * (1 - β)) * d ^ (α * β) := by
      simpa [mul_assoc] using hs_le_A.trans (mul_le_mul_of_nonneg_left hdα_le hA)
    have hfinal : (L₁ * A ^ β + 2 * A * D ^ (α * (1 - β))) * d ^ (α * β) ≤ L₂ * d ^ (α * β) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd_pos.le _)
    linarith [htri, hmul1, hmul2, hfinal]

/-- Variant of `isIntrinsicHolderSection_of_forall_isIntrinsicHolderWrt` when `X` is bounded. -/
theorem isIntrinsicHolderSection_of_forall_isIntrinsicHolderWrt_of_boundedSpace
    {X Y : Type*} [PseudoMetricSpace X] [BoundedSpace X] {π : X → Y} {α β L L₁ : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hL : 0 ≤ L) (hL₁ : 0 < L₁) {ψ : X → Y → X} {φ : Y → X}
    (hsec : IsSection π φ)
    (hψ : ∀ x ∈ Set.range φ, IsIntrinsicHolderSection π L α (ψ x))
    (hφ : ∀ x ∈ Set.range φ, IsIntrinsicHolderWrt π (ψ x) L₁ β x φ) :
    ∃ L₂ > (0 : ℝ), IsIntrinsicHolderSection π L₂ (α * β) φ :=
  isIntrinsicHolderSection_of_forall_isIntrinsicHolderWrt hα hβ hL hL₁ hsec
    ((Bornology.isBounded_univ.mpr inferInstance).subset (Set.subset_univ _)) hψ hφ

/-- Variant of `isIntrinsicHolderSection_of_forall_isIntrinsicHolderWrt` when `Y` is compact
and `π` is an open quotient map. -/
theorem isIntrinsicHolderSection_of_forall_isIntrinsicHolderWrt_of_compactSpace
    {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {α β L L₁ : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hL : 0 ≤ L) (hL₁ : 0 < L₁) {ψ : X → Y → X} {φ : Y → X}
    (hsec : IsSection π φ)
    (hψ : ∀ x ∈ Set.range φ, IsIntrinsicHolderSection π L α (ψ x))
    (hφ : ∀ x ∈ Set.range φ, IsIntrinsicHolderWrt π (ψ x) L₁ β x φ) :
    ∃ L₂ > (0 : ℝ), IsIntrinsicHolderSection π L₂ (α * β) φ := by
  have hbd : Bornology.IsBounded (Set.range φ) := by
    by_cases hY : Nonempty Y
    · obtain ⟨y₀⟩ := hY
      have hψ₀ := hψ (φ y₀) ⟨y₀, rfl⟩
      obtain ⟨_, yHat, hφy, hψy, hbound⟩ :=
        (isIntrinsicHolderWrt_iff_exists_eq hψ₀.isSection).mp (hφ (φ y₀) ⟨y₀, rfl⟩)
      obtain rfl : y₀ = yHat := hsec.injective hφy
      have hψ_bd := (isCompact_range (hψ₀.continuous hπ hL hα.1)).isBounded
      set R : ℝ := Metric.diam (Set.range (ψ (φ y₀)))
      refine (Metric.isBounded_iff_subset_closedBall (φ y₀)).mpr ⟨L₁ * R ^ β + 2 * R, ?_⟩
      rintro _ ⟨y, rfl⟩
      rw [Metric.mem_closedBall, dist_comm]
      have hd_le : dist (φ y₀) (ψ (φ y₀) y) ≤ R := by
        simpa only [← hψy] using Metric.dist_le_diam_of_mem hψ_bd ⟨y₀, rfl⟩ ⟨y, rfl⟩
      have hpow := Real.rpow_le_rpow dist_nonneg hd_le hβ.1.le
      have htri : dist (φ y₀) (φ y) ≤ dist (φ y₀) (ψ (φ y₀) y) + dist (φ y) (ψ (φ y₀) y) := by
        simpa only [dist_comm (φ y)] using dist_triangle (φ y₀) (ψ (φ y₀) y) (φ y)
      have hb : dist (φ y) (ψ (φ y₀) y) ≤
          L₁ * (dist (φ y₀) (ψ (φ y₀) y)) ^ β + dist (φ y₀) (ψ (φ y₀) y) := by
        simpa only [← hψy] using hbound y
      nlinarith [mul_le_mul_of_nonneg_left hpow hL₁.le]
    · rw [not_nonempty_iff] at hY; rw [Set.range_eq_empty]; exact Bornology.isBounded_empty
  exact isIntrinsicHolderSection_of_forall_isIntrinsicHolderWrt
    hα hβ hL hL₁ hsec hbd hψ hφ

/-- Specialization of `isIntrinsicHolderSection_of_forall_isIntrinsicHolderWrt` to `α = 1`
and `β = γ`. -/
theorem isIntrinsicHolderSection_of_forall_isIntrinsicHolderWrt_one
    {X Y : Type*} [PseudoMetricSpace X] {π : X → Y} {γ L L₁ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hL : 0 ≤ L) (hL₁ : 0 < L₁)
    {ψ : X → Y → X} {φ : Y → X}
    (hsec : IsSection π φ) (hbd : Bornology.IsBounded (Set.range φ))
    (hψ : ∀ x ∈ Set.range φ, IsIntrinsicHolderSection π L 1 (ψ x))
    (hφ : ∀ x ∈ Set.range φ, IsIntrinsicHolderWrt π (ψ x) L₁ γ x φ) :
    ∃ L₂ > (0 : ℝ), IsIntrinsicHolderSection π L₂ γ φ := by
  simpa only [one_mul] using isIntrinsicHolderSection_of_forall_isIntrinsicHolderWrt
    ⟨zero_lt_one, le_rfl⟩ hγ hL hL₁ hsec hbd hψ hφ

/-- An intrinsically `(L₂, γ)`-Hölder section `φ` is intrinsically `(L₁, β)`-Hölder with respect
to `ψ x` for every `x ∈ Set.range φ` whenever `β ∈ (0, 1]`, `β ≤ γ`, and the reference sections
`ψ x` have uniformly bounded diameters. -/
theorem forall_isIntrinsicHolderWrt_of_isIntrinsicHolderSection
    {X Y : Type*} [PseudoMetricSpace X] {π : X → Y} {L₂ β γ D : ℝ}
    {ψ : X → Y → X} {φ : Y → X}
    (hφ : IsIntrinsicHolderSection π L₂ γ φ) (hL₂ : 0 ≤ L₂)
    (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (hβγ : β ≤ γ)
    (hψ : ∀ x ∈ Set.range φ,
      IsSection π (ψ x) ∧ x ∈ Set.range (ψ x) ∧
        Bornology.IsBounded (Set.range (ψ x)) ∧ Metric.diam (Set.range (ψ x)) ≤ D) :
    ∃ L₁ > (0 : ℝ), ∀ x ∈ Set.range φ, IsIntrinsicHolderWrt π (ψ x) L₁ β x φ := by
  set L₁ : ℝ := max 1 (L₂ * D ^ (γ - β) + D ^ (1 - β))
  refine ⟨L₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  rintro _ ⟨yHat, rfl⟩
  obtain ⟨hψ_sec, ⟨y', hy'⟩, hψ_bd, hψ_diam⟩ := hψ (φ yHat) ⟨yHat, rfl⟩
  have hy_eq : y' = yHat := by
    calc y' = π (ψ (φ yHat) y') := (hψ_sec.apply y').symm
      _ = π (φ yHat) := by rw [hy']
      _ = yHat := hφ.isSection.apply yHat
  have hψy : ψ (φ yHat) yHat = φ yHat := hy_eq ▸ hy'
  rw [isIntrinsicHolderWrt_iff_exists_eq hψ_sec]
  refine ⟨hφ.isSection, yHat, rfl, hψy.symm, fun y ↦ ?_⟩
  set d : ℝ := dist (ψ (φ yHat) yHat) (ψ (φ yHat) y)
  have hd_le_D : d ≤ D := (Metric.dist_le_diam_of_mem hψ_bd ⟨yHat, rfl⟩ ⟨y, rfl⟩).trans hψ_diam
  have hγ_pos : 0 < γ := lt_of_lt_of_le hβ.1 hβγ
  have hinf_le : Metric.infDist (φ yHat) (π ⁻¹' {y}) ≤ d := by
    simpa only [d, hψy] using Metric.infDist_le_dist_of_mem (hψ_sec.mem_preimage y)
  have hinf_pow := Real.rpow_le_rpow Metric.infDist_nonneg hinf_le hγ_pos.le
  have hφ_dist : dist (φ yHat) (φ y) ≤ L₂ * d ^ γ + d :=
    (hφ.dist_le yHat y).trans (by linarith [mul_le_mul_of_nonneg_left hinf_pow hL₂])
  have htri : dist (φ y) (ψ (φ yHat) y) ≤ L₂ * d ^ γ + d + d := by
    have h1 := dist_triangle (φ y) (φ yHat) (ψ (φ yHat) y)
    rw [dist_comm (φ y) (φ yHat)] at h1
    have h2 : dist (φ yHat) (ψ (φ yHat) y) = d := by simp [d, hψy]
    linarith
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ d) with hd0 | hd_pos
  · have hd0' : d = 0 := hd0.symm
    rw [hd0', Real.zero_rpow hγ_pos.ne', mul_zero, add_zero, add_zero] at htri
    rw [hd0', Real.zero_rpow hβ.1.ne', mul_zero, add_zero]; exact htri
  · have hdγ_le : d ^ γ ≤ D ^ (γ - β) * d ^ β := by
      simpa [sub_add_cancel] using rpow_split_le (γ - β) β hd_pos hd_le_D (sub_nonneg.mpr hβγ)
    have hd_pow : d ≤ D ^ (1 - β) * d ^ β := by
      simpa [sub_add_cancel, Real.rpow_one] using
        rpow_split_le (1 - β) β hd_pos hd_le_D (sub_nonneg.mpr hβ.2)
    have hfinal : (L₂ * D ^ (γ - β) + D ^ (1 - β)) * d ^ β ≤ L₁ * d ^ β :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd_pos.le _)
    nlinarith [mul_le_mul_of_nonneg_left hdγ_le hL₂]

/-- For `γ ∈ (0, 1]`, bounded `Set.range φ`, and uniformly bounded `Set.range (ψ x)` of
intrinsically `(L, 1)`-Hölder sections passing through `x`, pointwise relative `(L₁, γ)`-Hölder
regularity is equivalent to global intrinsic `(L₂, γ)`-Hölder regularity. -/
theorem isIntrinsicHolderSection_iff_forall_isIntrinsicHolderWrt
    {X Y : Type*} [PseudoMetricSpace X] {π : X → Y} {γ L D : ℝ}
    {ψ : X → Y → X} {φ : Y → X}
    (hsec : IsSection π φ) (hbd : Bornology.IsBounded (Set.range φ))
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hL : 0 ≤ L)
    (hψ : ∀ x ∈ Set.range φ,
      IsIntrinsicHolderSection π L 1 (ψ x) ∧ x ∈ Set.range (ψ x) ∧
        Bornology.IsBounded (Set.range (ψ x)) ∧ Metric.diam (Set.range (ψ x)) ≤ D) :
    (∃ L₁ > (0 : ℝ), ∀ x ∈ Set.range φ, IsIntrinsicHolderWrt π (ψ x) L₁ γ x φ) ↔
      ∃ L₂ > (0 : ℝ), IsIntrinsicHolderSection π L₂ γ φ :=
  ⟨fun ⟨_, hL₁, hφ⟩ ↦ isIntrinsicHolderSection_of_forall_isIntrinsicHolderWrt_one
    hγ hL hL₁ hsec hbd (fun x hx ↦ (hψ x hx).1) hφ,
   fun ⟨_, hL₂, hφ⟩ ↦ forall_isIntrinsicHolderWrt_of_isIntrinsicHolderSection
    hφ hL₂.le hγ le_rfl (fun x hx ↦ ⟨(hψ x hx).1.isSection, (hψ x hx).2⟩)⟩

/-- Equivalence between pointwise relative `(L₁, γ)`-Hölder regularity with respect to
intrinsically `(L, 1)`-Hölder sections and global intrinsic `(L₂, γ)`-Hölder regularity when `X`
is a bounded pseudometric space. -/
theorem isIntrinsicHolderSection_iff_forall_isIntrinsicHolderWrt_of_boundedSpace
    {X Y : Type*} [PseudoMetricSpace X] [BoundedSpace X] {π : X → Y} {γ L : ℝ}
    {ψ : X → Y → X} {φ : Y → X}
    (hsec : IsSection π φ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hL : 0 ≤ L)
    (hψ : ∀ x ∈ Set.range φ,
      IsIntrinsicHolderSection π L 1 (ψ x) ∧ x ∈ Set.range (ψ x)) :
    (∃ L₁ > (0 : ℝ), ∀ x ∈ Set.range φ, IsIntrinsicHolderWrt π (ψ x) L₁ γ x φ) ↔
      ∃ L₂ > (0 : ℝ), IsIntrinsicHolderSection π L₂ γ φ := by
  have huniv : Bornology.IsBounded (Set.univ : Set X) :=
    Bornology.isBounded_univ.mpr inferInstance
  refine isIntrinsicHolderSection_iff_forall_isIntrinsicHolderWrt
    (D := Metric.diam (Set.univ : Set X)) hsec (huniv.subset (Set.subset_univ _)) hγ hL
    fun x hx ↦ ⟨(hψ x hx).1, (hψ x hx).2, huniv.subset (Set.subset_univ _),
      Metric.diam_mono (Set.subset_univ _) huniv⟩

/-- Equivalence between pointwise relative `(L₁, γ)`-Hölder regularity with respect to
intrinsically `(L, 1)`-Hölder sections and global intrinsic `(L₂, γ)`-Hölder regularity when `Y`
is compact and `π` is an open quotient map. -/
theorem isIntrinsicHolderSection_iff_forall_isIntrinsicHolderWrt_of_compactSpace
    {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {γ L : ℝ}
    {ψ : X → Y → X} {φ : Y → X}
    (hsec : IsSection π φ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hL : 0 ≤ L)
    (hψ : ∀ x ∈ Set.range φ,
      IsIntrinsicHolderSection π L 1 (ψ x) ∧ x ∈ Set.range (ψ x)) :
    (∃ L₁ > (0 : ℝ), ∀ x ∈ Set.range φ, IsIntrinsicHolderWrt π (ψ x) L₁ γ x φ) ↔
      ∃ L₂ > (0 : ℝ), IsIntrinsicHolderSection π L₂ γ φ := by
  constructor
  · rintro ⟨_, hL₁, hφ⟩
    simpa only [one_mul] using
      isIntrinsicHolderSection_of_forall_isIntrinsicHolderWrt_of_compactSpace hπ
        ⟨zero_lt_one, le_rfl⟩ hγ hL hL₁ hsec (fun x hx ↦ (hψ x hx).1) hφ
  · rintro ⟨L₂, hL₂, hφ⟩
    have hφ_bd := (isCompact_range (hφ.continuous hπ hL₂.le hγ.1)).isBounded
    set D : ℝ := 2 * (L + 1) * Metric.diam (Set.range φ)
    refine forall_isIntrinsicHolderWrt_of_isIntrinsicHolderSection
      hφ hL₂.le hγ le_rfl (D := D) ?_
    rintro _ ⟨yHat, rfl⟩
    obtain ⟨hψ_hol, ⟨y', hy'⟩⟩ := hψ (φ yHat) ⟨yHat, rfl⟩
    have hy_eq : y' = yHat := by
      calc y' = π (ψ (φ yHat) y') := (hψ_hol.isSection.apply y').symm
        _ = π (φ yHat) := by rw [hy']
        _ = yHat := hsec.apply yHat
    have hψy : ψ (φ yHat) yHat = φ yHat := hy_eq ▸ hy'
    have hψ_bd := (isCompact_range (hψ_hol.continuous hπ hL zero_lt_one)).isBounded
    refine ⟨hψ_hol.isSection, ⟨yHat, hψy⟩, hψ_bd,
      Metric.diam_le_of_forall_dist_le (mul_nonneg (by linarith) Metric.diam_nonneg) ?_⟩
    rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩
    have hstep (y : Y) :
        dist (φ yHat) (ψ (φ yHat) y) ≤ (L + 1) * Metric.diam (Set.range φ) := by
      have hinf : Metric.infDist (φ yHat) (π ⁻¹' {y}) ≤ Metric.diam (Set.range φ) :=
        (Metric.infDist_le_dist_of_mem (hsec.mem_preimage y)).trans
          (Metric.dist_le_diam_of_mem hφ_bd ⟨yHat, rfl⟩ ⟨y, rfl⟩)
      have h1 := hψ_hol.dist_le yHat y
      rw [hψy, Real.rpow_one] at h1
      nlinarith
    have htri := dist_triangle (ψ (φ yHat) y₁) (φ yHat) (ψ (φ yHat) y₂)
    rw [dist_comm (ψ (φ yHat) y₁) (φ yHat)] at htri
    linarith [htri, hstep y₁, hstep y₂]

private lemma infDist_prod_fst {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (y₁ y₂ : Y) (z₁ : Z) :
    Metric.infDist (y₁, z₁) ((Prod.fst : Y × Z → Y) ⁻¹' {y₂}) = dist y₁ y₂ := by
  refine le_antisymm ?_ ?_
  · calc Metric.infDist (y₁, z₁) (Prod.fst ⁻¹' {y₂}) ≤ dist (y₁, z₁) (y₂, z₁) :=
          Metric.infDist_le_dist_of_mem (Set.mem_preimage.mpr rfl)
      _ = dist y₁ y₂ := by simp [Prod.dist_eq, dist_self]
  · refine (Metric.le_infDist ⟨(y₂, z₁), Set.mem_preimage.mpr rfl⟩).mpr fun p hp ↦ ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hp
    rw [Prod.dist_eq, ← hp]; exact le_max_left _ _

private lemma isOpenQuotientMap_prod_fst {Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] [Nonempty Z] :
    IsOpenQuotientMap (Prod.fst : Y × Z → Y) where
  surjective y := ⟨(y, Classical.arbitrary Z), rfl⟩
  continuous := continuous_fst
  isOpenMap := isOpenMap_fst

private lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| ^ (1 / 2 : ℝ) := by
  have half {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hyx : y ≤ x) :
      (Real.sqrt x - Real.sqrt y) ^ 2 ≤ x - y := by
    have hle := Real.sqrt_le_sqrt hyx
    have hmul : Real.sqrt x - Real.sqrt y ≤ Real.sqrt x + Real.sqrt y := by
      linarith [Real.sqrt_nonneg y]
    calc (Real.sqrt x - Real.sqrt y) ^ 2
        = (Real.sqrt x - Real.sqrt y) * (Real.sqrt x - Real.sqrt y) := sq _
      _ ≤ (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) :=
          mul_le_mul_of_nonneg_left hmul (sub_nonneg.mpr hle)
      _ = x - y := by ring_nf; rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
  have hsq : |Real.sqrt a - Real.sqrt b| ^ 2 ≤ |a - b| := by
    rw [sq_abs]
    rcases le_total b a with hba | hab
    · exact (half ha hb hba).trans (le_abs_self _)
    · rw [← abs_neg, neg_sub]
      calc (Real.sqrt a - Real.sqrt b) ^ 2 = (Real.sqrt b - Real.sqrt a) ^ 2 := by ring
        _ ≤ b - a := half hb ha hab
        _ ≤ |b - a| := le_abs_self _
  calc |Real.sqrt a - Real.sqrt b|
      = Real.sqrt (|Real.sqrt a - Real.sqrt b| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ Real.sqrt |a - b| := Real.sqrt_le_sqrt hsq
    _ = |a - b| ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _

private lemma abs_sub_le_one_of_Icc {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) : |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

private lemma not_holder_rpow_bound {L q r : ℝ} (hq : 0 < q) (hqr : q < r) (hq1 : q < 1) :
    ¬ ∀ t ∈ Set.Ioc (0 : ℝ) 1, t ^ q ≤ L * t ^ r + t := by
  intro h
  set M : ℝ := max L 0 + 1
  have hLM : L ≤ M := le_trans (le_max_left L 0) (by linarith)
  have hM_pos : 0 < M := by linarith [le_max_right L 0]
  set c : ℝ := min (r - q) (1 - q)
  have hc_pos : 0 < c := lt_min (sub_pos.mpr hqr) (sub_pos.mpr hq1)
  have hbase_le : 1 / (4 * M) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [le_max_right L 0]
  set t : ℝ := (1 / (4 * M)) ^ c⁻¹
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht_le1 : t ≤ 1 := Real.rpow_le_one (by positivity) hbase_le (inv_pos.mpr hc_pos).le
  have htc : t ^ c = 1 / (4 * M) := by
    dsimp [t]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hc_pos.ne', Real.rpow_one]
  have hta := (Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 (min_le_left _ _)).trans_eq htc
  have htb := (Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 (min_le_right _ _)).trans_eq htc
  have htr : t ^ r = t ^ (r - q) * t ^ q := by rw [← Real.rpow_add ht_pos, sub_add_cancel]
  have ht1 : t = t ^ (1 - q) * t ^ q := by
    rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
  have hrhs : L * t ^ r + t = (L * t ^ (r - q) + t ^ (1 - q)) * t ^ q := by
    calc L * t ^ r + t = L * (t ^ (r - q) * t ^ q) + t ^ (1 - q) * t ^ q := by rw [← htr, ← ht1]
      _ = (L * t ^ (r - q) + t ^ (1 - q)) * t ^ q := by ring
  have hsum : 1 ≤ L * t ^ (r - q) + t ^ (1 - q) :=
    le_of_mul_le_mul_right ((one_mul _).trans_le ((h t ⟨ht_pos, ht_le1⟩).trans_eq hrhs))
      (Real.rpow_pos_of_pos ht_pos _)
  have h1 : L * t ^ (r - q) ≤ 1 / 4 := by
    calc L * t ^ (r - q) ≤ M * (1 / (4 * M)) :=
          mul_le_mul hLM hta (Real.rpow_nonneg ht_pos.le _) hM_pos.le
      _ = 1 / 4 := by field_simp [hM_pos.ne']
  have h2 : t ^ (1 - q) ≤ 1 / 4 := by
    have h1M : 1 ≤ M := by linarith [le_max_right L 0]
    calc t ^ (1 - q) ≤ 1 / (4 * M) := htb
      _ ≤ 1 / (4 * 1) := by gcongr
      _ = 1 / 4 := by norm_num
  linarith

/-- On `X = [0, 1]²` and `Y = [0, 1]` with `π = Prod.fst`, `ψ x y = (y, x.2)`, and
`φ y = (y, √y)`, every `ψ x` is intrinsically `(1, α)`-Hölder for all `α ∈ (0, 1)`, `φ` is
`(1, 1 / 2)`-Hölder relative to `ψ x` yet not intrinsically `(L₂, 3 / 4)`-Hölder, and `φ` is
intrinsically `(1, 1 / 2)`-Hölder yet not `(L₁, 3 / 4)`-Hölder relative to `ψ x`. -/
theorem exists_counterexample_prop_link_exponent_mismatch :
    ∃ (X Y : Type) (_ : MetricSpace X) (_ : MetricSpace Y)
      (_ : BoundedSpace X) (_ : CompactSpace Y)
      (π : X → Y) (ψ : X → Y → X) (φ : Y → X),
      IsOpenQuotientMap π ∧
        (∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ x : X, IsIntrinsicHolderSection π 1 α (ψ x)) ∧
        (∀ x ∈ Set.range φ, IsIntrinsicHolderWrt π (ψ x) 1 (1 / 2) x φ) ∧
        (¬ ∃ L₂ > (0 : ℝ), IsIntrinsicHolderSection π L₂ (3 / 4) φ) ∧
        IsIntrinsicHolderSection π 1 (1 / 2) φ ∧
        (¬ ∃ L₁ > (0 : ℝ), ∀ x ∈ Set.range φ, IsIntrinsicHolderWrt π (ψ x) L₁ (3 / 4) x φ) := by
  let Y : Type := Set.Icc (0 : ℝ) 1
  let X : Type := Y × Y
  have hBX : BoundedSpace X := by
    have : BoundedSpace Y := (Metric.isBounded_Icc (0 : ℝ) 1).boundedSpace_val
    infer_instance
  let π : X → Y := Prod.fst
  let ψ : X → Y → X := fun x y ↦ (y, x.2)
  let φ : Y → X := fun y ↦ (y, ⟨Real.sqrt y.1, Real.sqrt_nonneg _,
    by simpa using Real.sqrt_le_sqrt y.2.2⟩)
  have hY0 : Nonempty Y := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  refine ⟨X, Y, inferInstance, inferInstance, hBX, inferInstance, π, ψ, φ,
    isOpenQuotientMap_prod_fst, ?_, ?_, ?_, ?_, ?_⟩
  · intro α _ x; rw [isIntrinsicHolderSection_iff]; refine ⟨fun _ ↦ rfl, fun y₁ y₂ ↦ ?_⟩
    rw [infDist_prod_fst y₁ y₂ x.2]; dsimp [ψ]
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact le_add_of_nonneg_left (mul_nonneg zero_le_one (Real.rpow_nonneg dist_nonneg α))
  · rintro _ ⟨yHat, rfl⟩; rw [isIntrinsicHolderWrt_iff_exists_eq (fun _ ↦ rfl)]
    refine ⟨fun _ ↦ rfl, yHat, rfl, rfl, fun y ↦ ?_⟩
    dsimp [φ, ψ]
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq,
      Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq, one_mul,
      abs_sub_comm yHat.1 y.1]
    exact (abs_sqrt_sub_sqrt_le y.2.1 yHat.2.1).trans (le_add_of_nonneg_right (abs_nonneg _))
  · rintro ⟨L₂, _, hφ⟩
    refine not_holder_rpow_bound (L := L₂) (q := 1 / 2) (r := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) fun t ht ↦ ?_
    let y₀ : Y := ⟨0, le_rfl, zero_le_one⟩; let yt : Y := ⟨t, ht.1.le, ht.2⟩
    have hle := hφ.dist_le y₀ yt
    have hinf : Metric.infDist (φ y₀) (π ⁻¹' {yt}) = t := by
      have h1 := infDist_prod_fst y₀ yt (φ y₀).2
      rw [Subtype.dist_eq, Real.dist_eq] at h1; simpa [y₀, yt, abs_of_nonneg ht.1.le] using h1
    have hdist : t ^ (1 / 2 : ℝ) ≤ dist (φ y₀) (φ yt) := by
      dsimp [φ]; rw [Prod.dist_eq, ← Real.sqrt_eq_rpow]
      refine le_trans ?_ (le_max_right _ _)
      rw [Subtype.dist_eq, Real.dist_eq]; simp [y₀, yt, abs_of_nonneg (Real.sqrt_nonneg t)]
    rw [hinf] at hle; exact hdist.trans hle
  · rw [isIntrinsicHolderSection_iff]; refine ⟨fun _ ↦ rfl, fun y₁ y₂ ↦ ?_⟩
    have hinf : Metric.infDist (φ y₁) (π ⁻¹' {y₂}) = |y₁.1 - y₂.1| := by
      have h1 := infDist_prod_fst y₁ y₂ (φ y₁).2; rwa [Subtype.dist_eq, Real.dist_eq] at h1
    dsimp [φ]; rw [hinf, Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq,
      Real.dist_eq, one_mul]
    exact max_le (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))
      ((abs_sqrt_sub_sqrt_le y₁.2.1 y₂.2.1).trans (le_add_of_nonneg_right (abs_nonneg _)))
  · rintro ⟨L₁, _, hwrt⟩
    refine not_holder_rpow_bound (L := L₁) (q := 1 / 2) (r := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) fun t ht ↦ ?_
    let y₀ : Y := ⟨0, le_rfl, zero_le_one⟩; let yt : Y := ⟨t, ht.1.le, ht.2⟩
    obtain ⟨_, yHat, hφy, _, hbound⟩ :=
      (isIntrinsicHolderWrt_iff_exists_eq (fun _ ↦ rfl)).mp (hwrt (φ y₀) ⟨y₀, rfl⟩)
    obtain rfl : y₀ = yHat := (Prod.ext_iff.mp hφy).1
    have hle := hbound yt
    dsimp [φ, ψ] at hle
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq,
      Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq] at hle
    simpa [y₀, yt, Real.sqrt_eq_rpow, abs_of_nonneg ht.1.le,
      abs_of_nonneg (Real.rpow_nonneg ht.1.le _)] using hle

/-- On `X = [0, 1] × ℝ` and `Y = [0, 1]` with `π = Prod.fst`, `ψ (y₀, z₀) y = (y, z₀ + √y - √y₀)`
is intrinsically `(1, 1 / 2)`-Hölder and `φ y = (y, y ^ (1 / 4))` is `(1, 1 / 2)`-Hölder
relative to `ψ x`, yet `φ` is not intrinsically `(L₂, 1 / 2)`-Hölder for any `L₂ > 0`. -/
theorem exists_counterexample_prop_link_exponent_product :
    ∃ (X Y : Type) (_ : MetricSpace X) (_ : MetricSpace Y) (_ : CompactSpace Y)
      (π : X → Y) (ψ : X → Y → X) (φ : Y → X),
      IsOpenQuotientMap π ∧
        Bornology.IsBounded (Set.range φ) ∧
        (∀ x : X, IsIntrinsicHolderSection π 1 (1 / 2) (ψ x) ∧ x ∈ Set.range (ψ x) ∧
          Bornology.IsBounded (Set.range (ψ x)) ∧ Metric.diam (Set.range (ψ x)) ≤ 1) ∧
        (∀ x ∈ Set.range φ, IsIntrinsicHolderWrt π (ψ x) 1 (1 / 2) x φ) ∧
        ¬ ∃ L₂ > (0 : ℝ), IsIntrinsicHolderSection π L₂ (1 / 2) φ := by
  let Y : Type := Set.Icc (0 : ℝ) 1
  let X : Type := Y × ℝ
  let π : X → Y := Prod.fst
  let ψ : X → Y → X := fun x y ↦ (y, x.2 + Real.sqrt y.1 - Real.sqrt x.1.1)
  let φ : Y → X := fun y ↦ (y, y.1 ^ (1 / 4 : ℝ))
  have hY0 : Nonempty Y := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  refine ⟨X, Y, inferInstance, inferInstance, inferInstance, π, ψ, φ,
    isOpenQuotientMap_prod_fst, ?_, ?_, ?_, ?_⟩
  · refine (Metric.isBounded_iff_subset_closedBall (⟨0, le_rfl, zero_le_one⟩, (0 : ℝ))).mpr
      ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    dsimp [φ]
    rw [Metric.mem_closedBall, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le ?_ ?_
    · change |y.1 - 0| ≤ 1
      rw [sub_zero, abs_of_nonneg y.2.1]
      exact y.2.2
    · change |y.1 ^ (1 / 4 : ℝ) - 0| ≤ 1
      rw [sub_zero, abs_of_nonneg (Real.rpow_nonneg y.2.1 _)]
      exact Real.rpow_le_one y.2.1 y.2.2 (by norm_num)
  · intro x
    have hsqrtIcc (y : Y) : Real.sqrt y.1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.sqrt_nonneg _, by simpa using Real.sqrt_le_sqrt y.2.2⟩
    refine ⟨?_, ⟨x.1, by dsimp [ψ]; ext <;> simp⟩, ?_, ?_⟩
    · rw [isIntrinsicHolderSection_iff]; refine ⟨fun _ ↦ rfl, fun y₁ y₂ ↦ ?_⟩
      have hinf : Metric.infDist (ψ x y₁) (π ⁻¹' {y₂}) = |y₁.1 - y₂.1| := by
        have h1 := infDist_prod_fst y₁ y₂ (ψ x y₁).2; rwa [Subtype.dist_eq, Real.dist_eq] at h1
      have hdist : dist (ψ x y₁) (ψ x y₂) =
          max |y₁.1 - y₂.1| |Real.sqrt y₁.1 - Real.sqrt y₂.1| := by
        dsimp [ψ]; rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
        congr 1; ring_nf
      rw [hinf, hdist, one_mul]
      exact max_le (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))
        ((abs_sqrt_sub_sqrt_le y₁.2.1 y₂.2.1).trans (le_add_of_nonneg_right (abs_nonneg _)))
    · refine (Metric.isBounded_iff_subset_closedBall x).mpr ⟨1, ?_⟩
      rintro _ ⟨y, rfl⟩
      rw [Metric.mem_closedBall, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : (ψ x y).2 - x.2 = Real.sqrt y.1 - Real.sqrt x.1.1 := by dsimp [ψ]; ring
      rw [h1]
      exact max_le (abs_sub_le_one_of_Icc y.2 x.1.2)
        (abs_sub_le_one_of_Icc (hsqrtIcc y) (hsqrtIcc x.1))
    · refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
      rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩
      rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : (ψ x y₁).2 - (ψ x y₂).2 = Real.sqrt y₁.1 - Real.sqrt y₂.1 := by dsimp [ψ]; ring
      rw [h1]
      exact max_le (abs_sub_le_one_of_Icc y₁.2 y₂.2)
        (abs_sub_le_one_of_Icc (hsqrtIcc y₁) (hsqrtIcc y₂))
  · rintro _ ⟨yHat, rfl⟩
    rw [isIntrinsicHolderWrt_iff_exists_eq (fun _ ↦ rfl)]
    refine ⟨fun _ ↦ rfl, yHat, rfl, by dsimp [φ, ψ]; ext <;> simp, fun y ↦ ?_⟩
    set D : ℝ := dist (ψ (φ yHat) yHat) (ψ (φ yHat) y)
    have hsqrt_le : |Real.sqrt y.1 - Real.sqrt yHat.1| ≤ D := by
      dsimp [D, ψ]; rw [Prod.dist_eq]
      refine le_trans ?_ (le_max_right _ _)
      rw [Real.dist_eq]
      have h1 : (φ yHat).2 + Real.sqrt yHat.1 - Real.sqrt yHat.1 -
          ((φ yHat).2 + Real.sqrt y.1 - Real.sqrt yHat.1) =
          -(Real.sqrt y.1 - Real.sqrt yHat.1) := by ring
      rw [h1, abs_neg]
    have hq {a : ℝ} (ha : 0 ≤ a) : a ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt a) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ha]; norm_num
    have h4_le : |y.1 ^ (1 / 4 : ℝ) - yHat.1 ^ (1 / 4 : ℝ)| ≤ D ^ (1 / 2 : ℝ) := by
      rw [hq y.2.1, hq yHat.2.1]
      exact (abs_sqrt_sub_sqrt_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
        (Real.rpow_le_rpow (abs_nonneg _) hsqrt_le (by norm_num))
    have hdist_lhs : dist (φ y) (ψ (φ yHat) y) ≤
        |y.1 ^ (1 / 4 : ℝ) - yHat.1 ^ (1 / 4 : ℝ)| + |Real.sqrt y.1 - Real.sqrt yHat.1| := by
      dsimp [φ, ψ]; rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      have h1 : y.1 ^ (1 / 4 : ℝ) - (yHat.1 ^ (1 / 4 : ℝ) + Real.sqrt y.1 - Real.sqrt yHat.1) =
          (y.1 ^ (1 / 4 : ℝ) - yHat.1 ^ (1 / 4 : ℝ)) - (Real.sqrt y.1 - Real.sqrt yHat.1) := by
        ring
      rw [h1]; exact abs_sub _ _
    rw [one_mul]; exact hdist_lhs.trans (add_le_add h4_le hsqrt_le)
  · rintro ⟨L₂, _, hφ⟩
    refine not_holder_rpow_bound (L := L₂) (q := 1 / 4) (r := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) fun t ht ↦ ?_
    let y₀ : Y := ⟨0, le_rfl, zero_le_one⟩; let yt : Y := ⟨t, ht.1.le, ht.2⟩
    have hle := hφ.dist_le y₀ yt
    have hinf : Metric.infDist (φ y₀) (π ⁻¹' {yt}) = t := by
      have h1 := infDist_prod_fst y₀ yt (φ y₀).2
      rw [Subtype.dist_eq, Real.dist_eq] at h1; simpa [y₀, yt, abs_of_nonneg ht.1.le] using h1
    have hdist : t ^ (1 / 4 : ℝ) ≤ dist (φ y₀) (φ yt) := by
      dsimp [φ]; rw [Prod.dist_eq]; refine le_trans ?_ (le_max_right _ _)
      rw [Real.dist_eq]; simp [y₀, yt, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    rw [hinf] at hle; exact hdist.trans hle

end RelativeHolderEquivalence

section IntrinsicHolderSets

/-- The set of sections of `π` that are intrinsically `(L, α)`-Hölder with respect to `ψ` at
`xHat` for some `L > 0`. -/
def intrinsicHolderSet {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (ψ : Y → X) (xHat : X) (α : ℝ) : Set (Y → X) :=
  {φ : Y → X | ∃ L > (0 : ℝ), IsIntrinsicHolderWrt π ψ L α xHat φ}

/-- Definitional equality for `intrinsicHolderSet`. -/
theorem intrinsicHolderSet_def {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (ψ : Y → X) (xHat : X) (α : ℝ) :
    intrinsicHolderSet π ψ xHat α =
      {φ : Y → X | ∃ L > (0 : ℝ), IsIntrinsicHolderWrt π ψ L α xHat φ} := by rfl

/-- Membership characterization for `intrinsicHolderSet`. -/
@[simp, grind =]
theorem mem_intrinsicHolderSet_iff {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (ψ : Y → X) (xHat : X) (α : ℝ) (φ : Y → X) :
    φ ∈ intrinsicHolderSet π ψ xHat α ↔
      ∃ L > (0 : ℝ), IsIntrinsicHolderWrt π ψ L α xHat φ := by rfl

/-- The `r`-rescaled relative intrinsic Hölder slice `H_{r • ψ, r • xHat, α}` formed with the
rescaled projection `fun x ↦ r⁻¹ • π x`. -/
noncomputable def scaledIntrinsicHolderSet {X Y : Type*} [PseudoMetricSpace X]
    [SMul ℝ X] [SMul ℝ Y] (π : X → Y) (ψ : Y → X) (xHat : X) (α r : ℝ) : Set (Y → X) :=
  intrinsicHolderSet (fun x ↦ r⁻¹ • π x) (fun y ↦ r • ψ y) (r • xHat) α

/-- Definitional equality for `scaledIntrinsicHolderSet`. -/
theorem scaledIntrinsicHolderSet_def {X Y : Type*} [PseudoMetricSpace X]
    [SMul ℝ X] [SMul ℝ Y] (π : X → Y) (ψ : Y → X) (xHat : X) (α r : ℝ) :
    scaledIntrinsicHolderSet π ψ xHat α r =
      intrinsicHolderSet (fun x ↦ r⁻¹ • π x) (fun y ↦ r • ψ y) (r • xHat) α := by rfl

/-- Membership characterization for `scaledIntrinsicHolderSet`. -/
@[simp, grind =]
theorem mem_scaledIntrinsicHolderSet_iff {X Y : Type*} [PseudoMetricSpace X]
    [SMul ℝ X] [SMul ℝ Y] (π : X → Y) (ψ : Y → X) (xHat : X) (α r : ℝ) (φ : Y → X) :
    φ ∈ scaledIntrinsicHolderSet π ψ xHat α r ↔
      ∃ L > (0 : ℝ),
        IsIntrinsicHolderWrt (fun x ↦ r⁻¹ • π x) (fun y ↦ r • ψ y) L α (r • xHat) φ := by rfl

/-- The pointed positive-ray union `(⋃ (r > 0), H_{r • ψ, r • xHat, α}) ∪ {0}` of rescaled
relative intrinsic Hölder sections. -/
noncomputable def intrinsicHolderConeSet {X Y : Type*} [PseudoMetricSpace X]
    [SMul ℝ X] [SMul ℝ Y] [Zero (Y → X)]
    (π : X → Y) (ψ : Y → X) (xHat : X) (α : ℝ) : Set (Y → X) :=
  (⋃ (r : ℝ) (_ : 0 < r), scaledIntrinsicHolderSet π ψ xHat α r) ∪ {0}

/-- Definitional equality for `intrinsicHolderConeSet`. -/
theorem intrinsicHolderConeSet_def {X Y : Type*} [PseudoMetricSpace X]
    [SMul ℝ X] [SMul ℝ Y] [Zero (Y → X)]
    (π : X → Y) (ψ : Y → X) (xHat : X) (α : ℝ) :
    intrinsicHolderConeSet π ψ xHat α =
      (⋃ (r : ℝ) (_ : 0 < r), scaledIntrinsicHolderSet π ψ xHat α r) ∪ {0} := by rfl

/-- Membership characterization for `intrinsicHolderConeSet`. -/
@[simp, grind =]
theorem mem_intrinsicHolderConeSet_iff {X Y : Type*} [PseudoMetricSpace X]
    [SMul ℝ X] [SMul ℝ Y] [Zero (Y → X)]
    (π : X → Y) (ψ : Y → X) (xHat : X) (α : ℝ) (φ : Y → X) :
    φ ∈ intrinsicHolderConeSet π ψ xHat α ↔
      (∃ r > (0 : ℝ), φ ∈ scaledIntrinsicHolderSet π ψ xHat α r) ∨ φ = 0 := by
  simp only [intrinsicHolderConeSet, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop]

end IntrinsicHolderSets

section IntrinsicHolderConeAndSubmodule

private lemma fst_zero_mem_cone {𝕜 : Type*} [RCLike 𝕜] (α : ℝ) :
    (fun y : 𝕜 ↦ (y, (0 : 𝕜))) ∈
      intrinsicHolderConeSet (LinearMap.fst 𝕜 𝕜 𝕜) (fun y : 𝕜 ↦ (y, (0 : 𝕜))) (0, 0) α := by
  rw [mem_intrinsicHolderConeSet_iff]
  refine Or.inl ⟨1, zero_lt_one, ?_⟩
  rw [mem_scaledIntrinsicHolderSet_iff]
  refine ⟨1, zero_lt_one, ?_⟩
  rw [isIntrinsicHolderWrt_iff_exists_eq (fun y ↦ by simp)]
  refine ⟨fun y ↦ by simp, 0, by simp, by simp, fun y ↦ ?_⟩
  simp only [one_smul, dist_self, one_mul]
  exact add_nonneg (Real.rpow_nonneg dist_nonneg _) dist_nonneg

/-- Keeping the projection `π` unscaled while scaling `ψ` and `xHat` by `r = 2` yields an empty
relative Hölder set `intrinsicHolderSet π (fun y ↦ r • ψ y) (r • xHat) α` for every `α ∈ (0, 1]`,
as witnessed on `X = ℝ × ℝ` and `Y = ℝ` with `π = LinearMap.fst ℝ ℝ ℝ`, `ψ y = (y, 0)`, and
`xHat = (1, 0)`. -/
theorem exists_counterexample_unscaled_pi_empty :
    ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
      (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X) (r : ℝ),
      IsOpenQuotientMap π ∧ IsSection π ψ ∧ xHat ∈ Set.range ψ ∧ 0 < r ∧
        ∀ α ∈ Set.Ioc (0 : ℝ) 1,
          intrinsicHolderSet π (fun y ↦ r • ψ y) (r • xHat) α = ∅ := by
  let π : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  let ψ : ℝ → ℝ × ℝ := fun y ↦ (y, 0)
  let xHat : ℝ × ℝ := (1, 0)
  refine ⟨ℝ × ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    π, ψ, xHat, 2, isOpenQuotientMap_prod_fst, fun _ ↦ rfl, ⟨1, rfl⟩, zero_lt_two, ?_⟩
  intro α hα; ext φ
  simp only [Set.mem_empty_iff_false, iff_false, mem_intrinsicHolderSet_iff, not_exists, not_and]
  intro L _ hφ
  have h1 := hφ.dist_le_of_mem_range (Set.mem_range_self (1 : ℝ))
  have hpi : π (φ 1) = (1 : ℝ) := hφ.isSection.apply 1
  have hpsi : (2 : ℝ) • ψ (π (φ 1)) = (2 : ℝ) • xHat := by rw [hpi]
  rw [hpsi, dist_self, Real.zero_rpow hα.1.ne', mul_zero, add_zero] at h1
  have hge : (1 : ℝ) ≤ dist (φ 1) ((2 : ℝ) • xHat) := by
    calc (1 : ℝ) = dist (1 : ℝ) 2 := by rw [Real.dist_eq]; norm_num
      _ = dist (φ 1).1 ((2 : ℝ) • xHat).1 := by
        have hf : (φ 1).1 = 1 := hpi; simp [hf, xHat]
      _ ≤ dist (φ 1) ((2 : ℝ) • xHat) := by rw [Prod.dist_eq]; exact le_max_left _ _
  linarith

/-- On `X = ℝ × ℝ` and `Y = ℝ` with `π = LinearMap.fst ℝ ℝ ℝ`, `ψ y = (y, 0)`, and `xHat = (0, 0)`,
`intrinsicHolderConeSet π ψ xHat α` contains `ψ` but not `(-1 : ℝ) • ψ` for every `α ∈ (0, 1]`. -/
theorem exists_counterexample_cone_not_neg_closed :
    ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
      (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X),
      IsOpenQuotientMap π ∧ IsSection π ψ ∧ xHat ∈ Set.range ψ ∧
        ∀ α ∈ Set.Ioc (0 : ℝ) 1,
          ψ ∈ intrinsicHolderConeSet π ψ xHat α ∧
            ((-1 : ℝ) • ψ) ∉ intrinsicHolderConeSet π ψ xHat α := by
  let π : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  let ψ : ℝ → ℝ × ℝ := fun y ↦ (y, 0)
  refine ⟨ℝ × ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    π, ψ, (0, 0), isOpenQuotientMap_prod_fst, fun _ ↦ rfl, ⟨0, rfl⟩,
    fun α _ ↦ ⟨fst_zero_mem_cone (𝕜 := ℝ) α, ?_⟩⟩
  rw [mem_intrinsicHolderConeSet_iff]
  rintro (⟨r, hr, hmem⟩ | hzero)
  · rw [mem_scaledIntrinsicHolderSet_iff] at hmem
    obtain ⟨_, _, hwrt⟩ := hmem
    have hsec := hwrt.isSection.apply (1 : ℝ)
    have hcalc : r⁻¹ • π (((-1 : ℝ) • ψ) 1) = -(r⁻¹) := by simp [π, ψ]
    rw [hcalc] at hsec
    linarith [inv_pos.mpr hr]
  · have h1 := congrFun hzero 1; simp [ψ] at h1

/-- On `X = ℂ × ℂ` and `Y = ℂ` with `π = LinearMap.fst ℂ ℂ ℂ`, `ψ y = (y, 0)`, and `xHat = (0, 0)`,
`intrinsicHolderConeSet π ψ xHat α` contains `ψ` but not `Complex.I • ψ` for every `α ∈ (0, 1]`. -/
theorem exists_counterexample_cone_not_complex_smul_closed :
    ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X)
      (_ : NormedSpace ℝ X) (_ : IsScalarTower ℝ ℂ X)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y)
      (_ : NormedSpace ℝ Y) (_ : IsScalarTower ℝ ℂ Y)
      (π : X →ₗ[ℂ] Y) (ψ : Y → X) (xHat : X),
      IsOpenQuotientMap π ∧ IsSection π ψ ∧ xHat ∈ Set.range ψ ∧
        ∀ α ∈ Set.Ioc (0 : ℝ) 1,
          ψ ∈ intrinsicHolderConeSet π ψ xHat α ∧
            (Complex.I • ψ) ∉ intrinsicHolderConeSet π ψ xHat α := by
  let π : ℂ × ℂ →ₗ[ℂ] ℂ := LinearMap.fst ℂ ℂ ℂ
  let ψ : ℂ → ℂ × ℂ := fun y ↦ (y, 0)
  refine ⟨ℂ × ℂ, ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    π, ψ, (0, 0), isOpenQuotientMap_prod_fst, fun _ ↦ rfl, ⟨0, rfl⟩,
    fun α _ ↦ ⟨fst_zero_mem_cone (𝕜 := ℂ) α, ?_⟩⟩
  rw [mem_intrinsicHolderConeSet_iff]
  rintro (⟨r, _, hmem⟩ | hzero)
  · rw [mem_scaledIntrinsicHolderSet_iff] at hmem
    obtain ⟨_, _, hwrt⟩ := hmem
    have hsec := hwrt.isSection.apply (1 : ℂ)
    have hcalc : r⁻¹ • π ((Complex.I • ψ) 1) = (r⁻¹ : ℝ) • Complex.I := by simp [π, ψ]
    rw [hcalc] at hsec
    have hre := congrArg Complex.re hsec
    simp at hre
  · have h1 := congrFun hzero 1; simp [ψ] at h1

/-- Extending the union of `scaledIntrinsicHolderSet π ψ xHat α r` to all nonzero scalars `r : ℝ`
fails to be closed under addition, as witnessed on `X = ℝ × ℝ` and `Y = ℝ` by `φ₁ y = (y, |y|)`
(`r = 1`) and `φ₂ y = (-y, 0)` (`r = -1`). -/
theorem exists_counterexample_signed_union_not_add_closed :
    ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
      (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X) (φ₁ φ₂ : Y → X),
      IsOpenQuotientMap π ∧ IsSection π ψ ∧ xHat ∈ Set.range ψ ∧
        ∀ α ∈ Set.Ioc (0 : ℝ) 1,
          let S : Set (Y → X) :=
            (⋃ (r : ℝ) (_ : r ≠ 0), scaledIntrinsicHolderSet π ψ xHat α r) ∪ {0}
          φ₁ ∈ S ∧ φ₂ ∈ S ∧ (φ₁ + φ₂) ∉ S := by
  let π : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  let ψ : ℝ → ℝ × ℝ := fun y ↦ (y, 0)
  let φ₁ : ℝ → ℝ × ℝ := fun y ↦ (y, |y|)
  let φ₂ : ℝ → ℝ × ℝ := fun y ↦ (-y, 0)
  refine ⟨ℝ × ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    π, ψ, (0, 0), φ₁, φ₂, isOpenQuotientMap_prod_fst, fun _ ↦ rfl, ⟨0, rfl⟩, ?_⟩
  intro α _ S
  refine ⟨?_, ?_, ?_⟩
  · refine Set.mem_union_left _
      (Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨one_ne_zero, ?_⟩⟩)
    rw [mem_scaledIntrinsicHolderSet_iff]; refine ⟨1, zero_lt_one, ?_⟩
    rw [isIntrinsicHolderWrt_iff_exists_eq (fun y ↦ by simp [π, ψ])]
    refine ⟨fun y ↦ by simp [π, φ₁], 0, by simp [φ₁], by simp [ψ], fun y ↦ ?_⟩
    have h1 : dist (φ₁ y) ((1 : ℝ) • ψ y) = |y| := by simp [φ₁, ψ, Prod.dist_eq]
    have h2 : dist ((1 : ℝ) • ψ 0) ((1 : ℝ) • ψ y) = |y| := by
      simp [ψ, Prod.dist_eq, Real.dist_eq]
    rw [h1, h2]
    exact le_add_of_nonneg_left (mul_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _))
  · refine Set.mem_union_left _
      (Set.mem_iUnion.mpr ⟨-1, Set.mem_iUnion.mpr ⟨by norm_num, ?_⟩⟩)
    rw [mem_scaledIntrinsicHolderSet_iff]; refine ⟨1, zero_lt_one, ?_⟩
    rw [isIntrinsicHolderWrt_iff_exists_eq (fun y ↦ by simp [π, ψ])]
    refine ⟨fun y ↦ by simp [π, φ₂], 0, by simp [φ₂], by simp [ψ], fun y ↦ ?_⟩
    have h1 : dist (φ₂ y) ((-1 : ℝ) • ψ y) = 0 := by simp [φ₂, ψ]
    rw [h1]
    exact add_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg dist_nonneg _)) dist_nonneg
  · rintro (hmem | hzero)
    · simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨r, _, hscaled⟩ := hmem
      rw [mem_scaledIntrinsicHolderSet_iff] at hscaled
      obtain ⟨_, _, hwrt⟩ := hscaled
      have hsec := hwrt.isSection.apply (1 : ℝ)
      have h0 : r⁻¹ • π ((φ₁ + φ₂) 1) = 0 := by simp [π, φ₁, φ₂]
      linarith
    · have h1 := congrFun hzero 1; simp [φ₁, φ₂] at h1

private lemma scaled_isSection {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (π : X →ₗ[ℝ] Y) {ψ : Y → X}
    (hψ : IsSection π ψ) {r : ℝ} (hr : r ≠ 0) :
    IsSection (fun x ↦ r⁻¹ • π x) (fun y ↦ r • ψ y) := by
  rw [isSection_iff]; intro y
  rw [π.map_smul, hψ.apply y, smul_smul, inv_mul_cancel₀ hr, one_smul]

/-- For an `ℝ`-linear map `π : X →ₗ[ℝ] Y`, a section `ψ` of `π`, `xHat ∈ Set.range ψ`, and
`α : ℝ`, the positive-ray union `intrinsicHolderConeSet π ψ xHat α` forms a
`ConvexCone ℝ (Y → X)`. -/
noncomputable def intrinsicHolderCone {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (π : X →ₗ[ℝ] Y) (ψ : Y → X)
    (xHat : X) (α : ℝ) (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ) :
    ConvexCone ℝ (Y → X) where
  carrier := intrinsicHolderConeSet π ψ xHat α
  smul_mem' c hc φ hφ := by
    rw [mem_intrinsicHolderConeSet_iff] at hφ ⊢
    rcases hφ with ⟨r, hr, hscaled⟩ | rfl
    · refine Or.inl ⟨c * r, mul_pos hc hr, ?_⟩
      rw [mem_scaledIntrinsicHolderSet_iff] at hscaled ⊢
      obtain ⟨L, hL, hwrt⟩ := hscaled
      obtain ⟨hφ_sec, yHat, hφy, hψy, hbound⟩ :=
        (isIntrinsicHolderWrt_iff_exists_eq (scaled_isSection π hψ hr.ne')).mp hwrt
      refine ⟨c ^ (1 - α) * L, mul_pos (Real.rpow_pos_of_pos hc _) hL, ?_⟩
      rw [isIntrinsicHolderWrt_iff_exists_eq (scaled_isSection π hψ (mul_pos hc hr).ne')]
      refine ⟨?_, yHat, by simp only [Pi.smul_apply, ← hφy, smul_smul],
        by simp only [mul_smul, hψy], fun y ↦ ?_⟩
      · rw [isSection_iff]; intro y
        have hinv : (c * r)⁻¹ * c = r⁻¹ := by
          rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
        calc (c * r)⁻¹ • π ((c • φ) y) = ((c * r)⁻¹ * c) • π (φ y) := by
              simp [π.map_smul, smul_smul]
          _ = r⁻¹ • π (φ y) := by rw [hinv]
          _ = y := hφ_sec.apply y
      · have hd1 : dist ((c • φ) y) ((c * r) • ψ y) = c * dist (φ y) (r • ψ y) := by
          simp only [Pi.smul_apply, dist_eq_norm, mul_smul, ← smul_sub, norm_smul,
            Real.norm_of_nonneg hc.le]
        have hd2 :
            dist ((c * r) • ψ yHat) ((c * r) • ψ y) = c * dist (r • ψ yHat) (r • ψ y) := by
          simp only [dist_eq_norm, mul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
        have hpow :=
          Real.mul_rpow hc.le (dist_nonneg : 0 ≤ dist (r • ψ yHat) (r • ψ y)) (z := α)
        rw [hd1, hd2, hpow]
        calc c * dist (φ y) (r • ψ y)
            ≤ c * (L * (dist (r • ψ yHat) (r • ψ y)) ^ α + dist (r • ψ yHat) (r • ψ y)) :=
              mul_le_mul_of_nonneg_left (hbound y) hc.le
          _ = c ^ (1 - α) * L * (c ^ α * (dist (r • ψ yHat) (r • ψ y)) ^ α) +
                c * dist (r • ψ yHat) (r • ψ y) := by
              have hmul : c * L = c ^ (1 - α) * L * c ^ α := by
                calc c * L = (c ^ (1 - α) * c ^ α) * L := by
                      rw [← Real.rpow_add hc, sub_add_cancel, Real.rpow_one]
                  _ = c ^ (1 - α) * L * c ^ α := by ring
              rw [mul_add, ← mul_assoc c L, hmul]; ring
    · exact Or.inr (smul_zero c)
  add_mem' φ hφ η hη := by
    rw [mem_intrinsicHolderConeSet_iff] at hφ hη ⊢
    rcases hφ with ⟨r₁, hr₁, hφ_sc⟩ | rfl
    · rcases hη with ⟨r₂, hr₂, hη_sc⟩ | rfl
      · refine Or.inl ⟨r₁ + r₂, add_pos hr₁ hr₂, ?_⟩
        rw [mem_scaledIntrinsicHolderSet_iff] at hφ_sc hη_sc ⊢
        obtain ⟨L₁, hL₁, hφ_wrt⟩ := hφ_sc
        obtain ⟨L₂, hL₂, hη_wrt⟩ := hη_sc
        obtain ⟨hφ_sec, y₁, hφy, hψ₁, hφ_bd⟩ :=
          (isIntrinsicHolderWrt_iff_exists_eq (scaled_isSection π hψ hr₁.ne')).mp hφ_wrt
        obtain ⟨hη_sec, y₂, hηy, hψ₂, hη_bd⟩ :=
          (isIntrinsicHolderWrt_iff_exists_eq (scaled_isSection π hψ hr₂.ne')).mp hη_wrt
        obtain ⟨yHat, hyHat⟩ := hxHat
        have hy₁ : y₁ = yHat :=
          hψ.injective (smul_right_injective X hr₁.ne' (by dsimp; rw [← hψ₁, hyHat]))
        have hy₂ : y₂ = yHat :=
          hψ.injective (smul_right_injective X hr₂.ne' (by dsimp; rw [← hψ₂, hyHat]))
        subst y₁; subst y₂
        have hr12_pos : 0 < r₁ + r₂ := add_pos hr₁ hr₂
        set L' : ℝ := (L₁ * r₁ ^ α + L₂ * r₂ ^ α) / (r₁ + r₂) ^ α
        have hL'_pos : 0 < L' := div_pos (add_pos (mul_pos hL₁ (Real.rpow_pos_of_pos hr₁ _))
          (mul_pos hL₂ (Real.rpow_pos_of_pos hr₂ _))) (Real.rpow_pos_of_pos hr12_pos _)
        refine ⟨L', hL'_pos, ?_⟩
        rw [isIntrinsicHolderWrt_iff_exists_eq (scaled_isSection π hψ hr12_pos.ne')]
        refine ⟨?_, yHat, by rw [Pi.add_apply, ← hφy, ← hηy, add_smul], by rw [hyHat, add_smul],
          fun y ↦ ?_⟩
        · rw [isSection_iff]; intro y
          have hpi1 : π (φ y) = r₁ • y := by
            simpa [smul_smul, mul_inv_cancel₀ hr₁.ne'] using
              congrArg (fun z ↦ r₁ • z) (hφ_sec.apply y)
          have hpi2 : π (η y) = r₂ • y := by
            simpa [smul_smul, mul_inv_cancel₀ hr₂.ne'] using
              congrArg (fun z ↦ r₂ • z) (hη_sec.apply y)
          simp only [Pi.add_apply, π.map_add, hpi1, hpi2, ← add_smul, smul_smul,
            inv_mul_cancel₀ hr12_pos.ne', one_smul]
        · have htri : dist ((φ + η) y) ((r₁ + r₂) • ψ y) ≤
              dist (φ y) (r₁ • ψ y) + dist (η y) (r₂ • ψ y) := by
            simp only [Pi.add_apply, dist_eq_norm, add_smul]
            have hdiff : (φ y + η y) - (r₁ • ψ y + r₂ • ψ y) =
                (φ y - r₁ • ψ y) + (η y - r₂ • ψ y) := by abel
            rw [hdiff]; exact norm_add_le _ _
          have hd (r : ℝ) (hr : 0 < r) :
              dist (r • ψ yHat) (r • ψ y) = r * dist (ψ yHat) (ψ y) := by
            simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
          have hlin : dist (r₁ • ψ yHat) (r₁ • ψ y) + dist (r₂ • ψ yHat) (r₂ • ψ y) =
              dist ((r₁ + r₂) • ψ yHat) ((r₁ + r₂) • ψ y) := by
            rw [hd r₁ hr₁, hd r₂ hr₂, hd (r₁ + r₂) hr12_pos]; ring
          have hL'_eq : L' * (dist ((r₁ + r₂) • ψ yHat) ((r₁ + r₂) • ψ y)) ^ α =
              L₁ * (dist (r₁ • ψ yHat) (r₁ • ψ y)) ^ α +
                L₂ * (dist (r₂ • ψ yHat) (r₂ • ψ y)) ^ α := by
            rw [hd r₁ hr₁, hd r₂ hr₂, hd (r₁ + r₂) hr12_pos,
              Real.mul_rpow hr₁.le dist_nonneg, Real.mul_rpow hr₂.le dist_nonneg,
              Real.mul_rpow hr12_pos.le dist_nonneg]
            dsimp [L']; field_simp [(Real.rpow_pos_of_pos hr12_pos _).ne']
          have hadd := add_le_add (hφ_bd y) (hη_bd y)
          calc dist ((φ + η) y) ((r₁ + r₂) • ψ y) ≤ _ := htri
            _ ≤ _ := hadd
            _ = L' * (dist ((r₁ + r₂) • ψ yHat) ((r₁ + r₂) • ψ y)) ^ α +
                  dist ((r₁ + r₂) • ψ yHat) ((r₁ + r₂) • ψ y) := by
                rw [hL'_eq, ← hlin]; ring
      · rw [add_zero]; exact Or.inl ⟨r₁, hr₁, hφ_sc⟩
    · rw [zero_add]; exact hη

/-- Carrier of `intrinsicHolderCone`. -/
@[simp, norm_cast]
theorem coe_intrinsicHolderCone {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (π : X →ₗ[ℝ] Y) (ψ : Y → X)
    (xHat : X) (α : ℝ) (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ) :
    (intrinsicHolderCone π ψ xHat α hψ hxHat : Set (Y → X)) =
      intrinsicHolderConeSet π ψ xHat α := by rfl

/-- Membership characterization for `intrinsicHolderCone`. -/
theorem mem_intrinsicHolderCone_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (π : X →ₗ[ℝ] Y) (ψ : Y → X)
    (xHat : X) (α : ℝ) (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ) (φ : Y → X) :
    φ ∈ intrinsicHolderCone π ψ xHat α hψ hxHat ↔
      φ ∈ intrinsicHolderConeSet π ψ xHat α := by rfl

/-- Zero belongs to `intrinsicHolderCone`. -/
theorem zero_mem_intrinsicHolderCone {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (π : X →ₗ[ℝ] Y) (ψ : Y → X)
    (xHat : X) (α : ℝ) (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ) :
    (0 : Y → X) ∈ intrinsicHolderCone π ψ xHat α hψ hxHat :=
  (mem_intrinsicHolderConeSet_iff _ _ _ _ _).mpr (Or.inr rfl)

/-- For `𝕜` with `[RCLike 𝕜]`, `π : X →ₗ[𝕜] Y`, `ψ : Y → X`, `yHat : Y`, and `α : ℝ`, the
vertical shift space of functions `g : Y → X` satisfying `∀ y, π (g y) = 0`, `g yHat = 0`, and
`∃ L > 0, ∀ y, ‖g y‖ ≤ L * dist (ψ yHat) (ψ y) ^ α` is a `Submodule 𝕜 (Y → X)`. -/
def verticalRelativeHolderSubmodule {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    (π : X →ₗ[𝕜] Y) (ψ : Y → X) (yHat : Y) (α : ℝ) : Submodule 𝕜 (Y → X) where
  carrier :=
    {g : Y → X | (∀ y : Y, π (g y) = 0) ∧ g yHat = 0 ∧
      ∃ L > (0 : ℝ), ∀ y : Y, ‖g y‖ ≤ L * (dist (ψ yHat) (ψ y)) ^ α}
  zero_mem' := ⟨fun _ ↦ map_zero π, rfl, 1, zero_lt_one, fun _ ↦ by
    rw [Pi.zero_apply, norm_zero, one_mul]; exact Real.rpow_nonneg dist_nonneg α⟩
  add_mem' {g₁ g₂} hg₁ hg₂ := by
    obtain ⟨hk₁, hy₁, L₁, hL₁, hbd₁⟩ := hg₁
    obtain ⟨hk₂, hy₂, L₂, hL₂, hbd₂⟩ := hg₂
    refine ⟨fun y ↦ by simp [π.map_add, hk₁ y, hk₂ y], by simp [hy₁, hy₂],
      L₁ + L₂, add_pos hL₁ hL₂, fun y ↦ ?_⟩
    calc ‖(g₁ + g₂) y‖ ≤ ‖g₁ y‖ + ‖g₂ y‖ := norm_add_le _ _
      _ ≤ L₁ * (dist (ψ yHat) (ψ y)) ^ α + L₂ * (dist (ψ yHat) (ψ y)) ^ α :=
          add_le_add (hbd₁ y) (hbd₂ y)
      _ = (L₁ + L₂) * (dist (ψ yHat) (ψ y)) ^ α := by ring
  smul_mem' c {g} hg := by
    obtain ⟨hker, hy, L, hL, hbd⟩ := hg
    refine ⟨fun y ↦ by simp [π.map_smul, hker y], by simp [hy],
      (‖c‖ + 1) * L, mul_pos (by positivity) hL, fun y ↦ ?_⟩
    calc ‖(c • g) y‖ = ‖c‖ * ‖g y‖ := norm_smul c (g y)
      _ ≤ (‖c‖ + 1) * ‖g y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (‖c‖ + 1) * (L * (dist (ψ yHat) (ψ y)) ^ α) :=
          mul_le_mul_of_nonneg_left (hbd y) (by positivity)
      _ = (‖c‖ + 1) * L * (dist (ψ yHat) (ψ y)) ^ α := by ring

/-- Carrier of `verticalRelativeHolderSubmodule`. -/
@[simp, norm_cast]
theorem coe_verticalRelativeHolderSubmodule {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    (π : X →ₗ[𝕜] Y) (ψ : Y → X) (yHat : Y) (α : ℝ) :
    (verticalRelativeHolderSubmodule π ψ yHat α : Set (Y → X)) =
      {g : Y → X | (∀ y : Y, π (g y) = 0) ∧ g yHat = 0 ∧
        ∃ L > (0 : ℝ), ∀ y : Y, ‖g y‖ ≤ L * (dist (ψ yHat) (ψ y)) ^ α} := by rfl

/-- Membership characterization for `verticalRelativeHolderSubmodule`. -/
@[simp]
theorem mem_verticalRelativeHolderSubmodule_iff {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    (π : X →ₗ[𝕜] Y) (ψ : Y → X) (yHat : Y) (α : ℝ) (g : Y → X) :
    g ∈ verticalRelativeHolderSubmodule π ψ yHat α ↔
      (∀ y : Y, π (g y) = 0) ∧ g yHat = 0 ∧
        ∃ L > (0 : ℝ), ∀ y : Y, ‖g y‖ ≤ L * (dist (ψ yHat) (ψ y)) ^ α := by rfl

/-- Adding a vertical shift `g ∈ verticalRelativeHolderSubmodule π ψ yHat α` to `ψ` always
produces a member of `intrinsicHolderSet π ψ (ψ yHat) α`. -/
theorem add_mem_intrinsicHolderSet_of_mem_verticalRelativeHolderSubmodule
    {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [AddCommGroup Y] [Module 𝕜 Y] {π : X →ₗ[𝕜] Y} {ψ : Y → X}
    (hψ : IsSection π ψ) {yHat : Y} {α : ℝ} {g : Y → X}
    (hg : g ∈ verticalRelativeHolderSubmodule π ψ yHat α) :
    ψ + g ∈ intrinsicHolderSet π ψ (ψ yHat) α := by
  rw [mem_verticalRelativeHolderSubmodule_iff] at hg
  obtain ⟨hker, hyHat, L, hL, hbd⟩ := hg
  rw [mem_intrinsicHolderSet_iff]; refine ⟨L, hL, ?_⟩
  rw [isIntrinsicHolderWrt_iff_exists_eq hψ]
  refine ⟨?_, yHat, by simp [hyHat], rfl, fun y ↦ ?_⟩
  · rw [isSection_iff]; intro y; simp [π.map_add, hψ.apply y, hker y]
  · have hdist : dist ((ψ + g) y) (ψ y) = ‖g y‖ := by simp [dist_eq_norm]
    rw [hdist]; exact (hbd y).trans (le_add_of_nonneg_right dist_nonneg)

/-- For `α = 1`, shifting any `φ ∈ intrinsicHolderSet π ψ (ψ yHat) 1` by `-ψ` lands in
`verticalRelativeHolderSubmodule π ψ yHat 1`. -/
theorem sub_mem_verticalRelativeHolderSubmodule_of_mem_intrinsicHolderSet
    {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [AddCommGroup Y] [Module 𝕜 Y] {π : X →ₗ[𝕜] Y} {ψ : Y → X}
    (hψ : IsSection π ψ) {yHat : Y} {φ : Y → X}
    (hφ : φ ∈ intrinsicHolderSet π ψ (ψ yHat) 1) :
    φ - ψ ∈ verticalRelativeHolderSubmodule π ψ yHat 1 := by
  rw [mem_intrinsicHolderSet_iff] at hφ
  obtain ⟨L, _, hwrt⟩ := hφ
  obtain ⟨hφ_sec, y', hφy, hψy, hbd⟩ := (isIntrinsicHolderWrt_iff_exists_eq hψ).mp hwrt
  obtain rfl : y' = yHat := hψ.injective hψy.symm
  rw [mem_verticalRelativeHolderSubmodule_iff]
  refine ⟨fun y ↦ by simp [π.map_sub, hφ_sec.apply y, hψ.apply y], by simp [← hφy],
    L + 1, by linarith, fun y ↦ ?_⟩
  have h1 := hbd y; rw [Real.rpow_one] at h1 ⊢
  rw [show ‖(φ - ψ) y‖ = dist (φ y) (ψ y) by simp [dist_eq_norm]]; linarith

/-- At `α = 1`, `intrinsicHolderSet π ψ (ψ yHat) 1` is an exact affine translate of
`verticalRelativeHolderSubmodule π ψ yHat 1`. -/
theorem mem_intrinsicHolderSet_one_iff_sub_mem_verticalRelativeHolderSubmodule
    {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [AddCommGroup Y] [Module 𝕜 Y] {π : X →ₗ[𝕜] Y} {ψ : Y → X}
    (hψ : IsSection π ψ) {yHat : Y} (φ : Y → X) :
    φ ∈ intrinsicHolderSet π ψ (ψ yHat) 1 ↔
      φ - ψ ∈ verticalRelativeHolderSubmodule π ψ yHat 1 :=
  ⟨sub_mem_verticalRelativeHolderSubmodule_of_mem_intrinsicHolderSet hψ,
   fun hsub ↦ by
     simpa only [add_sub_cancel] using
       add_mem_intrinsicHolderSet_of_mem_verticalRelativeHolderSubmodule hψ hsub⟩

/-- Non-vacuity witness on `ℝ × ℝ → ℝ` and `ℂ × ℂ → ℂ`: non-linear Lipschitz sections
`φ₁ y = (y, |y|)` and `φ₂ y = (y, Real.sin y)` lie in `intrinsicHolderCone` and shift into
`verticalRelativeHolderSubmodule`, which is also non-trivial over `ℂ`. -/
theorem exists_nondegenerate_intrinsicHolderCone_and_verticalSubmodule :
    (∃ (π : ℝ × ℝ →ₗ[ℝ] ℝ) (ψ : ℝ → ℝ × ℝ) (hψ : IsSection π ψ)
      (hxHat : (0, 0) ∈ Set.range ψ) (φ₁ φ₂ : ℝ → ℝ × ℝ),
      φ₁ ≠ ψ ∧ φ₂ ≠ ψ ∧ φ₁ + (2 : ℝ) • φ₂ ≠ 3 • ψ ∧
        φ₁ ∈ intrinsicHolderCone π ψ (0, 0) 1 hψ hxHat ∧
        φ₁ + (2 : ℝ) • φ₂ ∈ intrinsicHolderCone π ψ (0, 0) 1 hψ hxHat ∧
        φ₁ - ψ ∈ verticalRelativeHolderSubmodule π ψ 0 1 ∧ φ₁ - ψ ≠ 0) ∧
    (∃ (πc : ℂ × ℂ →ₗ[ℂ] ℂ) (ψc : ℂ → ℂ × ℂ) (g : ℂ → ℂ × ℂ),
      IsSection πc ψc ∧ g ≠ 0 ∧
        g ∈ verticalRelativeHolderSubmodule πc ψc 0 1 ∧
        Complex.I • g ∈ verticalRelativeHolderSubmodule πc ψc 0 1) := by
  constructor
  · let π : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
    let ψ : ℝ → ℝ × ℝ := fun y ↦ (y, 0)
    have hψ : IsSection π ψ := fun _ ↦ rfl
    have hxHat : (0, 0) ∈ Set.range ψ := ⟨0, rfl⟩
    let φ₁ : ℝ → ℝ × ℝ := fun y ↦ (y, |y|)
    let φ₂ : ℝ → ℝ × ℝ := fun y ↦ (y, Real.sin y)
    have hφ₁_mem : φ₁ ∈ intrinsicHolderSet π ψ (0, 0) 1 := by
      rw [mem_intrinsicHolderSet_iff]; refine ⟨1, zero_lt_one, ?_⟩
      rw [isIntrinsicHolderWrt_iff_exists_eq hψ]
      refine ⟨fun _ ↦ rfl, 0, by simp [φ₁], by simp [ψ], fun y ↦ ?_⟩
      simp [φ₁, ψ, Prod.dist_eq, Real.dist_eq, Real.rpow_one]
    have hφ₂_mem : φ₂ ∈ intrinsicHolderSet π ψ (0, 0) 1 := by
      rw [mem_intrinsicHolderSet_iff]; refine ⟨1, zero_lt_one, ?_⟩
      rw [isIntrinsicHolderWrt_iff_exists_eq hψ]
      refine ⟨fun _ ↦ rfl, 0, by simp [φ₂], by simp [ψ], fun y ↦ ?_⟩
      simp only [φ₂, ψ, Prod.dist_eq, Real.dist_eq, Real.rpow_one, one_mul, sub_self, abs_zero,
        sub_zero, zero_sub, abs_neg, max_eq_right (abs_nonneg (Real.sin y)),
        max_eq_left (abs_nonneg y)]
      linarith [Real.abs_sin_le_abs (x := y), abs_nonneg y]
    have hsc : scaledIntrinsicHolderSet π ψ (0, 0) 1 1 = intrinsicHolderSet π ψ (0, 0) 1 := by
      simp only [scaledIntrinsicHolderSet_def, inv_one, one_smul]
    let C := intrinsicHolderCone π ψ (0, 0) 1 hψ hxHat
    have hc₁ : φ₁ ∈ C :=
      (mem_intrinsicHolderCone_iff _ _ _ _ _ _ _).mpr
        ((mem_intrinsicHolderConeSet_iff _ _ _ _ _).mpr
          (Or.inl ⟨1, zero_lt_one, hsc.symm ▸ hφ₁_mem⟩))
    have hc₂ : φ₂ ∈ C :=
      (mem_intrinsicHolderCone_iff _ _ _ _ _ _ _).mpr
        ((mem_intrinsicHolderConeSet_iff _ _ _ _ _).mpr
          (Or.inl ⟨1, zero_lt_one, hsc.symm ▸ hφ₂_mem⟩))
    have hpos := Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    refine ⟨π, ψ, hψ, hxHat, φ₁, φ₂,
      fun h ↦ by have := congrArg Prod.snd (congrFun h 1); simp [φ₁, ψ] at this,
      fun h ↦ by have := congrArg Prod.snd (congrFun h 1); simp only [φ₂, ψ] at this; linarith,
      fun h ↦ by
        have := congrArg Prod.snd (congrFun h 1)
        simp only [Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
          smul_zero, φ₁, φ₂, ψ, abs_one] at this; linarith,
      hc₁, C.add_mem hc₁ (C.smul_mem zero_lt_two hc₂),
      (mem_intrinsicHolderSet_one_iff_sub_mem_verticalRelativeHolderSubmodule hψ φ₁).mp hφ₁_mem,
      fun h ↦ by have := congrArg Prod.snd (congrFun h 1); simp [φ₁, ψ] at this⟩
  · let πc : ℂ × ℂ →ₗ[ℂ] ℂ := LinearMap.fst ℂ ℂ ℂ
    let ψc : ℂ → ℂ × ℂ := fun y ↦ (y, 0)
    let g : ℂ → ℂ × ℂ := fun y ↦ (0, y)
    have hg : g ∈ verticalRelativeHolderSubmodule πc ψc 0 1 := by
      rw [mem_verticalRelativeHolderSubmodule_iff]
      refine ⟨fun _ ↦ rfl, rfl, 1, zero_lt_one, fun y ↦ ?_⟩
      simp only [g, ψc, Prod.norm_def, norm_zero, Prod.dist_eq, Complex.dist_eq, sub_zero,
        zero_sub, norm_neg, Real.rpow_one, one_mul,
        max_eq_right (norm_nonneg y), max_eq_left (norm_nonneg y), le_rfl]
    refine ⟨πc, ψc, g, fun _ ↦ rfl,
      fun h ↦ by have := congrArg Prod.snd (congrFun h 1); simp [g] at this,
      hg, (verticalRelativeHolderSubmodule πc ψc 0 1).smul_mem Complex.I hg⟩

end IntrinsicHolderConeAndSubmodule

end Papers.arxiv_2301_01735
