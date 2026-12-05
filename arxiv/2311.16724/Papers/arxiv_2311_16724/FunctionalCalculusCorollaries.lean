module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Drnovšek, "On commutators of
   idempotents", arXiv:2311.16724v1, https://arxiv.org/abs/2311.16724v1, DOI:
   https://doi.org/10.1080/03081087.2024.2368734. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16724.BlockOperators
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Topology.FilledHull

import PaperLib.Analysis.BanachAlgebra.ExponentialSurjectivity
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Analysis.Contour.Primitive
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic
import TauCeti.Geometry.Manifold.Connected

/-!
# Functional Calculus and Spectral Radius Corollaries

This module formalizes the holomorphic functional calculus, spectral intertwining, and spectral
radius corollaries from Section 2 of Roman Drnovšek, "On commutators of idempotents"
(`arXiv:2311.16724`).

Specifically, for bounded linear operators `B : X₂ →L[ℂ] X₁` and `C : X₁ →L[ℂ] X₂` between
complex Banach spaces `X₁` and `X₂`, we prove:

* Spectral and resolvent correspondence between `B.comp C` and `C.comp B` away from `0`, and hence
  between `B.comp C + (1 / 4 : ℂ) • 1` and `C.comp B + (1 / 4 : ℂ) • 1` away from `1 / 4`.
* If `spectrum ℂ (B.comp C + (1 / 4 : ℂ) • 1)` does not separate `0` from `∞` (equivalently,
  `0 ∉ TauCeti.filledHull (spectrum ℂ (B.comp C + (1 / 4 : ℂ) • 1))`), then `B.comp C + 1/4`
  and `C.comp B + 1/4` admit intertwining square roots `S₁` and `S₂`, and hence
  `offDiagOperator B C` is a commutator of `blockIdempotent X₁ X₂` and some idempotent `Q`.
* If `spectralRadius ℂ (B.comp C) < 1 / 4`, then `spectrum ℂ (B.comp C + (1 / 4 : ℂ) • 1)` is
  contained in the open disc `Metric.ball (1 / 4 : ℂ) (1 / 4)` and hence does not separate `0` from
  `∞`, yielding the same intertwined square roots and idempotent-commutator conclusion.

## Main declarations

* `Papers.arxiv_2311_16724.mem_resolventSet_comp_iff_of_ne_zero`,
  `Papers.arxiv_2311_16724.spectrum_comp_sdiff_zero`: nonzero spectrum equality for `B.comp C`
  and `C.comp B`.
* `Papers.arxiv_2311_16724.spectrum_comp_add_quarter_subset`,
  `Papers.arxiv_2311_16724.spectrum_comp_add_quarter_sdiff_eq`: spectra of
  `B.comp C + (1 / 4 : ℂ) • 1` and `C.comp B + (1 / 4 : ℂ) • 1` differ at most at `1 / 4`.
* `Papers.arxiv_2311_16724.exists_sqrt_intertwining_of_notMem_filledHull`,
  `Papers.arxiv_2311_16724.offDiagOperator_eq_commutator_blockIdempotent_of_notMem_filledHull`:
  holomorphic functional calculus square-root construction and commutator-of-idempotents corollary
  when `0 ∉ TauCeti.filledHull (spectrum ℂ (B.comp C + (1 / 4 : ℂ) • 1))`.
* `Papers.arxiv_2311_16724.notMem_filledHull_spectrum_add_quarter_of_spectralRadius_lt`,
  `Papers.arxiv_2311_16724.exists_sqrt_intertwining_of_spectralRadius_lt`,
  `Papers.arxiv_2311_16724.offDiagOperator_eq_commutator_blockIdempotent_of_spectralRadius_lt`:
  specialization to `spectralRadius ℂ (B.comp C) < 1 / 4`.

## Source correspondence

* `main.tex` (`arXiv:2311.16724`), Section 2:
  - Corollary 2.3 (lines 190–206):
    `Papers.arxiv_2311_16724.exists_sqrt_intertwining_of_notMem_filledHull`,
    `Papers.arxiv_2311_16724.offDiagOperator_eq_commutator_blockIdempotent_of_notMem_filledHull`.
  - Corollary 2.4 (lines 208–214):
    `Papers.arxiv_2311_16724.notMem_filledHull_spectrum_add_quarter_of_spectralRadius_lt`,
    `Papers.arxiv_2311_16724.exists_sqrt_intertwining_of_spectralRadius_lt`,
    `Papers.arxiv_2311_16724.offDiagOperator_eq_commutator_blockIdempotent_of_spectralRadius_lt`.
-/

public section

namespace Papers.arxiv_2311_16724

open Bornology Complex Filter Metric Set Topology

open scoped ENNReal Real

section SpectrumAndResolvent

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]

/-- If `z ≠ 0` belongs to the resolvent set of `B.comp C`, then `z` also belongs to the resolvent
set of `C.comp B`. -/
theorem mem_resolventSet_comp_of_ne_zero (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂)
    {z : ℂ} (hz : z ≠ 0) (h : z ∈ resolventSet ℂ (B.comp C)) :
    z ∈ resolventSet ℂ (C.comp B) := by
  have hu : IsUnit (algebraMap ℂ (X₁ →L[ℂ] X₁) z - B.comp C) :=
    spectrum.mem_resolventSet_iff.mp h
  let u := hu.unit
  let R₁ : X₁ →L[ℂ] X₁ := ↑u⁻¹
  have hu_spec : (u : X₁ →L[ℂ] X₁) = z • (1 : X₁ →L[ℂ] X₁) - B.comp C := by
    rw [hu.unit_spec, Algebra.algebraMap_eq_smul_one]
  have hmul₁ : ∀ y : X₁, z • R₁ y - B (C (R₁ y)) = y := fun y ↦ by
    have hmul : (z • (1 : X₁ →L[ℂ] X₁) - B.comp C).comp R₁ = 1 := by
      rw [← hu_spec]
      exact u.mul_inv
    simpa [sub_apply] using DFunLike.congr_fun hmul y
  have hmul₂ : ∀ y : X₁, R₁ (z • y - B (C y)) = y := fun y ↦ by
    have hmul : R₁.comp (z • (1 : X₁ →L[ℂ] X₁) - B.comp C) = 1 := by
      rw [← hu_spec]
      exact u.inv_mul
    simpa [sub_apply] using DFunLike.congr_fun hmul y
  let R₂ : X₂ →L[ℂ] X₂ := z⁻¹ • (1 + C.comp (R₁.comp B))
  have hR₂_right : (algebraMap ℂ (X₂ →L[ℂ] X₂) z - C.comp B) * R₂ = 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext x
    change z • R₂ x - C (B (R₂ x)) = x
    have hBC : B (C (R₁ (B x))) = z • R₁ (B x) - B x := by
      calc
        B (C (R₁ (B x))) = z • R₁ (B x) - (z • R₁ (B x) - B (C (R₁ (B x)))) := by abel
        _ = z • R₁ (B x) - B x := by rw [hmul₁ (B x)]
    have h1 : z • R₂ x = x + C (R₁ (B x)) := by
      simp only [R₂, smul_apply, add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply]
      rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
    have h2 : C (B (R₂ x)) = C (R₁ (B x)) := by
      simp only [R₂, smul_apply, add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
        map_smul, map_add]
      rw [hBC, map_sub, map_smul, add_sub_cancel, smul_smul, inv_mul_cancel₀ hz, one_smul]
    rw [h1, h2, add_sub_cancel_right]
  have hR₂_left : R₂ * (algebraMap ℂ (X₂ →L[ℂ] X₂) z - C.comp B) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext x
    change R₂ (z • x - C (B x)) = x
    have hR₁B : R₁ (B (z • x - C (B x))) = B x := by
      rw [map_sub, map_smul]
      exact hmul₂ (B x)
    simp only [R₂, smul_apply, add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply]
    rw [hR₁B, sub_add_cancel, smul_smul, inv_mul_cancel₀ hz, one_smul]
  exact spectrum.mem_resolventSet_iff.mpr
    ⟨⟨algebraMap ℂ (X₂ →L[ℂ] X₂) z - C.comp B, R₂, hR₂_right, hR₂_left⟩, rfl⟩

/-- Away from `0`, `B.comp C` and `C.comp B` have the same resolvent set. -/
theorem mem_resolventSet_comp_iff_of_ne_zero (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂)
    {z : ℂ} (hz : z ≠ 0) :
    z ∈ resolventSet ℂ (B.comp C) ↔ z ∈ resolventSet ℂ (C.comp B) :=
  ⟨mem_resolventSet_comp_of_ne_zero B C hz, mem_resolventSet_comp_of_ne_zero C B hz⟩

/-- Away from `0`, `B.comp C` and `C.comp B` have the same spectrum. -/
theorem spectrum_comp_sdiff_zero (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂) :
    spectrum ℂ (B.comp C) \ {0} = spectrum ℂ (C.comp B) \ {0} := by
  ext z
  simp only [Set.mem_sdiff, mem_singleton_iff, spectrum.mem_iff]
  constructor
  · rintro ⟨hzB, hz0⟩
    exact ⟨fun h ↦ hzB ((mem_resolventSet_comp_iff_of_ne_zero B C hz0).mpr h), hz0⟩
  · rintro ⟨hzC, hz0⟩
    exact ⟨fun h ↦ hzC ((mem_resolventSet_comp_iff_of_ne_zero B C hz0).mp h), hz0⟩

/-- Shifting an algebra element by `c • 1` shifts its resolvent set by `c`. -/
theorem mem_resolventSet_add_smul_one_iff {A : Type*} [Ring A] [Algebra ℂ A] (a : A) (c z : ℂ) :
    z ∈ resolventSet ℂ (a + c • (1 : A)) ↔ z - c ∈ resolventSet ℂ a := by
  have heq : algebraMap ℂ A z - (a + c • (1 : A)) = algebraMap ℂ A (z - c) - a := by
    rw [map_sub, Algebra.algebraMap_eq_smul_one c]
    abel
  simp only [spectrum.mem_resolventSet_iff, heq]

/-- Shifting an algebra element by `c • 1` shifts its spectrum by `c`. -/
theorem mem_spectrum_add_smul_one_iff {A : Type*} [Ring A] [Algebra ℂ A] (a : A) (c z : ℂ) :
    z ∈ spectrum ℂ (a + c • (1 : A)) ↔ z - c ∈ spectrum ℂ a := by
  have heq : algebraMap ℂ A z - (a + c • (1 : A)) = algebraMap ℂ A (z - c) - a := by
    rw [map_sub, Algebra.algebraMap_eq_smul_one c]
    abel
  simp only [spectrum.mem_iff, heq]

/-- The spectra of `B.comp C + (1 / 4 : ℂ) • 1` and `C.comp B + (1 / 4 : ℂ) • 1` agree outside
`1 / 4`. -/
theorem spectrum_comp_add_quarter_sdiff_eq (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂) :
    spectrum ℂ (B.comp C + (1 / 4 : ℂ) • 1) \ {1 / 4} =
      spectrum ℂ (C.comp B + (1 / 4 : ℂ) • 1) \ {1 / 4} := by
  ext z
  simp only [Set.mem_sdiff, mem_singleton_iff, mem_spectrum_add_smul_one_iff]
  constructor
  · rintro ⟨hzB, hz4⟩
    have hsub : z - 1 / 4 ≠ 0 := sub_ne_zero.mpr hz4
    have hmem : z - 1 / 4 ∈ spectrum ℂ (B.comp C) \ {0} := ⟨hzB, hsub⟩
    rw [spectrum_comp_sdiff_zero] at hmem
    exact ⟨hmem.1, hz4⟩
  · rintro ⟨hzC, hz4⟩
    have hsub : z - 1 / 4 ≠ 0 := sub_ne_zero.mpr hz4
    have hmem : z - 1 / 4 ∈ spectrum ℂ (C.comp B) \ {0} := ⟨hzC, hsub⟩
    rw [← spectrum_comp_sdiff_zero] at hmem
    exact ⟨hmem.1, hz4⟩

/-- The spectrum of `C.comp B + (1 / 4 : ℂ) • 1` is contained in
`spectrum ℂ (B.comp C + (1 / 4 : ℂ) • 1) ∪ {1 / 4}`. -/
theorem spectrum_comp_add_quarter_subset (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂) :
    spectrum ℂ (C.comp B + (1 / 4 : ℂ) • 1) ⊆
      spectrum ℂ (B.comp C + (1 / 4 : ℂ) • 1) ∪ {1 / 4} := by
  intro z hz
  by_cases hz4 : z = 1 / 4
  · exact Or.inr hz4
  · left
    have hmem : z ∈ spectrum ℂ (C.comp B + (1 / 4 : ℂ) • 1) \ {1 / 4} := ⟨hz, hz4⟩
    rw [← spectrum_comp_add_quarter_sdiff_eq] at hmem
    exact hmem.1

/-- If `A₁.comp B = B.comp A₂`, then `B` intertwines the resolvents of `A₂` and `A₁` at any
point in both resolvent sets. -/
theorem comp_resolvent_eq_resolvent_comp {A₁ : X₁ →L[ℂ] X₁} {A₂ : X₂ →L[ℂ] X₂}
    (B : X₂ →L[ℂ] X₁) (hAB : A₁.comp B = B.comp A₂) {z : ℂ}
    (hz₁ : z ∈ resolventSet ℂ A₁) (hz₂ : z ∈ resolventSet ℂ A₂) :
    B.comp (resolvent A₂ z) = (resolvent A₁ z).comp B := by
  let R₁ := resolvent A₁ z
  let R₂ := resolvent A₂ z
  have hL : R₁.comp (algebraMap ℂ (X₁ →L[ℂ] X₁) z - A₁) = 1 :=
    Ring.inverse_mul_cancel _ (spectrum.mem_resolventSet_iff.mp hz₁)
  have hR : (algebraMap ℂ (X₂ →L[ℂ] X₂) z - A₂).comp R₂ = 1 :=
    Ring.mul_inverse_cancel _ (spectrum.mem_resolventSet_iff.mp hz₂)
  have hinter : (algebraMap ℂ (X₁ →L[ℂ] X₁) z - A₁).comp B =
      B.comp (algebraMap ℂ (X₂ →L[ℂ] X₂) z - A₂) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext x
    have hABx : A₁ (B x) = B (A₂ x) := DFunLike.congr_fun hAB x
    simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, one_apply_eq_self,
      map_sub, map_smul, hABx]
  calc
    B.comp R₂ = (1 : X₁ →L[ℂ] X₁).comp (B.comp R₂) := (ContinuousLinearMap.id_comp _).symm
    _ = (R₁.comp (algebraMap ℂ (X₁ →L[ℂ] X₁) z - A₁)).comp (B.comp R₂) := by rw [hL]
    _ = R₁.comp (((algebraMap ℂ (X₁ →L[ℂ] X₁) z - A₁).comp B).comp R₂) := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = R₁.comp ((B.comp (algebraMap ℂ (X₂ →L[ℂ] X₂) z - A₂)).comp R₂) := by rw [hinter]
    _ = R₁.comp (B.comp ((algebraMap ℂ (X₂ →L[ℂ] X₂) z - A₂).comp R₂)) := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = R₁.comp (B.comp (ContinuousLinearMap.id ℂ X₂)) := by rw [hR]; rfl
    _ = R₁.comp B := by rw [ContinuousLinearMap.comp_id]

end SpectrumAndResolvent

section PlanarHull

/-- If a closed subset `K ⊆ ℂ` does not separate `0` from `∞`, then neither does `K ∪ {1 / 4}`. -/
theorem notMem_filledHull_union_quarter {K : Set ℂ} (hKc : IsClosed K)
    (h0 : (0 : ℂ) ∉ TauCeti.filledHull K) :
    (0 : ℂ) ∉ TauCeti.filledHull (K ∪ {(1 / 4 : ℂ)}) := by
  have h0K : (0 : ℂ) ∈ Kᶜ := fun h ↦ h0 (TauCeti.subset_filledHull h)
  have hC_open : IsOpen (connectedComponentIn Kᶜ (0 : ℂ)) :=
    hKc.isOpen_compl.connectedComponentIn
  have hrank : 1 < Module.rank ℝ ℂ := by
    simp [Complex.rank_real_complex]
  have hpre : IsPreconnected (connectedComponentIn Kᶜ (0 : ℂ) \ {(1 / 4 : ℂ)}) :=
    TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank hrank hC_open
      isPreconnected_connectedComponentIn isClosed_singleton
      (Set.Subsingleton.isDiscrete Set.subsingleton_singleton)
  have h0mem : (0 : ℂ) ∈ connectedComponentIn Kᶜ (0 : ℂ) \ {(1 / 4 : ℂ)} :=
    ⟨mem_connectedComponentIn h0K, by norm_num⟩
  have hsub : connectedComponentIn Kᶜ (0 : ℂ) \ {(1 / 4 : ℂ)} ⊆ (K ∪ {(1 / 4 : ℂ)})ᶜ := by
    rintro z ⟨hzC, hz4⟩ (hzK | hz4')
    · exact connectedComponentIn_subset Kᶜ 0 hzC hzK
    · exact hz4 hz4'
  have hcc : connectedComponentIn Kᶜ (0 : ℂ) \ {(1 / 4 : ℂ)} ⊆
      connectedComponentIn (K ∪ {(1 / 4 : ℂ)})ᶜ (0 : ℂ) :=
    hpre.subset_connectedComponentIn h0mem hsub
  intro h0'
  have hbdd_sdiff : IsBounded (connectedComponentIn Kᶜ (0 : ℂ) \ {(1 / 4 : ℂ)}) :=
    (TauCeti.mem_filledHull_iff.mp h0').subset hcc
  have hcover : connectedComponentIn Kᶜ (0 : ℂ) ⊆
      (connectedComponentIn Kᶜ (0 : ℂ) \ {(1 / 4 : ℂ)}) ∪ {(1 / 4 : ℂ)} := by
    intro z hz
    by_cases hz4 : z = 1 / 4
    · exact Or.inr hz4
    · exact Or.inl ⟨hz, hz4⟩
  have hbdd : IsBounded (connectedComponentIn Kᶜ (0 : ℂ)) :=
    (hbdd_sdiff.union isBounded_singleton).subset hcover
  exact h0 (TauCeti.mem_filledHull_iff.mpr hbdd)

/-- A closed bounded set `K ⊆ ℂ` with `0 ∉ TauCeti.filledHull K` lies in an open set `U` whose
complement is connected and unbounded, avoiding `0`. -/
private theorem exists_opens_notMem_zero_filledHull_subset {K : Set ℂ} (hKc : IsClosed K)
    (hKb : IsBounded K) (h0 : (0 : ℂ) ∉ TauCeti.filledHull K) :
    ∃ U : TopologicalSpace.Opens ℂ,
      (0 : ℂ) ∉ (U : Set ℂ) ∧ TauCeti.filledHull (U : Set ℂ) ⊆ U ∧ K ⊆ U := by
  obtain ⟨φ, hφc, hφ0, hφK, hφ_lim⟩ :=
    Complex.exists_continuousOn_ray_avoiding_of_notMem_filledHull hKc hKb h0
  rw [← tendsto_norm_atTop_iff_cobounded] at hφ_lim
  let R : Set ℂ := φ '' Set.Ici 0
  have hR_closed : IsClosed R := by
    rw [← isSeqClosed_iff_isClosed]
    intro u w hu hw
    choose t ht0 htu using hu
    obtain ⟨C, hC⟩ := hw.cauchySeq.isBounded_range.subset_closedBall 0
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hφ_lim.eventually_gt_atTop C)
    let T := max T₀ 0
    have ht_mem : ∀ n, t n ∈ Set.Icc 0 T := fun n ↦ by
      refine ⟨ht0 n, ?_⟩
      by_contra hgt
      rw [not_le] at hgt
      have hnorm_gt : C < ‖φ (t n)‖ := hT₀ (t n) ((le_max_left T₀ 0).trans hgt.le)
      have hnorm_le : ‖φ (t n)‖ ≤ C := by
        have hmem := hC ⟨n, rfl⟩
        simpa [mem_closedBall_zero_iff, htu n] using hmem
      exact hnorm_gt.not_ge hnorm_le
    obtain ⟨t₀, ht₀, ψ, hψ_mono, ht_lim⟩ := isCompact_Icc.tendsto_subseq ht_mem
    have ht_within : Tendsto (t ∘ ψ) atTop (𝓝[Set.Ici 0] t₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
        (Eventually.of_forall fun k ↦ ht0 (ψ k))
    have hφ_lim' : Tendsto (fun k ↦ φ (t (ψ k))) atTop (𝓝 (φ t₀)) :=
      (hφc t₀ ht₀.1).tendsto.comp ht_within
    have hu_lim : Tendsto (fun k ↦ φ (t (ψ k))) atTop (𝓝 w) :=
      (hw.comp hψ_mono.tendsto_atTop).congr fun k ↦ (htu (ψ k)).symm
    have hw_eq : w = φ t₀ := tendsto_nhds_unique hu_lim hφ_lim'
    exact ⟨t₀, ht₀.1, hw_eq.symm⟩
  have hR_unbdd : ¬ IsBounded R := by
    intro hRb
    obtain ⟨C, hC⟩ := hRb.subset_closedBall 0
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hφ_lim.eventually_gt_atTop C)
    let T := max T₀ 0
    have hnorm_gt : C < ‖φ T‖ := hT₀ T (le_max_left T₀ 0)
    have hnorm_le : ‖φ T‖ ≤ C := by
      simpa [mem_closedBall_zero_iff] using hC ⟨T, le_max_right T₀ 0, rfl⟩
    exact hnorm_gt.not_ge hnorm_le
  have hR_pre : IsPreconnected R := isPreconnected_Ici.image φ hφc
  let U : TopologicalSpace.Opens ℂ := ⟨Rᶜ, hR_closed.isOpen_compl⟩
  refine ⟨U, ?_, ?_, ?_⟩
  · simp only [U, TopologicalSpace.Opens.coe_mk, mem_compl_iff, not_not]
    exact ⟨0, le_rfl, hφ0⟩
  · have hcompl : (U : Set ℂ)ᶜ = R := compl_compl R
    rw [TauCeti.filledHull_eq_self (hcompl ▸ hR_pre) (hcompl ▸ hR_unbdd)]
  · intro z hz ⟨t, ht, htz⟩
    exact hφK t ht (htz ▸ hz)

/-- Any subset `K ⊆ Metric.ball (1 / 4 : ℂ) (1 / 4)` does not separate `0` from `∞`. -/
theorem notMem_filledHull_of_subset_ball_quarter {K : Set ℂ}
    (hK : K ⊆ Metric.ball (1 / 4 : ℂ) (1 / 4)) :
    (0 : ℂ) ∉ TauCeti.filledHull K := by
  let ray : Set ℂ := (fun t : ℝ ↦ (-t : ℂ)) '' Set.Ici 0
  have h0ray : (0 : ℂ) ∈ ray := ⟨0, le_rfl, by simp⟩
  have hray_compl : ray ⊆ Kᶜ := by
    rintro z ⟨t, ht, rfl⟩ hzK
    have hball : dist (-t : ℂ) (1 / 4 : ℂ) < 1 / 4 := hK hzK
    have hdist : dist (-t : ℂ) (1 / 4 : ℂ) = t + 1 / 4 := by
      have hcast : (-t : ℂ) - (1 / 4 : ℂ) = ((-t - 1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [Complex.dist_eq, hcast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [mem_Ici.mp ht])]
      ring
    linarith [mem_Ici.mp ht]
  have hray_pre : IsPreconnected ray :=
    isPreconnected_Ici.image (fun t : ℝ ↦ (-t : ℂ)) (Continuous.continuousOn (by fun_prop))
  have hcc : ray ⊆ connectedComponentIn Kᶜ (0 : ℂ) :=
    hray_pre.subset_connectedComponentIn h0ray hray_compl
  intro h0
  obtain ⟨C, hC⟩ := ((TauCeti.mem_filledHull_iff.mp h0).subset hcc).subset_closedBall 0
  let t : ℝ := max C 0 + 1
  have ht0 : 0 ≤ t := by positivity
  have hnorm_le : ‖(-t : ℂ)‖ ≤ C := by
    simpa [mem_closedBall_zero_iff] using hC ⟨t, ht0, rfl⟩
  have hnorm_eq : ‖(-t : ℂ)‖ = t := by
    have hcast : (-t : ℂ) = ((-t : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0]
  linarith [le_max_left C 0]

end PlanarHull

section MainCorollaries

/-- If `a` is an element of a complex normed algebra with `spectralRadius ℂ a < 1 / 4`, then
`spectrum ℂ (a + (1 / 4 : ℂ) • 1)` lies in `Metric.ball (1 / 4 : ℂ) (1 / 4)` and therefore does
not separate `0` from `∞`. -/
theorem notMem_filledHull_spectrum_add_quarter_of_spectralRadius_lt {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] (a : A) (hr : spectralRadius ℂ a < 1 / 4) :
    (0 : ℂ) ∉ TauCeti.filledHull (spectrum ℂ (a + (1 / 4 : ℂ) • 1)) := by
  refine notMem_filledHull_of_subset_ball_quarter fun w hw ↦ ?_
  rw [mem_spectrum_add_smul_one_iff] at hw
  have hle : (‖w - 1 / 4‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ a := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ a) ↦ (‖k‖₊ : ℝ≥0∞)) (w - 1 / 4) hw
  have hlt_enn : (‖w - 1 / 4‖₊ : ℝ≥0∞) < 1 / 4 := hle.trans_lt hr
  have hfin : (1 / 4 : ℝ≥0∞) ≠ ⊤ := by simp
  have hlt : ‖w - 1 / 4‖ < (1 / 4 : ℝ) := by
    have htoReal := ENNReal.toReal_strict_mono hfin hlt_enn
    simpa [ENNReal.toReal_div] using htoReal
  simpa [Metric.mem_ball, Complex.dist_eq] using hlt

/-- **Holomorphic functional calculus square-root construction**: if `B : X₂ →L[ℂ] X₁` and
`C : X₁ →L[ℂ] X₂` are bounded linear operators between complex Banach spaces such that
`spectrum ℂ (B.comp C + (1 / 4 : ℂ) • 1)` does not separate `0` from `∞`, then
`B.comp C + (1 / 4 : ℂ) • 1` and `C.comp B + (1 / 4 : ℂ) • 1` admit square roots `S₁` and `S₂`
satisfying `S₁.comp B = B.comp S₂` and `S₂.comp C = C.comp S₁`. -/
theorem exists_sqrt_intertwining_of_notMem_filledHull
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂)
    (hsep : (0 : ℂ) ∉ TauCeti.filledHull (spectrum ℂ (B.comp C + (1 / 4 : ℂ) • 1))) :
    ∃ (S₁ : X₁ →L[ℂ] X₁) (S₂ : X₂ →L[ℂ] X₂),
      S₁ ^ 2 = B.comp C + (1 / 4 : ℂ) • 1 ∧
      S₂ ^ 2 = C.comp B + (1 / 4 : ℂ) • 1 ∧
      S₁.comp B = B.comp S₂ ∧
      S₂.comp C = C.comp S₁ := by
  let A₁ : X₁ →L[ℂ] X₁ := B.comp C + (1 / 4 : ℂ) • 1
  let A₂ : X₂ →L[ℂ] X₂ := C.comp B + (1 / 4 : ℂ) • 1
  let K : Set ℂ := spectrum ℂ A₁ ∪ {1 / 4}
  have hKc : IsClosed K := (spectrum.isClosed A₁).union isClosed_singleton
  have hKb : IsBounded K := (spectrum.isBounded A₁).union isBounded_singleton
  have h0K : (0 : ℂ) ∉ TauCeti.filledHull K :=
    notMem_filledHull_union_quarter (spectrum.isClosed A₁) hsep
  obtain ⟨U, h0U, hUf, hKU⟩ := exists_opens_notMem_zero_filledHull_subset hKc hKb h0K
  have hA₁U : spectrum ℂ A₁ ⊆ U := (subset_union_left).trans hKU
  have hA₂U : spectrum ℂ A₂ ⊆ U :=
    (spectrum_comp_add_quarter_subset B C).trans hKU
  have h0_img : (0 : ℂ) ∉ id '' (U : Set ℂ) := by
    simpa [Set.image_id] using h0U
  obtain ⟨f, hf_diff, hf_sq⟩ := TauCeti.Contour.exists_differentiableOn_pow_eq_of_filledHull_subset
    U.isOpen hUf differentiableOn_id h0_img two_ne_zero
  let g := TauCeti.HolomorphicFunctions.of U f hf_diff
  let S₁ : X₁ →L[ℂ] X₁ := TauCeti.holomorphicCalculusOn A₁ U hA₁U g
  let S₂ : X₂ →L[ℂ] X₂ := TauCeti.holomorphicCalculusOn A₂ U hA₂U g
  have hg_sq : g ^ 2 = TauCeti.HolomorphicFunctions.of U id differentiableOn_id := by
    apply Subtype.ext
    ext z
    simpa [g] using hf_sq z.property
  have hS₁_sq : S₁ ^ 2 = A₁ := by
    dsimp only [S₁]
    rw [← map_pow, hg_sq, TauCeti.holomorphicCalculusOn_id]
  have hS₂_sq : S₂ ^ 2 = A₂ := by
    dsimp only [S₂]
    rw [← map_pow, hg_sq, TauCeti.holomorphicCalculusOn_id]
  have hK₁₂_compact : IsCompact (spectrum ℂ A₁ ∪ spectrum ℂ A₂) :=
    (spectrum.isCompact A₁).union (spectrum.isCompact A₂)
  obtain ⟨Γ, hΓ_in, hΓ_null, hΓ_wind⟩ :=
    hK₁₂_compact.exists_cycle_windingNumber_eq_one U.isOpen (union_subset hA₁U hA₂U)
  have hΓ₁_in : Γ.IsIn ((U : Set ℂ) \ spectrum ℂ A₁) :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
      ⟨(TauCeti.Contour.Cycle.isIn_iff.mp hΓ_in hz).1,
        fun h ↦ (TauCeti.Contour.Cycle.isIn_iff.mp hΓ_in hz).2 (Or.inl h)⟩
  have hΓ₂_in : Γ.IsIn ((U : Set ℂ) \ spectrum ℂ A₂) :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
      ⟨(TauCeti.Contour.Cycle.isIn_iff.mp hΓ_in hz).1,
        fun h ↦ (TauCeti.Contour.Cycle.isIn_iff.mp hΓ_in hz).2 (Or.inr h)⟩
  have hS₁_int : S₁ = (2 * π * I)⁻¹ •
      TauCeti.Contour.Cycle.integral
        (fun z ↦ TauCeti.HolomorphicFunctions.extend g z • resolvent A₁ z) Γ :=
    TauCeti.holomorphicCalculusOn_eq_integral A₁ U hA₁U g Γ hΓ₁_in hΓ_null
      fun z hz ↦ hΓ_wind z (Or.inl hz)
  have hS₂_int : S₂ = (2 * π * I)⁻¹ •
      TauCeti.Contour.Cycle.integral
        (fun z ↦ TauCeti.HolomorphicFunctions.extend g z • resolvent A₂ z) Γ :=
    TauCeti.holomorphicCalculusOn_eq_integral A₂ U hA₂U g Γ hΓ₂_in hΓ_null
      fun z hz ↦ hΓ_wind z (Or.inr hz)
  have hres_cont₁ : ContinuousOn (fun z ↦
      TauCeti.HolomorphicFunctions.extend g z • resolvent A₁ z)
      (TauCeti.Contour.Cycle.trace Γ) :=
    ((TauCeti.HolomorphicFunctions.differentiableOn_extend g).continuousOn.mono
      fun _ hz ↦ (TauCeti.Contour.Cycle.isIn_iff.mp hΓ₁_in hz).1).smul
      (TauCeti.Contour.Cycle.continuousOn_resolvent
        (TauCeti.Contour.Cycle.isIn_iff.mpr fun _ hz ↦
          spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ₁_in hz).2))
  have hres_cont₂ : ContinuousOn (fun z ↦
      TauCeti.HolomorphicFunctions.extend g z • resolvent A₂ z)
      (TauCeti.Contour.Cycle.trace Γ) :=
    ((TauCeti.HolomorphicFunctions.differentiableOn_extend g).continuousOn.mono
      fun _ hz ↦ (TauCeti.Contour.Cycle.isIn_iff.mp hΓ₂_in hz).1).smul
      (TauCeti.Contour.Cycle.continuousOn_resolvent
        (TauCeti.Contour.Cycle.isIn_iff.mpr fun _ hz ↦
          spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ₂_in hz).2))
  have hA₁B : A₁.comp B = B.comp A₂ := by
    ext x
    simp [A₁, A₂]
  have hCA₁ : A₂.comp C = C.comp A₁ := by
    ext x
    simp [A₁, A₂]
  have hS₁B : S₁.comp B = B.comp S₂ := by
    let L₁ : (X₁ →L[ℂ] X₁) →L[ℂ] (X₂ →L[ℂ] X₁) :=
      (ContinuousLinearMap.compL ℂ X₂ X₁ X₁).flip B
    let L₂ : (X₂ →L[ℂ] X₂) →L[ℂ] (X₂ →L[ℂ] X₁) :=
      ContinuousLinearMap.compL ℂ X₂ X₂ X₁ B
    have h1 := TauCeti.Contour.Cycle.integral_comp_comm
      (f := fun z ↦ TauCeti.HolomorphicFunctions.extend g z • resolvent A₁ z)
      (fun _ ↦ TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support hres_cont₁) L₁
    have h2 := TauCeti.Contour.Cycle.integral_comp_comm
      (f := fun z ↦ TauCeti.HolomorphicFunctions.extend g z • resolvent A₂ z)
      (fun _ ↦ TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support hres_cont₂) L₂
    have hcongr :
        TauCeti.Contour.Cycle.integral
          (fun z ↦ L₁ (TauCeti.HolomorphicFunctions.extend g z • resolvent A₁ z)) Γ =
        TauCeti.Contour.Cycle.integral
          (fun z ↦ L₂ (TauCeti.HolomorphicFunctions.extend g z • resolvent A₂ z)) Γ := by
      refine TauCeti.Contour.Cycle.integral_congr fun z hz ↦ ?_
      have hz₁ : z ∈ resolventSet ℂ A₁ :=
        spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ₁_in hz).2
      have hz₂ : z ∈ resolventSet ℂ A₂ :=
        spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ₂_in hz).2
      simp only [L₁, L₂, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
        map_smul]
      rw [comp_resolvent_eq_resolvent_comp B hA₁B hz₁ hz₂]
    change L₁ S₁ = L₂ S₂
    rw [hS₁_int, hS₂_int, map_smul, map_smul, ← h1, ← h2, hcongr]
  have hS₂C : S₂.comp C = C.comp S₁ := by
    let L₁ : (X₂ →L[ℂ] X₂) →L[ℂ] (X₁ →L[ℂ] X₂) :=
      (ContinuousLinearMap.compL ℂ X₁ X₂ X₂).flip C
    let L₂ : (X₁ →L[ℂ] X₁) →L[ℂ] (X₁ →L[ℂ] X₂) :=
      ContinuousLinearMap.compL ℂ X₁ X₁ X₂ C
    have h1 := TauCeti.Contour.Cycle.integral_comp_comm
      (f := fun z ↦ TauCeti.HolomorphicFunctions.extend g z • resolvent A₂ z)
      (fun _ ↦ TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support hres_cont₂) L₁
    have h2 := TauCeti.Contour.Cycle.integral_comp_comm
      (f := fun z ↦ TauCeti.HolomorphicFunctions.extend g z • resolvent A₁ z)
      (fun _ ↦ TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support hres_cont₁) L₂
    have hcongr :
        TauCeti.Contour.Cycle.integral
          (fun z ↦ L₁ (TauCeti.HolomorphicFunctions.extend g z • resolvent A₂ z)) Γ =
        TauCeti.Contour.Cycle.integral
          (fun z ↦ L₂ (TauCeti.HolomorphicFunctions.extend g z • resolvent A₁ z)) Γ := by
      refine TauCeti.Contour.Cycle.integral_congr fun z hz ↦ ?_
      have hz₁ : z ∈ resolventSet ℂ A₁ :=
        spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ₁_in hz).2
      have hz₂ : z ∈ resolventSet ℂ A₂ :=
        spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ₂_in hz).2
      simp only [L₁, L₂, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
        map_smul]
      rw [comp_resolvent_eq_resolvent_comp C hCA₁ hz₂ hz₁]
    change L₁ S₂ = L₂ S₁
    rw [hS₂_int, hS₁_int, map_smul, map_smul, ← h1, ← h2, hcongr]
  exact ⟨S₁, S₂, hS₁_sq, hS₂_sq, hS₁B, hS₂C⟩

/-- **Spectral radius square-root construction**: if `B : X₂ →L[ℂ] X₁` and `C : X₁ →L[ℂ] X₂` are
bounded linear operators between complex Banach spaces with `spectralRadius ℂ (B.comp C) < 1 / 4`,
then `B.comp C + (1 / 4 : ℂ) • 1` and `C.comp B + (1 / 4 : ℂ) • 1` admit square roots `S₁` and `S₂`
satisfying `S₁.comp B = B.comp S₂` and `S₂.comp C = C.comp S₁`. -/
theorem exists_sqrt_intertwining_of_spectralRadius_lt
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂)
    (hr : spectralRadius ℂ (B.comp C) < 1 / 4) :
    ∃ (S₁ : X₁ →L[ℂ] X₁) (S₂ : X₂ →L[ℂ] X₂),
      S₁ ^ 2 = B.comp C + (1 / 4 : ℂ) • 1 ∧
      S₂ ^ 2 = C.comp B + (1 / 4 : ℂ) • 1 ∧
      S₁.comp B = B.comp S₂ ∧
      S₂.comp C = C.comp S₁ :=
  exists_sqrt_intertwining_of_notMem_filledHull B C
    (notMem_filledHull_spectrum_add_quarter_of_spectralRadius_lt (B.comp C) hr)

/-- If `offDiagOperator B C` is an off-diagonal bounded linear operator on `X₁ × X₂` (where
`X₁` and `X₂` are complex Banach spaces) such that `spectrum ℂ (B.comp C + (1 / 4 : ℂ) • 1)`
does not separate `0` from `∞`, then `offDiagOperator B C` is a commutator of
`blockIdempotent X₁ X₂` and some idempotent operator `Q`. -/
theorem offDiagOperator_eq_commutator_blockIdempotent_of_notMem_filledHull
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂)
    (hsep : (0 : ℂ) ∉ TauCeti.filledHull (spectrum ℂ (B.comp C + (1 / 4 : ℂ) • 1))) :
    ∃ Q : (X₁ × X₂) →L[ℂ] (X₁ × X₂), IsIdempotentElem Q ∧
      offDiagOperator B C =
        blockIdempotent X₁ X₂ * Q - Q * blockIdempotent X₁ X₂ :=
  (offDiagOperator_eq_commutator_blockIdempotent_iff B C).mpr
    (exists_sqrt_intertwining_of_notMem_filledHull B C hsep)

/-- If `offDiagOperator B C` is an off-diagonal bounded linear operator on `X₁ × X₂` (where
`X₁` and `X₂` are complex Banach spaces) with `spectralRadius ℂ (B.comp C) < 1 / 4`, then
`offDiagOperator B C` is a commutator of `blockIdempotent X₁ X₂` and some idempotent
operator `Q`. -/
theorem offDiagOperator_eq_commutator_blockIdempotent_of_spectralRadius_lt
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂)
    (hr : spectralRadius ℂ (B.comp C) < 1 / 4) :
    ∃ Q : (X₁ × X₂) →L[ℂ] (X₁ × X₂), IsIdempotentElem Q ∧
      offDiagOperator B C =
        blockIdempotent X₁ X₂ * Q - Q * blockIdempotent X₁ X₂ :=
  (offDiagOperator_eq_commutator_blockIdempotent_iff B C).mpr
    (exists_sqrt_intertwining_of_spectralRadius_lt B C hr)

end MainCorollaries

end Papers.arxiv_2311_16724
