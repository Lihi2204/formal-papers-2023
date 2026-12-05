module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, "Local weighted topological
   pressure", arXiv:2307.08021, https://arxiv.org/abs/2307.08021, DOI:
   https://doi.org/10.1063/5.0195440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.CoverFactorInvariance
public import Papers.arxiv_2307_08021.BasicProperties

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.WeightedBlock
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Weighted Open-Cover Entropy and Measure-Theoretic Supremum Identities

Formalization of the open-cover approximation lemma and the open-cover supremum formulas for
weighted Kolmogorov–Sinai entropy under standard Lean axioms, following Section 4 of Fangzhou Cai,
*Local weighted topological pressure*, `arXiv:2307.08021` (J. Math. Phys. 2024).

## Main declarations

- `Papers.arxiv_2307_08021.exists_openCover_condPartitionEntropy_preimage_lt`:
  open-cover approximation of pulled-back finite measurable partitions with arbitrarily small
  conditional entropy $H_\mu(T^{-j}\pi^{-1}\alpha \mid \beta) < \varepsilon$ (Lemma 4.10).
- `Papers.arxiv_2307_08021.limsup_weightedCoverStaticEntropy_div_le_tail`,
  `Papers.arxiv_2307_08021.weighted_romagnoliOpenCoverEntropy_tailCoverJoin_le`,
  `Papers.arxiv_2307_08021.weightedKolmogorovSinaiEntropy_eq_iSup_limsup_and_liminf`,
  `Papers.arxiv_2307_08021.weightedKolmogorovSinaiEntropy_real_eq_iSup_limsup_and_liminf`:
  upper bounds and three-way open-cover supremum identities for weighted Kolmogorov–Sinai
  entropy (Theorem 4.11).
- `Papers.arxiv_2307_08021.iSup_weighted_romagnoliOpenCoverEntropy_tailCoverJoin_eq`:
  supremum of weighted Romagnoli tail-cover entropies equals weighted Kolmogorov–Sinai entropy
  (Corollary 4.12).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.08021`):
- Lines 690–700 (Lemma 4.10):
  `exists_openCover_condPartitionEntropy_preimage_lt`.
- Lines 703–752 (Theorem 4.11):
  `limsup_weightedCoverStaticEntropy_div_le_tail`,
  `weighted_romagnoliOpenCoverEntropy_tailCoverJoin_le`,
  `weightedKolmogorovSinaiEntropy_eq_iSup_limsup_and_liminf`,
  `weightedKolmogorovSinaiEntropy_real_eq_iSup_limsup_and_liminf`.
- Lines 753–755 (Corollary 4.12):
  `iSup_weighted_romagnoliOpenCoverEntropy_tailCoverJoin_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_08021

open Dynamics Filter Finset Function MeasureTheory Set
open scoped ENNReal Topology symmDiff

universe u

/-! ### Private `EReal`, Filter, and Open-Cover Entropy Helpers -/

private lemma coe_ennreal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    ((∑ i ∈ s, f i : ℝ≥0∞) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hnot ih =>
    rw [Finset.sum_insert hnot, Finset.sum_insert hnot, EReal.coe_ennreal_add, ih]

private lemma coe_real_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hnot ih =>
    rw [Finset.sum_insert hnot, Finset.sum_insert hnot, EReal.coe_add, ih]

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hnot ih =>
    simp_rw [Finset.sum_insert hnot]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma openCoverStaticEntropy_anti_of_refinement {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {𝒞 𝒟 : Set (Set Ω)}
    (h𝒞_fin : 𝒞.Finite) (h𝒞_meas : ∀ U ∈ 𝒞, MeasurableSet U) (h𝒞_cov : IsSetCover Set.univ 𝒞)
    (href : IsCoverRefinement 𝒞 𝒟) :
    openCoverStaticEntropy μ 𝒟 ≤ openCoverStaticEntropy μ 𝒞 := by
  obtain ⟨ξ₀, hξ₀, href₀, _⟩ :=
    exists_finpartition_refining_cover_card h𝒞_fin h𝒞_meas h𝒞_cov
  conv_rhs => rw [openCoverStaticEntropy_def]
  refine le_csInf ⟨_, ξ₀, hξ₀, href₀, rfl⟩ ?_
  rintro _ ⟨ξ, hξ, hξ𝒞, rfl⟩
  exact openCoverStaticEntropy_le_partitionEntropy μ hξ (hξ𝒞.trans href)

private lemma finpartition_inf_refines_coverJoin {Ω : Type*} {𝒞 𝒟 : Set (Set Ω)}
    {ξ₁ ξ₂ : Finpartition (Set.univ : Set Ω)}
    (h₁ : IsCoverRefinement (ξ₁.parts : Set (Set Ω)) 𝒞)
    (h₂ : IsCoverRefinement (ξ₂.parts : Set (Set Ω)) 𝒟) :
    IsCoverRefinement ((ξ₁ ⊓ ξ₂).parts : Set (Set Ω)) (coverJoin 𝒞 𝒟) := by
  intro C hC
  obtain ⟨A, hA, hCA⟩ := (inf_le_left : ξ₁ ⊓ ξ₂ ≤ ξ₁) hC
  obtain ⟨B, hB, hCB⟩ := (inf_le_right : ξ₁ ⊓ ξ₂ ≤ ξ₂) hC
  obtain ⟨U, hU, hAU⟩ := h₁ A hA
  obtain ⟨V, hV, hBV⟩ := h₂ B hB
  exact ⟨U ∩ V, mem_coverJoin_iff.mpr ⟨U, hU, V, hV, rfl⟩,
    subset_inter (hCA.trans hAU) (hCB.trans hBV)⟩

private lemma openCoverStaticEntropy_coverJoin_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {𝒞 𝒟 : Set (Set Ω)}
    (h𝒞_fin : 𝒞.Finite) (h𝒞_meas : ∀ U ∈ 𝒞, MeasurableSet U) (h𝒞_cov : IsSetCover Set.univ 𝒞)
    (h𝒟_fin : 𝒟.Finite) (h𝒟_meas : ∀ V ∈ 𝒟, MeasurableSet V) (h𝒟_cov : IsSetCover Set.univ 𝒟) :
    openCoverStaticEntropy μ (coverJoin 𝒞 𝒟) ≤
      openCoverStaticEntropy μ 𝒞 + openCoverStaticEntropy μ 𝒟 := by
  have hpair (ξ₁ ξ₂ : Finpartition (Set.univ : Set Ω))
      (hξ₁ : ∀ C ∈ ξ₁.parts, MeasurableSet C)
      (href₁ : IsCoverRefinement (ξ₁.parts : Set (Set Ω)) 𝒞)
      (hξ₂ : ∀ C ∈ ξ₂.parts, MeasurableSet C)
      (href₂ : IsCoverRefinement (ξ₂.parts : Set (Set Ω)) 𝒟) :
      openCoverStaticEntropy μ (coverJoin 𝒞 𝒟) ≤
        partitionEntropy μ ξ₁ + partitionEntropy μ ξ₂ :=
    (openCoverStaticEntropy_le_partitionEntropy μ
      (fun _ hC ↦ Finpartition.measurableSet_of_mem_inf hξ₁ hξ₂ hC)
      (finpartition_inf_refines_coverJoin href₁ href₂)).trans
      (partitionEntropy_inf_le_add hξ₁ hξ₂)
  obtain ⟨ξ₁₀, hξ₁₀, href₁₀, _⟩ :=
    exists_finpartition_refining_cover_card h𝒞_fin h𝒞_meas h𝒞_cov
  obtain ⟨ξ₂₀, hξ₂₀, href₂₀, _⟩ :=
    exists_finpartition_refining_cover_card h𝒟_fin h𝒟_meas h𝒟_cov
  have h1 (ξ₁ : Finpartition (Set.univ : Set Ω)) (hξ₁ : ∀ C ∈ ξ₁.parts, MeasurableSet C)
      (href₁ : IsCoverRefinement (ξ₁.parts : Set (Set Ω)) 𝒞) :
      openCoverStaticEntropy μ (coverJoin 𝒞 𝒟) - partitionEntropy μ ξ₁ ≤
        openCoverStaticEntropy μ 𝒟 := by
    conv_rhs => rw [openCoverStaticEntropy_def]
    refine le_csInf ⟨_, ξ₂₀, hξ₂₀, href₂₀, rfl⟩ ?_
    rintro _ ⟨ξ₂, hξ₂, href₂, rfl⟩
    linarith [hpair ξ₁ ξ₂ hξ₁ href₁ hξ₂ href₂]
  have h2 : openCoverStaticEntropy μ (coverJoin 𝒞 𝒟) - openCoverStaticEntropy μ 𝒟 ≤
      openCoverStaticEntropy μ 𝒞 := by
    conv_rhs => rw [openCoverStaticEntropy_def]
    refine le_csInf ⟨_, ξ₁₀, hξ₁₀, href₁₀, rfl⟩ ?_
    rintro _ ⟨ξ₁, hξ₁, href₁, rfl⟩
    linarith [h1 ξ₁ hξ₁ href₁]
  linarith

private lemma romagnoliOpenCoverEntropy_le_kolmogorovSinaiEntropy {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → Ω} (hf : MeasurePreserving f μ μ)
    {𝒰 : Set (Set Ω)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : IsSetCover Set.univ 𝒰) :
    ENNReal.ofReal (romagnoliOpenCoverEntropy f μ 𝒰) ≤ kolmogorovSinaiEntropy f μ := by
  obtain ⟨ξ, hξ, href, _⟩ := exists_finpartition_refining_cover_card h𝒰_fin h𝒰_meas h𝒰_cov
  have h1 : romagnoliOpenCoverEntropy f μ 𝒰 ≤ dynamicalPartitionEntropy f μ ξ :=
    (hf.romagnoliOpenCoverEntropy_le_openCoverMeasureEntropy h𝒰_fin h𝒰_meas h𝒰_cov).trans
      (openCoverMeasureEntropy_le_dynamicalPartitionEntropy f μ hξ href)
  rw [kolmogorovSinaiEntropy_def]
  exact (ENNReal.ofReal_le_ofReal h1).trans
    (le_iSup₂ (f := fun (P : Finpartition (Set.univ : Set Ω))
      (_ : ∀ A ∈ P.parts, MeasurableSet A) ↦
      ENNReal.ofReal (dynamicalPartitionEntropy f μ P)) ξ hξ)

private lemma coverPreimage_finite {Y Z : Type*} (φ : Y → Z) {𝒱 : Set (Set Z)}
    (h𝒱_fin : 𝒱.Finite) : (coverPreimage φ 𝒱).Finite := by
  rw [coverPreimage_def]
  exact h𝒱_fin.image _

private lemma coverPreimage_measurable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {φ : Y → Z} (hφ : Measurable φ) {𝒱 : Set (Set Z)}
    (h𝒱_meas : ∀ V ∈ 𝒱, MeasurableSet V) :
    ∀ E ∈ coverPreimage φ 𝒱, MeasurableSet E := by
  rintro _ ⟨V, hV, rfl⟩
  exact hφ (h𝒱_meas V hV)

private lemma coverPreimage_isSetCover_univ {Y Z : Type*} (φ : Y → Z) {𝒱 : Set (Set Z)}
    (h𝒱_cov : IsSetCover Set.univ 𝒱) :
    IsSetCover Set.univ (coverPreimage φ 𝒱) :=
  (h𝒱_cov.mono_left (subset_univ _)).coverPreimage

private lemma indexedFinpartition_preimage_eq {Ω₁ Ω₂ ι : Type*} [Fintype ι]
    {A : ι → Set Ω₂} (hA_disj : Pairwise (Disjoint on A)) (hA_univ : (⋃ r, A r) = Set.univ)
    (φ : Ω₁ → Ω₂) :
    (indexedFinpartition A hA_disj hA_univ).preimage φ =
      indexedFinpartition (fun r ↦ φ ⁻¹' A r)
        (fun _ _ hne ↦ (hA_disj hne).preimage φ)
        (by rw [← preimage_iUnion, hA_univ, Set.preimage_univ]) := by
  ext E
  have h1 : E ∈ ((indexedFinpartition A hA_disj hA_univ).preimage φ).parts ↔
      E ≠ ∅ ∧ ∃ r, φ ⁻¹' A r = E := by
    rw [Finpartition.mem_parts_preimage_iff]
    constructor
    · rintro ⟨hEne, D, hD, rfl⟩
      rw [mem_parts_indexedFinpartition_iff] at hD
      rcases hD with ⟨_, r, rfl⟩
      exact ⟨hEne, r, rfl⟩
    · rintro ⟨hEne, r, rfl⟩
      refine ⟨hEne, A r, ?_, rfl⟩
      rw [mem_parts_indexedFinpartition_iff]
      exact ⟨fun h0 ↦ hEne (by rw [h0, Set.preimage_empty]), r, rfl⟩
  have h2 : E ∈ (indexedFinpartition (fun r ↦ φ ⁻¹' A r)
      (fun _ _ hne ↦ (hA_disj hne).preimage φ)
      (by rw [← preimage_iUnion, hA_univ, Set.preimage_univ])).parts ↔
      E ≠ ∅ ∧ ∃ r, φ ⁻¹' A r = E :=
    mem_parts_indexedFinpartition_iff
  exact h1.trans h2.symm

/-! ### Lemma 4.10: Open-Cover Approximation of Pulled-Back Partitions -/

private lemma condPartitionEntropy_preimage_lt_of_closed_approx
    {X : Type u} {Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {π : X → Y} (hπ : Measurable π) {d : ℕ} (hd : 1 ≤ d)
    {α B : Fin d → Set Y} (hα_meas : ∀ r, MeasurableSet (α r))
    (hα_disj : Pairwise (Disjoint on α)) (hα_univ : (⋃ r, α r) = Set.univ)
    (hB_sub : ∀ r, B r ⊆ α r) (hB_closed : ∀ r, IsClosed (B r))
    {δ ε : ℝ} (hδ : 0 < δ)
    (hcont : ∀ {Ω : Type u} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      {E F : Fin d → Set Ω}, (∀ r, MeasurableSet (E r)) → (∀ r, MeasurableSet (F r)) →
      ∀ (hE_disj : Pairwise (Disjoint on E)) (hF_disj : Pairwise (Disjoint on F))
        (hE_cov : (⋃ r, E r) = Set.univ) (hF_cov : (⋃ r, F r) = Set.univ),
      ∑ r : Fin d, ν.real (E r ∆ F r) < δ →
        condPartitionEntropy ν (indexedFinpartition E hE_disj hE_cov)
          (indexedFinpartition F hF_disj hF_cov) < ε)
    (hB_lt : ∀ r, (μ.map π) (α r \ B r) < ENNReal.ofReal (δ / (2 * ((d + 1 : ℕ) : ℝ) ^ 2))) :
    ∃ U : Fin d → Set Y, (∀ r, IsOpen (U r)) ∧ (⋃ r, U r) = Set.univ ∧
      ∀ (j : ℕ) {β : Finpartition (Set.univ : Set X)},
        (∀ C ∈ β.parts, MeasurableSet C) →
        IsCoverRefinement (β.parts : Set (Set X))
          (Set.range fun r ↦ (T^[j]) ⁻¹' (π ⁻¹' U r)) →
        condPartitionEntropy μ
          ((indexedFinpartition α hα_disj hα_univ).preimage (π ∘ T^[j])) β < ε := by
  let ν : Measure Y := μ.map π
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [Measure.map_apply hπ .univ, Set.preimage_univ, measure_univ]⟩
  let η : ℝ := δ / (2 * ((d + 1 : ℕ) : ℝ) ^ 2)
  let B₀ : Set Y := (⋃ r : Fin d, B r)ᶜ
  let U : Fin d → Set Y := fun r ↦ B₀ ∪ B r
  have hU_open : ∀ r : Fin d, IsOpen (U r) := fun r ↦ by
    have heq : U r = (⋃ s ∈ Finset.univ.erase r, B s)ᶜ := by
      ext y
      simp only [U, B₀, Set.mem_union, mem_compl_iff, mem_iUnion, Finset.mem_erase,
        Finset.mem_univ, and_true, not_exists]
      constructor
      · rintro (hnone | hyr) s hsr hys
        · exact hnone s hys
        · exact disjoint_left.mp (hα_disj hsr.symm) (hB_sub r hyr) (hB_sub s hys)
      · intro hnot
        by_cases hyr : y ∈ B r
        · exact Or.inr hyr
        · refine Or.inl fun s hys ↦ ?_
          by_cases hsr : s = r
          · exact hyr (hsr ▸ hys)
          · exact hnot s hsr hys
    rw [heq]
    exact ((Finset.finite_toSet _).isClosed_biUnion fun s _ ↦ hB_closed s).isOpen_compl
  have hU_univ : (⋃ r : Fin d, U r) = Set.univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    by_cases hy : y ∈ ⋃ r : Fin d, B r
    · obtain ⟨r, hyr⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨r, Or.inr hyr⟩
    · exact mem_iUnion.mpr ⟨⟨0, hd⟩, Or.inl hy⟩
  have hB₀_le : ν B₀ ≤ ∑ r : Fin d, ν (α r \ B r) := by
    have hsub : B₀ ⊆ ⋃ r ∈ (Finset.univ : Finset (Fin d)), (α r \ B r) := by
      intro y hy
      obtain ⟨r, hyr⟩ := mem_iUnion.mp (hα_univ.symm ▸ Set.mem_univ y)
      exact mem_iUnion₂.mpr ⟨r, Finset.mem_univ r, hyr, fun hyB ↦ hy (mem_iUnion.mpr ⟨r, hyB⟩)⟩
    exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  have hB₀_real : ν.real B₀ ≤ (d : ℝ) * η := by
    have hsum_le : ∑ r : Fin d, ν.real (α r \ B r) ≤ (d : ℝ) * η := by
      calc ∑ r : Fin d, ν.real (α r \ B r)
          ≤ ∑ _ : Fin d, η :=
            Finset.sum_le_sum fun r _ ↦ (ENNReal.toReal_lt_of_lt_ofReal (hB_lt r)).le
        _ = (d : ℝ) * η := by simp
    have hsum_eq : (∑ r : Fin d, ν (α r \ B r)).toReal = ∑ r : Fin d, ν.real (α r \ B r) :=
      ENNReal.toReal_sum fun r _ ↦ measure_ne_top ν _
    calc ν.real B₀
        ≤ (∑ r : Fin d, ν (α r \ B r)).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun r _ ↦ measure_ne_top ν _) hB₀_le
      _ = ∑ r : Fin d, ν.real (α r \ B r) := hsum_eq
      _ ≤ (d : ℝ) * η := hsum_le
  refine ⟨U, hU_open, hU_univ, fun j {β} hβ_meas href ↦ ?_⟩
  obtain ⟨C, hC_disj, hC_univ, hC_meas, hC_sub, hβ_le⟩ :=
    exists_indexed_coarsening_finpartition (fun r ↦ (T^[j]) ⁻¹' (π ⁻¹' U r)) hβ_meas href
  let A : Fin d → Set X := fun r ↦ (T^[j]) ⁻¹' (π ⁻¹' α r)
  have hA_meas : ∀ r, MeasurableSet (A r) := fun r ↦
    ((hT.iterate j).measurable) (hπ (hα_meas r))
  have hA_disj : Pairwise (Disjoint on A) := fun _ _ hne ↦
    ((hα_disj hne).preimage π).preimage (T^[j])
  have hA_univ : (⋃ r, A r) = Set.univ := by
    rw [← preimage_iUnion, ← preimage_iUnion, hα_univ, Set.preimage_univ, Set.preimage_univ]
  have hsymm_sub : ∀ r : Fin d, A r ∆ C r ⊆ (T^[j]) ⁻¹' (π ⁻¹' B₀) := by
    intro r x hx
    rcases mem_symmDiff.mp hx with ⟨hxA, hnotCr⟩ | ⟨hxCr, hnotAr⟩
    · obtain ⟨s, hxCs⟩ := mem_iUnion.mp (hC_univ.symm ▸ Set.mem_univ x)
      have hsr : s ≠ r := fun h ↦ hnotCr (h ▸ hxCs)
      rcases hC_sub s hxCs with hxB₀ | hxBs
      · exact hxB₀
      · exact absurd (hB_sub s hxBs) (disjoint_left.mp (hα_disj hsr.symm) hxA)
    · rcases hC_sub r hxCr with hxB₀ | hxBr
      · exact hxB₀
      · exact absurd (hB_sub r hxBr) hnotAr
  have hsymm_le : ∀ r : Fin d, μ.real (A r ∆ C r) ≤ (d : ℝ) * η := fun r ↦ by
    have hmp_j : MeasurePreserving (T^[j]) μ μ := hT.iterate j
    have hB₀_meas : MeasurableSet B₀ :=
      (MeasurableSet.iUnion fun s ↦ (hB_closed s).measurableSet).compl
    have hpre_eq : μ.real ((T^[j]) ⁻¹' (π ⁻¹' B₀)) = ν.real B₀ := by
      rw [hmp_j.measureReal_preimage (hπ hB₀_meas).nullMeasurableSet]
      simp [Measure.real, ν, Measure.map_apply hπ hB₀_meas]
    exact (measureReal_mono (hsymm_sub r)).trans (hpre_eq.symm ▸ hB₀_real)
  have hsum_symm : ∑ r : Fin d, μ.real (A r ∆ C r) < δ := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hnum : (d : ℝ) ^ 2 < 2 * ((d + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith
    calc ∑ r : Fin d, μ.real (A r ∆ C r)
        ≤ ∑ _ : Fin d, (d : ℝ) * η := Finset.sum_le_sum fun r _ ↦ hsymm_le r
      _ = (d : ℝ) ^ 2 * (δ / (2 * ((d + 1 : ℕ) : ℝ) ^ 2)) := by
          simp [η]
          ring
      _ < δ := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  have hcond_lt : condPartitionEntropy μ (indexedFinpartition A hA_disj hA_univ)
      (indexedFinpartition C hC_disj hC_univ) < ε :=
    hcont μ hA_meas hC_meas hA_disj hC_disj hA_univ hC_univ hsum_symm
  have hpre_eq : (indexedFinpartition α hα_disj hα_univ).preimage (π ∘ T^[j]) =
      indexedFinpartition A hA_disj hA_univ :=
    indexedFinpartition_preimage_eq hα_disj hα_univ (π ∘ T^[j])
  rw [hpre_eq]
  have hA_part_meas : ∀ E ∈ (indexedFinpartition A hA_disj hA_univ).parts, MeasurableSet E :=
    fun _ ↦ measurableSet_of_mem_indexedFinpartition hA_meas
  generalize indexedFinpartition A hA_disj hA_univ = P_A at hA_part_meas hcond_lt ⊢
  generalize indexedFinpartition C hC_disj hC_univ = P_C at hβ_le hcond_lt
  exact (condPartitionEntropy_mono_right hA_part_meas hβ_meas hβ_le).trans_lt hcond_lt

/-- **Lemma 4.10**: Let $\pi : (X, T) \to (Y, S)$ be a continuous factor map into a compact metric
space $Y$, $\mu$ a $T$-invariant Borel probability measure on $X$,
$\alpha = \{A_0, \dots, A_{d-1}\}$ a finite measurable partition of $Y$, and $\varepsilon > 0$.
Then there exists an indexed open cover $\mathcal{U} = \{U_0, \dots, U_{d-1}\}$ of $Y$ such that
for every $j \ge 0$ and every finite measurable partition $\beta$ of $X$ refining
$T^{-j}\pi^{-1}\mathcal{U}$,
$$H_\mu(T^{-j}\pi^{-1}\alpha \mid \beta) < \varepsilon.$$ -/
theorem exists_openCover_condPartitionEntropy_preimage_lt
    {X : Type u} {Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {π : X → Y} (hπ : Continuous π) {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → Set Y} (hα_meas : ∀ r, MeasurableSet (α r))
    (hα_disj : Pairwise (Disjoint on α)) (hα_univ : (⋃ r, α r) = Set.univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Fin d → Set Y, (∀ r, IsOpen (U r)) ∧ (⋃ r, U r) = Set.univ ∧
      ∀ (j : ℕ) {β : Finpartition (Set.univ : Set X)},
        (∀ B ∈ β.parts, MeasurableSet B) →
        IsCoverRefinement (β.parts : Set (Set X))
          (Set.range fun r ↦ (T^[j]) ⁻¹' (π ⁻¹' U r)) →
        condPartitionEntropy μ
          ((indexedFinpartition α hα_disj hα_univ).preimage (π ∘ T^[j])) β < ε := by
  classical
  obtain ⟨δ, hδ, hcont⟩ := exists_delta_condPartitionEntropy_lt_of_symmDiff.{u} hd hε
  have hν_prob : IsProbabilityMeasure (μ.map π) := ⟨by
    rw [Measure.map_apply hπ.measurable .univ, Set.preimage_univ, measure_univ]⟩
  have hη_pos : 0 < δ / (2 * ((d + 1 : ℕ) : ℝ) ^ 2) := by positivity
  choose B hB_sub _ hB_closed hB_lt using fun r : Fin d ↦
    (hα_meas r).exists_isCompact_isClosed_sdiff_lt (μ := μ.map π)
      (measure_ne_top (μ.map π) _) (ENNReal.ofReal_pos.mpr hη_pos).ne'
  exact condPartitionEntropy_preimage_lt_of_closed_approx hT hπ.measurable hd hα_meas hα_disj
    hα_univ hB_sub hB_closed hδ (fun {Ω} _ ν _ {E F} hE hF hEd hFd hEu hFu hsum ↦
      (hcont ν hE hF hEd hFd hEu hFu hsum).1) hB_lt

/-! ### Block Decomposition and Upper Bounds for Theorem 4.11 -/

private noncomputable def prevWeightedHorizon {m : ℕ} (a : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) (N : ℕ) : ℕ :=
  if h0 : (i : ℕ) = 0 then 0 else weightedHorizon a ⟨(i : ℕ) - 1, by omega⟩ N

private noncomputable def blockStepLength {m : ℕ} (a : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) (N : ℕ) : ℕ :=
  weightedHorizon a i N - prevWeightedHorizon a i N

private lemma prevWeightedHorizon_le_weightedHorizon {m : ℕ} {a : Fin (m + 1) → ℝ}
    (ha : IsValidWeights a) (i : Fin (m + 1)) (N : ℕ) :
    prevWeightedHorizon a i N ≤ weightedHorizon a i N := by
  have ha_nn := (isValidWeights_iff.mp ha).2
  dsimp only [prevWeightedHorizon]
  split_ifs with h0
  · exact Nat.zero_le _
  · rw [weightedHorizon_apply, weightedHorizon_apply]
    refine Nat.ceil_mono (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg N))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ ha_nn j)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact le_trans hj (Fin.mk_le_mk.mpr (Nat.sub_le _ _))

private lemma tendsto_blockStepLength_div {m : ℕ} {a : Fin (m + 1) → ℝ}
    (ha : IsValidWeights a) (i : Fin (m + 1)) :
    Tendsto (fun N : ℕ ↦ (blockStepLength a i N : ℝ) / (N : ℝ)) atTop (𝓝 (a i)) := by
  have hcast : ∀ N : ℕ, (blockStepLength a i N : ℝ) / (N : ℝ) =
      (weightedHorizon a i N : ℝ) / (N : ℝ) - (prevWeightedHorizon a i N : ℝ) / (N : ℝ) := by
    intro N
    rw [blockStepLength, Nat.cast_sub (prevWeightedHorizon_le_weightedHorizon ha i N), sub_div]
  simp_rw [hcast]
  have hwi : 0 ≤ weightPrefixSum a i := (ha.weightPrefixSum_pos i).le
  have h1 : Tendsto (fun N : ℕ ↦ (weightedHorizon a i N : ℝ) / (N : ℝ)) atTop
      (𝓝 (weightPrefixSum a i)) := by
    simp_rw [weightedHorizon_def]
    exact tendsto_natCeil_mul_div hwi
  dsimp only [prevWeightedHorizon]
  split_ifs with h0
  · have hi0 : i = 0 := Fin.ext h0
    subst hi0
    simpa [weightPrefixSum_zero] using h1
  · let im1 : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
    have h2 : Tendsto (fun N : ℕ ↦ (weightedHorizon a im1 N : ℝ) / (N : ℝ)) atTop
        (𝓝 (weightPrefixSum a im1)) := by
      simp_rw [weightedHorizon_def]
      exact tendsto_natCeil_mul_div (ha.weightPrefixSum_pos im1).le
    have hsub : weightPrefixSum a i - weightPrefixSum a im1 = a i := by
      rw [weightPrefixSum_apply, weightPrefixSum_apply]
      have hins : insert i (Finset.univ.filter (· ≤ im1)) = Finset.univ.filter (· ≤ i) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, im1,
          Fin.ext_iff, Fin.le_def]
        omega
      have hnot : i ∉ Finset.univ.filter (· ≤ im1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, im1, Fin.le_def]
        omega
      rw [← hins, Finset.sum_insert hnot]
      ring
    rw [← hsub]
    exact h1.sub h2

private lemma blockStepLength_eq_zero_of_weight_eq_zero {m : ℕ} {a : Fin (m + 1) → ℝ}
    (ha : IsValidWeights a) {i : Fin (m + 1)} (hai : a i = 0) (N : ℕ) :
    blockStepLength a i N = 0 := by
  have ha0 : 0 < a 0 := (isValidWeights_iff.mp ha).1
  have h0 : (i : ℕ) ≠ 0 := by
    intro h
    have hi0 : i = 0 := Fin.ext h
    rw [← hi0] at ha0
    linarith
  let im1 : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
  have hpref : weightPrefixSum a i = weightPrefixSum a im1 := by
    rw [weightPrefixSum_apply, weightPrefixSum_apply]
    have hins : insert i (Finset.univ.filter (· ≤ im1)) = Finset.univ.filter (· ≤ i) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, im1,
        Fin.ext_iff, Fin.le_def]
      omega
    have hnot : i ∉ Finset.univ.filter (· ≤ im1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, im1, Fin.le_def]
      omega
    rw [← hins, Finset.sum_insert hnot, hai, zero_add]
  simp [blockStepLength, prevWeightedHorizon, h0, weightedHorizon_def, hpref, im1]

private lemma tendsto_blockStepLength_atTop_of_pos {m : ℕ} {a : Fin (m + 1) → ℝ}
    (ha : IsValidWeights a) {i : Fin (m + 1)} (hai : 0 < a i) :
    Tendsto (blockStepLength a i) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  have hlim := tendsto_blockStepLength_div ha i
  have hhalf : a i / 2 < a i := half_lt_self hai
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).1 (a i / 2) hhalf)
  refine eventually_atTop.mpr ⟨max (max N₀ 1) (⌈(B : ℝ) / (a i / 2)⌉₊ + 1), fun N hN ↦ ?_⟩
  have hN1 : N₀ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hdiv : a i / 2 < (blockStepLength a i N : ℝ) / (N : ℝ) := hN₀ N hN1
  have hmul : (a i / 2) * (N : ℝ) < (blockStepLength a i N : ℝ) := (lt_div_iff₀ hNpos).mp hdiv
  have hB : (B : ℝ) ≤ (a i / 2) * (N : ℝ) := by
    have hN2 : (⌈(B : ℝ) / (a i / 2)⌉₊ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) ((le_max_right _ _).trans hN)
    calc (B : ℝ)
        = (a i / 2) * ((B : ℝ) / (a i / 2)) := by
          rw [mul_div_cancel₀ _ (half_pos hai).ne']
      _ ≤ (a i / 2) * (⌈(B : ℝ) / (a i / 2)⌉₊ : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil _) (half_pos hai).le
      _ ≤ (a i / 2) * (N : ℝ) := mul_le_mul_of_nonneg_left hN2 (half_pos hai).le
  exact Nat.le_of_lt (Nat.cast_lt.mp (hB.trans_lt hmul))

private lemma tailCoverJoin_finite {m : ℕ} {X : Fin (m + 1) → Type*}
    (τ : ∀ i, X 0 → X i) {𝒰 : ∀ i, Set (Set (X i))}
    (h𝒰_fin : ∀ i, (𝒰 i).Finite) (i : Fin (m + 1)) :
    (tailCoverJoin τ 𝒰 i).Finite := by
  have hfin : ∀ j : {j : Fin (m + 1) // i ≤ j}, Finite (coverPreimage (τ j.1) (𝒰 j.1)) :=
    fun j ↦ (coverPreimage_finite (τ j.1) (h𝒰_fin j.1)).to_subtype
  refine (Set.finite_range fun U : ∀ j : {j : Fin (m + 1) // i ≤ j},
      coverPreimage (τ j.1) (𝒰 j.1) ↦ ⋂ j, (U j).1).subset ?_
  intro E hE
  obtain ⟨U, hU, rfl⟩ := mem_tailCoverJoin_iff.mp hE
  exact ⟨fun j ↦ ⟨U j, hU j⟩, rfl⟩

private lemma tailCoverJoin_measurable {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] {τ : ∀ i, X 0 → X i} (hτ : ∀ i, Measurable (τ i))
    {𝒰 : ∀ i, Set (Set (X i))} (h𝒰_meas : ∀ i, ∀ V ∈ 𝒰 i, MeasurableSet V)
    (i : Fin (m + 1)) :
    ∀ E ∈ tailCoverJoin τ 𝒰 i, MeasurableSet E := by
  intro E hE
  obtain ⟨U, hU, rfl⟩ := mem_tailCoverJoin_iff.mp hE
  exact MeasurableSet.iInter fun j ↦
    coverPreimage_measurable (hτ j.1) (h𝒰_meas j.1) (U j) (hU j)

private lemma tailCoverJoin_isSetCover_univ {m : ℕ} {X : Fin (m + 1) → Type*}
    (τ : ∀ i, X 0 → X i) {𝒰 : ∀ i, Set (Set (X i))}
    (h𝒰_cov : ∀ i, IsSetCover Set.univ (𝒰 i)) (i : Fin (m + 1)) :
    IsSetCover Set.univ (tailCoverJoin τ 𝒰 i) := by
  intro x _
  choose U hU using fun j : {j : Fin (m + 1) // i ≤ j} ↦
    mem_sUnion.mp (coverPreimage_isSetCover_univ (τ j.1) (h𝒰_cov j.1) (Set.mem_univ x))
  exact mem_sUnion.mpr ⟨⋂ j, U j, mem_tailCoverJoin_iff.mpr ⟨U, fun j ↦ (hU j).1, rfl⟩,
    mem_iInter.mpr fun j ↦ (hU j).2⟩

private lemma coverJoin_finite {Ω : Type*} {𝒞 𝒟 : Set (Set Ω)}
    (h𝒞 : 𝒞.Finite) (h𝒟 : 𝒟.Finite) : (coverJoin 𝒞 𝒟).Finite := by
  have : Finite 𝒞 := h𝒞.to_subtype
  have : Finite 𝒟 := h𝒟.to_subtype
  refine (Set.finite_range fun p : 𝒞 × 𝒟 ↦ p.1.1 ∩ p.2.1).subset ?_
  intro E hE
  obtain ⟨A, hA, B, hB, rfl⟩ := mem_coverJoin_iff.mp hE
  exact ⟨⟨⟨A, hA⟩, ⟨B, hB⟩⟩, rfl⟩

private lemma coverJoin_measurable {Ω : Type*} [MeasurableSpace Ω] {𝒞 𝒟 : Set (Set Ω)}
    (h𝒞 : ∀ A ∈ 𝒞, MeasurableSet A) (h𝒟 : ∀ B ∈ 𝒟, MeasurableSet B) :
    ∀ E ∈ coverJoin 𝒞 𝒟, MeasurableSet E := by
  intro E hE
  obtain ⟨A, hA, B, hB, rfl⟩ := mem_coverJoin_iff.mp hE
  exact (h𝒞 A hA).inter (h𝒟 B hB)

private lemma iInter_fin_succ {Ω : Type*} {k : ℕ} (F : Fin (k + 1) → Set Ω) :
    (⋂ i : Fin (k + 1), F i) = F 0 ∩ ⋂ j : Fin k, F j.succ := by
  ext x
  simp [Fin.forall_fin_succ]

private def finCoverJoin {Ω : Type*} : ∀ {k : ℕ}, (Fin k → Set (Set Ω)) → Set (Set Ω)
  | 0, _ => {Set.univ}
  | _ + 1, B => coverJoin (B 0) (finCoverJoin fun j ↦ B j.succ)

private lemma mem_finCoverJoin_iff {Ω : Type*} :
    ∀ {k : ℕ} {B : Fin k → Set (Set Ω)} {E : Set Ω},
      E ∈ finCoverJoin B ↔ ∃ F : Fin k → Set Ω, (∀ i, F i ∈ B i) ∧ E = ⋂ i : Fin k, F i
  | 0, _, _ => by
    simp only [finCoverJoin, mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
    · rintro ⟨_, _, rfl⟩
      simp
  | k + 1, B, E => by
    simp only [finCoverJoin, mem_coverJoin_iff, mem_finCoverJoin_iff]
    constructor
    · rintro ⟨A, hA, D, ⟨F, hF, rfl⟩, rfl⟩
      refine ⟨Fin.cons A F, Fin.cases hA hF, ?_⟩
      rw [iInter_fin_succ]
      simp
    · rintro ⟨F, hF, rfl⟩
      refine ⟨F 0, hF 0, ⋂ j : Fin k, F j.succ, ⟨fun j ↦ F j.succ, fun j ↦ hF j.succ, rfl⟩, ?_⟩
      rw [iInter_fin_succ]

private lemma finCoverJoin_finite {Ω : Type*} :
    ∀ {k : ℕ} {B : Fin k → Set (Set Ω)}, (∀ i, (B i).Finite) → (finCoverJoin B).Finite
  | 0, _, _ => Set.finite_singleton Set.univ
  | _ + 1, _, hB => coverJoin_finite (hB 0) (finCoverJoin_finite fun j ↦ hB j.succ)

private lemma finCoverJoin_measurable {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {k : ℕ} {B : Fin k → Set (Set Ω)},
      (∀ i, ∀ E ∈ B i, MeasurableSet E) → ∀ E ∈ finCoverJoin B, MeasurableSet E
  | 0, _, _, _, hE => by
    rw [finCoverJoin, mem_singleton_iff] at hE
    exact hE ▸ MeasurableSet.univ
  | _ + 1, B, hB, _, hE =>
    coverJoin_measurable (hB 0) (finCoverJoin_measurable fun j ↦ hB j.succ) _ hE

private lemma finCoverJoin_isSetCover_univ {Ω : Type*} :
    ∀ {k : ℕ} {B : Fin k → Set (Set Ω)},
      (∀ i, IsSetCover Set.univ (B i)) → IsSetCover Set.univ (finCoverJoin B)
  | 0, _, _ => isSetCover_singleton_univ Set.univ
  | _ + 1, _, hB => (hB 0).coverJoin (finCoverJoin_isSetCover_univ fun j ↦ hB j.succ)

private lemma openCoverStaticEntropy_finCoverJoin_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ {k : ℕ} {B : Fin k → Set (Set Ω)},
      (∀ i, (B i).Finite) → (∀ i, ∀ E ∈ B i, MeasurableSet E) →
      (∀ i, IsSetCover Set.univ (B i)) →
      openCoverStaticEntropy μ (finCoverJoin B) ≤ ∑ i : Fin k, openCoverStaticEntropy μ (B i)
  | 0, _, _, _, _ => by
    simp [finCoverJoin]
  | _ + 1, B, hfin, hmeas, hcov => by
    rw [finCoverJoin, Fin.sum_univ_succ]
    refine (openCoverStaticEntropy_coverJoin_le μ (hfin 0) (hmeas 0) (hcov 0)
      (finCoverJoin_finite fun j ↦ hfin j.succ)
      (finCoverJoin_measurable fun j ↦ hmeas j.succ)
      (finCoverJoin_isSetCover_univ fun j ↦ hcov j.succ)).trans ?_
    exact add_le_add_right (openCoverStaticEntropy_finCoverJoin_le μ
      (fun j ↦ hfin j.succ) (fun j ↦ hmeas j.succ) (fun j ↦ hcov j.succ)) _

private lemma interval_coverJoin_refines_weightedCoverJoin {m : ℕ} {X : Fin (m + 1) → Type*}
    (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (N : ℕ) :
    let B : Fin (m + 1) → Set (Set (X 0)) := fun i ↦
      coverPreimage (T₀^[prevWeightedHorizon a i N])
        (dynSetCover T₀ (tailCoverJoin τ 𝒰 i) (blockStepLength a i N))
    IsCoverRefinement (finCoverJoin B) (weightedCoverJoin T₀ τ a 𝒰 N) := by
  intro B E hE
  obtain ⟨F, hF, rfl⟩ := mem_finCoverJoin_iff.mp hE
  have hstep : ∀ i : Fin (m + 1),
      ∃ V : Fin (blockStepLength a i N) → {j : Fin (m + 1) // i ≤ j} → Set (X 0),
        (∀ r j, V r j ∈ coverPreimage (τ j.1) (𝒰 j.1)) ∧
        F i = ⋂ (r : Fin (blockStepLength a i N)) (j : {j : Fin (m + 1) // i ≤ j}),
          T₀^[prevWeightedHorizon a i N + r.1] ⁻¹' V r j := by
    intro i
    obtain ⟨G, hG, hFi⟩ := mem_coverPreimage_iff.mp (hF i)
    cases hL : blockStepLength a i N with
    | zero =>
      rw [hL, dynSetCover_zero, mem_singleton_iff] at hG
      subst hG
      refine ⟨fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, ?_⟩
      simp [← hFi]
    | succ d =>
      rw [hL, mem_dynSetCover_succ_iff] at hG
      obtain ⟨W, hW, rfl⟩ := hG
      have hW' : ∀ r : Fin (d + 1),
          ∃ Vj : {j : Fin (m + 1) // i ≤ j} → Set (X 0),
            (∀ j, Vj j ∈ coverPreimage (τ j.1) (𝒰 j.1)) ∧ W r = ⋂ j, Vj j :=
        fun r ↦ mem_tailCoverJoin_iff.mp (hW r)
      choose V hV hWV using hW'
      refine ⟨V, hV, ?_⟩
      rw [← hFi]
      ext x
      simp only [Set.mem_preimage, mem_iInter]
      refine forall_congr' fun r ↦ ?_
      rw [hWV r, mem_iInter]
      refine forall_congr' fun j ↦ ?_
      rw [← Function.iterate_add_apply, Nat.add_comm r.1]
  choose V hV hFV using hstep
  have hdecomp : ∀ (j : Fin (m + 1)) (k : ℕ), k < weightedHorizon a j N →
      ∃ (i : Fin (m + 1)) (hij : i ≤ j) (r : Fin (blockStepLength a i N)),
        prevWeightedHorizon a i N + r.1 = k := by
    intro j k hk
    have hex : ∃ n : ℕ, ∃ hn : n ≤ (j : ℕ),
        k < weightedHorizon a ⟨n, Nat.lt_of_le_of_lt hn j.2⟩ N := ⟨j.1, le_rfl, hk⟩
    let n₀ : ℕ := Nat.find hex
    have hn₀_le : n₀ ≤ (j : ℕ) := (Nat.find_spec hex).1
    have hn₀_lt : k < weightedHorizon a ⟨n₀, Nat.lt_of_le_of_lt hn₀_le j.2⟩ N :=
      (Nat.find_spec hex).2
    let i₀ : Fin (m + 1) := ⟨n₀, Nat.lt_of_le_of_lt hn₀_le j.2⟩
    have hprev_le : prevWeightedHorizon a i₀ N ≤ k := by
      dsimp only [prevWeightedHorizon, i₀]
      split_ifs with h0
      · exact Nat.zero_le k
      · by_contra hlt
        push Not at hlt
        have hmin := Nat.find_min' hex (m := n₀ - 1) ⟨by omega, hlt⟩
        omega
    have hr_lt : k - prevWeightedHorizon a i₀ N < blockStepLength a i₀ N := by
      have : k < weightedHorizon a i₀ N := hn₀_lt
      dsimp only [blockStepLength]
      omega
    refine ⟨i₀, Fin.mk_le_mk.mpr hn₀_le,
      ⟨k - prevWeightedHorizon a i₀ N, hr_lt⟩, Nat.add_sub_of_le hprev_le⟩
  have hcell : ∀ (j : Fin (m + 1)) (k : Fin (weightedHorizon a j N)),
      ∃ U ∈ coverPreimage (τ j) (𝒰 j),
        (⋂ i : Fin (m + 1), F i) ⊆ T₀^[k.1] ⁻¹' U := by
    intro j k
    obtain ⟨i, hij, r, hrk⟩ := hdecomp j k.1 k.2
    refine ⟨V i r ⟨j, hij⟩, hV i r ⟨j, hij⟩, fun x hx ↦ ?_⟩
    have hxi : x ∈ F i := mem_iInter.mp hx i
    rw [hFV i] at hxi
    have hxr := mem_iInter.mp (mem_iInter.mp hxi r) ⟨j, hij⟩
    rwa [hrk] at hxr
  have hW : ∀ j : Fin (m + 1), ∃ W ∈ dynSetCover T₀ (coverPreimage (τ j) (𝒰 j))
      (weightedHorizon a j N), (⋂ i : Fin (m + 1), F i) ⊆ W := by
    intro j
    cases ht : weightedHorizon a j N with
    | zero =>
      refine ⟨Set.univ, by rw [dynSetCover_zero]; exact mem_singleton _, subset_univ _⟩
    | succ d =>
      have hcell' : ∀ k : Fin (d + 1), ∃ U ∈ coverPreimage (τ j) (𝒰 j),
          (⋂ i : Fin (m + 1), F i) ⊆ T₀^[k.1] ⁻¹' U :=
        fun k ↦ hcell j ⟨k.1, by omega⟩
      choose U hU hsubU using hcell'
      refine ⟨⋂ k : Fin (d + 1), T₀^[k.1] ⁻¹' U k,
        mem_dynSetCover_succ_iff.mpr ⟨U, hU, rfl⟩, subset_iInter hsubU⟩
  choose W hW hsubW using hW
  refine ⟨⋂ j : Fin (m + 1), W j, mem_weightedCoverJoin_iff.mpr ⟨W, hW, rfl⟩, ?_⟩
  simpa using subset_iInter hsubW

private lemma openCoverStaticEntropy_weightedCoverJoin_le {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] {T₀ : X 0 → X 0} {μ : Measure (X 0)}
    [IsProbabilityMeasure μ] (hT₀ : MeasurePreserving T₀ μ μ)
    {τ : ∀ i, X 0 → X i} (hτ : ∀ i, Measurable (τ i))
    (a : Fin (m + 1) → ℝ)
    {𝒰 : ∀ i, Set (Set (X i))} (h𝒰_fin : ∀ i, (𝒰 i).Finite)
    (h𝒰_meas : ∀ i, ∀ V ∈ 𝒰 i, MeasurableSet V) (h𝒰_cov : ∀ i, IsSetCover Set.univ (𝒰 i))
    (N : ℕ) :
    openCoverStaticEntropy μ (weightedCoverJoin T₀ τ a 𝒰 N) ≤
      ∑ i : Fin (m + 1),
        openCoverStaticEntropy μ
          (dynSetCover T₀ (tailCoverJoin τ 𝒰 i) (blockStepLength a i N)) := by
  let B : Fin (m + 1) → Set (Set (X 0)) := fun i ↦
    coverPreimage (T₀^[prevWeightedHorizon a i N])
      (dynSetCover T₀ (tailCoverJoin τ 𝒰 i) (blockStepLength a i N))
  have hB_fin : ∀ i, (B i).Finite := fun i ↦
    coverPreimage_finite _ (dynSetCover_finite (tailCoverJoin_finite τ h𝒰_fin i) _)
  have hB_meas : ∀ i, ∀ E ∈ B i, MeasurableSet E := fun i ↦
    coverPreimage_measurable ((hT₀.iterate _).measurable)
      (dynSetCover_measurable hT₀.measurable (tailCoverJoin_measurable hτ h𝒰_meas i) _)
  have hB_cov : ∀ i, IsSetCover Set.univ (B i) := fun i ↦
    coverPreimage_isSetCover_univ _
      ((tailCoverJoin_isSetCover_univ τ h𝒰_cov i).dynSetCover_univ Set.univ _)
  have href := interval_coverJoin_refines_weightedCoverJoin T₀ τ a 𝒰 N
  have hle1 : openCoverStaticEntropy μ (weightedCoverJoin T₀ τ a 𝒰 N) ≤
      ∑ i : Fin (m + 1), openCoverStaticEntropy μ (B i) :=
    (openCoverStaticEntropy_anti_of_refinement μ (finCoverJoin_finite hB_fin)
      (finCoverJoin_measurable hB_meas) (finCoverJoin_isSetCover_univ hB_cov) href).trans
      (openCoverStaticEntropy_finCoverJoin_le μ hB_fin hB_meas hB_cov)
  refine hle1.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact openCoverStaticEntropy_coverPreimage (hT₀.iterate _)
    (dynSetCover_finite (tailCoverJoin_finite τ h𝒰_fin i) _)
    (dynSetCover_measurable hT₀.measurable
      (tailCoverJoin_measurable hτ h𝒰_meas i) _)
    ((tailCoverJoin_isSetCover_univ τ h𝒰_cov i).dynSetCover_univ Set.univ _)

/-- **Upper bound in Theorem 4.11 (first inequality of line 715)**:
For any $T_0$-invariant probability measure $\mu$ and any finite measurable covers
$\mathcal{U}_i$,
$$\limsup_{N \to \infty} \frac{1}{N}
  H_\mu\Bigl(\bigvee_{i=0}^m (\tau_i^{-1}\mathcal{U}_i)_0^{\lceil (a_0+\dots+a_i)N \rceil - 1}\Bigr)
  \le \sum_{i=0}^m a_i h_\mu^+\Bigl(T_0, \bigvee_{j \ge i} \tau_j^{-1}\mathcal{U}_j\Bigr).$$ -/
theorem limsup_weightedCoverStaticEntropy_div_le_tail {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] {T₀ : X 0 → X 0} {μ : Measure (X 0)}
    [IsProbabilityMeasure μ] (hT₀ : MeasurePreserving T₀ μ μ)
    {τ : ∀ i, X 0 → X i} (hτ : ∀ i, Measurable (τ i))
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    {𝒰 : ∀ i, Set (Set (X i))} (h𝒰_fin : ∀ i, (𝒰 i).Finite)
    (h𝒰_meas : ∀ i, ∀ V ∈ 𝒰 i, MeasurableSet V) (h𝒰_cov : ∀ i, IsSetCover Set.univ (𝒰 i)) :
    Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
        openCoverStaticEntropy μ (weightedCoverJoin T₀ τ a 𝒰 N)) atTop ≤
      ∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy T₀ μ (tailCoverJoin τ 𝒰 i) := by
  let Useq : ℕ → ℝ := fun N ↦ ∑ i : Fin (m + 1),
    (1 / (N : ℝ)) * openCoverStaticEntropy μ
      (dynSetCover T₀ (tailCoverJoin τ 𝒰 i) (blockStepLength a i N))
  have hterm_tendsto : ∀ i : Fin (m + 1),
      Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * openCoverStaticEntropy μ
        (dynSetCover T₀ (tailCoverJoin τ 𝒰 i) (blockStepLength a i N)))
        atTop (𝓝 (a i * romagnoliOpenCoverEntropy T₀ μ (tailCoverJoin τ 𝒰 i))) := by
    intro i
    rcases eq_or_lt_of_le ((isValidWeights_iff.mp ha).2 i) with hai0 | haipos
    · rw [← hai0, zero_mul]
      refine tendsto_const_nhds.congr fun N ↦ ?_
      rw [blockStepLength_eq_zero_of_weight_eq_zero ha hai0.symm N,
        openCoverStaticEntropy_dynSetCover_zero, mul_zero]
    · have hfekete := (hT₀.tendsto_openCoverStaticEntropy_div
        (tailCoverJoin_finite τ h𝒰_fin i) (tailCoverJoin_measurable hτ h𝒰_meas i)
        (tailCoverJoin_isSetCover_univ τ h𝒰_cov i)).comp
        (tendsto_blockStepLength_atTop_of_pos ha haipos)
      have hlen := tendsto_blockStepLength_div ha i
      have hprod := hlen.mul hfekete
      have hev_L : ∀ᶠ N in atTop, 1 ≤ blockStepLength a i N :=
        tendsto_atTop.mp (tendsto_blockStepLength_atTop_of_pos ha haipos) 1
      refine hprod.congr' ((eventually_ge_atTop 1).and hev_L |>.mono fun (N : ℕ) ⟨hN, hL⟩ ↦ ?_)
      dsimp only [Function.comp_apply]
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hLne : (blockStepLength a i N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
  have hUseq_tendsto : Tendsto Useq atTop
      (𝓝 (∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy T₀ μ (tailCoverJoin τ 𝒰 i))) :=
    tendsto_finset_sum_nhds Finset.univ fun i _ ↦ hterm_tendsto i
  have hle_ev : ∀ᶠ (N : ℕ) in atTop,
      (1 / (N : ℝ)) * openCoverStaticEntropy μ (weightedCoverJoin T₀ τ a 𝒰 N) ≤ Useq N := by
    refine (eventually_ge_atTop 1).mono fun (N : ℕ) _ ↦ ?_
    dsimp only [Useq]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (openCoverStaticEntropy_weightedCoverJoin_le hT₀ hτ a h𝒰_fin h𝒰_meas h𝒰_cov N)
      (one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))
  have hcobdd : atTop.IsCoboundedUnder (· ≤ ·)
      (fun N : ℕ ↦ (1 / (N : ℝ)) * openCoverStaticEntropy μ (weightedCoverJoin T₀ τ a 𝒰 N)) := by
    have hbdd_ge : atTop.IsBoundedUnder (· ≥ ·)
        (fun N : ℕ ↦ (1 / (N : ℝ)) * openCoverStaticEntropy μ (weightedCoverJoin T₀ τ a 𝒰 N)) :=
      ⟨0, eventually_atTop.mpr ⟨0, fun N _ ↦
        mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))
          (openCoverStaticEntropy_nonneg μ _)⟩⟩
    exact hbdd_ge.isCoboundedUnder_le
  exact (limsup_le_limsup hle_ev hcobdd hUseq_tendsto.isBoundedUnder_le).trans_eq
    hUseq_tendsto.limsup_eq

/-- **Factor-tower upper bound in Theorem 4.11 (second inequality of line 715)**:
For any factor tower $(X_i, T_i)_{i=0}^m$, any $T_0$-invariant Borel probability measure $\mu$,
and any finite open covers $\mathcal{U}_i$ of $X_i$,
$$\sum_{i=0}^m a_i h_\mu^+\Bigl(T_0, \bigvee_{j \ge i} \tau_j^{-1}\mathcal{U}_j\Bigr) \le
  \sum_{i=0}^m a_i h_{\tau_i\mu}(T_i).$$ -/
theorem weighted_romagnoliOpenCoverEntropy_tailCoverJoin_le {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {μ : Measure (X 0)} [IsProbabilityMeasure μ] (hT₀ : MeasurePreserving (T 0) μ μ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    {𝒰 : ∀ i, Set (Set (X i))} (h𝒰_fin : ∀ i, (𝒰 i).Finite)
    (h𝒰_open : ∀ i, ∀ V ∈ 𝒰 i, IsOpen V) (h𝒰_cov : ∀ i, IsSetCover Set.univ (𝒰 i)) :
    ∑ i : Fin (m + 1),
        ((ENNReal.ofReal
          (a i * romagnoliOpenCoverEntropy (T 0) μ (tailCoverJoin τ 𝒰 i)) : ℝ≥0∞) : EReal) ≤
      ∑ i : Fin (m + 1),
        ((ENNReal.ofReal (a i) * kolmogorovSinaiEntropy (T i) (μ.map (τ i)) : ℝ≥0∞) : EReal) := by
  have ha_nn := (isValidWeights_iff.mp ha).2
  have h𝒰_meas : ∀ i, ∀ V ∈ 𝒰 i, MeasurableSet V := fun i V hV ↦ (h𝒰_open i V hV).measurableSet
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [EReal.coe_ennreal_le_coe_ennreal_iff, ENNReal.ofReal_mul (ha_nn i)]
  refine mul_le_mul_right ?_ _
  have hτ_meas : ∀ j, Measurable (τ j) := fun j ↦ (hTower.continuous_tau j).measurable
  have hτ_mp : MeasurePreserving (τ i) μ (μ.map (τ i)) := ⟨hτ_meas i, rfl⟩
  have hν_prob : IsProbabilityMeasure (μ.map (τ i)) := ⟨by
    rw [Measure.map_apply (hτ_meas i) .univ, Set.preimage_univ, measure_univ]⟩
  have hTi_mp : MeasurePreserving (T i) (μ.map (τ i)) (μ.map (τ i)) := by
    refine ⟨(hTower.continuous_map i).measurable, ?_⟩
    rw [Measure.map_map (hTower.continuous_map i).measurable (hτ_meas i),
      ← (hTower.semiconj_tau i).comp_eq,
      ← Measure.map_map (hτ_meas i) hT₀.measurable, hT₀.map_eq]
  choose π hπ_cont _ _ hπ_tau using
    fun j : {j : Fin (m + 1) // i ≤ j} ↦ (isFactorTower_iff.mp hTower).2.2.2 j.2
  let 𝒲 : Set (Set (X i)) :=
    {F : Set (X i) | ∃ V : {j : Fin (m + 1) // i ≤ j} → Set (X i),
      (∀ j, V j ∈ coverPreimage (π j) (𝒰 j.1)) ∧ F = ⋂ j, V j}
  have h𝒲_fin : 𝒲.Finite := by
    have hfin : ∀ j : {j : Fin (m + 1) // i ≤ j}, Finite (coverPreimage (π j) (𝒰 j.1)) :=
      fun j ↦ (coverPreimage_finite (π j) (h𝒰_fin j.1)).to_subtype
    refine (Set.finite_range fun V : ∀ j : {j : Fin (m + 1) // i ≤ j},
        coverPreimage (π j) (𝒰 j.1) ↦ ⋂ j, (V j).1).subset ?_
    rintro _ ⟨V, hV, rfl⟩
    exact ⟨fun j ↦ ⟨V j, hV j⟩, rfl⟩
  have h𝒲_meas : ∀ F ∈ 𝒲, MeasurableSet F := by
    rintro _ ⟨V, hV, rfl⟩
    exact MeasurableSet.iInter fun j ↦
      coverPreimage_measurable (hπ_cont j).measurable (h𝒰_meas j.1) (V j) (hV j)
  have h𝒲_cov : IsSetCover Set.univ 𝒲 := by
    intro y _
    choose V hV using fun j : {j : Fin (m + 1) // i ≤ j} ↦
      mem_sUnion.mp (coverPreimage_isSetCover_univ (π j) (h𝒰_cov j.1) (Set.mem_univ y))
    exact mem_sUnion.mpr ⟨⋂ j, V j, ⟨V, fun j ↦ (hV j).1, rfl⟩, mem_iInter.mpr fun j ↦ (hV j).2⟩
  have htail_eq : tailCoverJoin τ 𝒰 i = coverPreimage (τ i) 𝒲 := by
    ext E
    simp only [mem_tailCoverJoin_iff, mem_coverPreimage_iff, 𝒲, mem_ofPred_eq]
    constructor
    · rintro ⟨U, hU, rfl⟩
      choose A hA hAU using fun j : {j : Fin (m + 1) // i ≤ j} ↦ hU j
      refine ⟨⋂ j : {j : Fin (m + 1) // i ≤ j}, π j ⁻¹' A j,
        ⟨fun j ↦ π j ⁻¹' A j, fun j ↦ ⟨A j, hA j, rfl⟩, rfl⟩, ?_⟩
      ext x
      simp only [Set.mem_preimage, mem_iInter]
      refine forall_congr' fun j ↦ ?_
      rw [← hAU j, Set.mem_preimage, hπ_tau j, Function.comp_apply]
    · rintro ⟨_, ⟨V, hV, rfl⟩, rfl⟩
      refine ⟨fun j ↦ (τ i) ⁻¹' V j, fun j ↦ ?_, by rw [preimage_iInter]⟩
      obtain ⟨A, hA, hAV⟩ := hV j
      refine ⟨A, hA, ?_⟩
      dsimp only
      rw [← hAV, hπ_tau j, Set.preimage_comp]
  have hrom_eq : romagnoliOpenCoverEntropy (T 0) μ (tailCoverJoin τ 𝒰 i) =
      romagnoliOpenCoverEntropy (T i) (μ.map (τ i)) 𝒲 := by
    rw [htail_eq]
    exact hT₀.romagnoliOpenCoverEntropy_coverPreimage hTi_mp hτ_mp (hTower.semiconj_tau i)
      h𝒲_fin h𝒲_meas h𝒲_cov
  rw [hrom_eq]
  exact romagnoliOpenCoverEntropy_le_kolmogorovSinaiEntropy hTi_mp h𝒲_fin h𝒲_meas h𝒲_cov

/-! ### Private Lower-Bound Helpers for Theorem 4.11 -/

private lemma measurableSet_of_mem_finset_inf {Ω ι : Type*} [MeasurableSpace Ω]
    {P : ι → Finpartition (Set.univ : Set Ω)} :
    ∀ (S : Finset ι), (∀ j ∈ S, ∀ A ∈ (P j).parts, MeasurableSet A) →
      ∀ A ∈ (S.inf P).parts, MeasurableSet A := by
  classical
  intro S
  induction S using Finset.induction with
  | empty =>
    intro _ A hA
    rw [Finset.inf_empty] at hA
    exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hA)) ▸
      MeasurableSet.univ
  | @insert j S hnot ih =>
    intro hP A hA
    rw [Finset.inf_insert] at hA
    exact Finpartition.measurableSet_of_mem_inf
      (hP j (Finset.mem_insert_self j S))
      (ih fun r hr ↦ hP r (Finset.mem_insert_of_mem hr)) hA

private lemma condPartitionEntropy_finset_inf_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : Finset ι)
    (P : ι → Finpartition (Set.univ : Set Ω)) (hP : ∀ i ∈ S, ∀ A ∈ (P i).parts, MeasurableSet A)
    {β : Finpartition (Set.univ : Set Ω)} (hβ : ∀ B ∈ β.parts, MeasurableSet B) :
    condPartitionEntropy μ (S.inf P) β ≤ ∑ i ∈ S, condPartitionEntropy μ (P i) β := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.inf_empty, Finset.sum_empty, condPartitionEntropy_eq_zero_of_le μ le_top]
  | @insert i S hnot ih =>
    rw [Finset.inf_insert, Finset.sum_insert hnot]
    have hi : ∀ A ∈ (P i).parts, MeasurableSet A := hP i (Finset.mem_insert_self i S)
    have hS : ∀ j ∈ S, ∀ A ∈ (P j).parts, MeasurableSet A :=
      fun j hj ↦ hP j (Finset.mem_insert_of_mem hj)
    exact (condPartitionEntropy_inf_le_add hi (measurableSet_of_mem_finset_inf S hS) hβ).trans
      (add_le_add_right (ih hS) _)

/-! ### Theorem 4.11 and Corollary 4.12 -/

/-- **Theorem 4.11 (Three-way open-cover supremum identity for weighted Kolmogorov–Sinai
entropy)**: For any factor tower $(X_i, T_i)_{i=0}^m$, any valid weight vector $\mathbf{a}$, and
any $T_0$-invariant Borel probability measure $\mu$ on $X_0$,
$$\begin{aligned}
\sum_{i=0}^{m} a_i h_{\tau_i\mu}(T_i)
&= \sup_{\{\mathcal{U}_i\}_{i=0}^m} \limsup_{N \to \infty} \frac{1}{N} H_\mu\Bigl(
   \bigvee_{i=0}^m (\tau_i^{-1}\mathcal{U}_i)_0^{\lceil (a_0+\dots+a_i)N \rceil - 1}\Bigr) \\
&= \sup_{\{\mathcal{U}_i\}_{i=0}^m} \liminf_{N \to \infty} \frac{1}{N} H_\mu\Bigl(
   \bigvee_{i=0}^m (\tau_i^{-1}\mathcal{U}_i)_0^{\lceil (a_0+\dots+a_i)N \rceil - 1}\Bigr),
\end{aligned}$$
where the suprema range over all tuples of finite open covers $\mathcal{U}_i$ of $X_i$. -/
theorem weightedKolmogorovSinaiEntropy_eq_iSup_limsup_and_liminf
    {m : ℕ} {X : Fin (m + 1) → Type u} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {μ : Measure (X 0)} [IsProbabilityMeasure μ] (hT₀ : MeasurePreserving (T 0) μ μ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) :
    (∑ i : Fin (m + 1),
        ((ENNReal.ofReal (a i) * kolmogorovSinaiEntropy (T i) (μ.map (τ i)) : ℝ≥0∞) : EReal)) =
      (⨆ (𝒰 : ∀ i, Set (Set (X i)))
        (_ : ∀ i, (𝒰 i).Finite ∧ (∀ U ∈ 𝒰 i, IsOpen U) ∧ IsSetCover Set.univ (𝒰 i)),
        ((Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
          openCoverStaticEntropy μ (weightedCoverJoin (T 0) τ a 𝒰 N)) atTop : ℝ) : EReal)) ∧
    (∑ i : Fin (m + 1),
        ((ENNReal.ofReal (a i) * kolmogorovSinaiEntropy (T i) (μ.map (τ i)) : ℝ≥0∞) : EReal)) =
      (⨆ (𝒰 : ∀ i, Set (Set (X i)))
        (_ : ∀ i, (𝒰 i).Finite ∧ (∀ U ∈ 𝒰 i, IsOpen U) ∧ IsSetCover Set.univ (𝒰 i)),
        ((Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
          openCoverStaticEntropy μ (weightedCoverJoin (T 0) τ a 𝒰 N)) atTop : ℝ) : EReal)) := by
  classical
  have ha_nn := (isValidWeights_iff.mp ha).2
  have hτ_meas : ∀ i, Measurable (τ i) := fun i ↦ (hTower.continuous_tau i).measurable
  let IsAdm : (∀ i, Set (Set (X i))) → Prop := fun 𝒰 ↦
    ∀ i, (𝒰 i).Finite ∧ (∀ U ∈ 𝒰 i, IsOpen U) ∧ IsSetCover Set.univ (𝒰 i)
  let Hseq : (∀ i, Set (Set (X i))) → ℕ → ℝ := fun 𝒰 N ↦
    (1 / (N : ℝ)) * openCoverStaticEntropy μ (weightedCoverJoin (T 0) τ a 𝒰 N)
  let LHS : EReal := ∑ i : Fin (m + 1),
    ((ENNReal.ofReal (a i) * kolmogorovSinaiEntropy (T i) (μ.map (τ i)) : ℝ≥0∞) : EReal)
  let SupLimsup : EReal := ⨆ (𝒰 : ∀ i, Set (Set (X i))) (_ : IsAdm 𝒰),
    ((Filter.limsup (Hseq 𝒰) atTop : ℝ) : EReal)
  let SupLiminf : EReal := ⨆ (𝒰 : ∀ i, Set (Set (X i))) (_ : IsAdm 𝒰),
    ((Filter.liminf (Hseq 𝒰) atTop : ℝ) : EReal)
  have hbdd_le_of_adm : ∀ 𝒰, IsAdm 𝒰 → atTop.IsBoundedUnder (· ≤ ·) (Hseq 𝒰) := by
    intro 𝒰 h𝒰
    have h𝒰_fin : ∀ i, (𝒰 i).Finite := fun i ↦ (h𝒰 i).1
    have h𝒰_meas : ∀ i, ∀ V ∈ 𝒰 i, MeasurableSet V := fun i V hV ↦ ((h𝒰 i).2.1 V hV).measurableSet
    have h𝒰_cov : ∀ i, IsSetCover Set.univ (𝒰 i) := fun i ↦ (h𝒰 i).2.2
    have htail_bdd : ∀ i : Fin (m + 1),
        ∃ M_i : ℝ, ∀ N : ℕ, 1 ≤ N → (1 / (N : ℝ)) * openCoverStaticEntropy μ
          (dynSetCover (T 0) (tailCoverJoin τ 𝒰 i) (blockStepLength a i N)) ≤ M_i := by
      intro i
      let cardT : ℕ := (tailCoverJoin_finite τ h𝒰_fin i).toFinset.card
      refine ⟨(weightPrefixSum a i + 1) * max 0 (Real.log (cardT : ℝ)), fun N hN ↦ ?_⟩
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hL_le : (blockStepLength a i N : ℝ) ≤ (weightPrefixSum a i + 1) * (N : ℝ) := by
        have h1 : (blockStepLength a i N : ℝ) ≤ (weightedHorizon a i N : ℝ) := by
          dsimp only [blockStepLength]; exact_mod_cast Nat.sub_le _ _
        have h2 : (weightedHorizon a i N : ℝ) ≤ weightPrefixSum a i * (N : ℝ) + 1 := by
          rw [weightedHorizon_def]
          exact (Nat.ceil_lt_add_one (mul_nonneg (ha.weightPrefixSum_pos i).le
            (Nat.cast_nonneg N))).le
        nlinarith
      have hstat_le : openCoverStaticEntropy μ
          (dynSetCover (T 0) (tailCoverJoin τ 𝒰 i) (blockStepLength a i N)) ≤
          (blockStepLength a i N : ℝ) * max 0 (Real.log (cardT : ℝ)) := by
        generalize blockStepLength a i N = L
        induction L with
        | zero => rw [openCoverStaticEntropy_dynSetCover_zero]; simp
        | succ d ih =>
          have hsub := hT₀.subadditive_openCoverStaticEntropy
            (tailCoverJoin_finite τ h𝒰_fin i) (tailCoverJoin_measurable hτ_meas h𝒰_meas i)
            (tailCoverJoin_isSetCover_univ τ h𝒰_cov i) d 1
          have hone : openCoverStaticEntropy μ (dynSetCover (T 0) (tailCoverJoin τ 𝒰 i) 1) ≤
              max 0 (Real.log (cardT : ℝ)) := by
            rw [dynSetCover_one]
            exact (openCoverStaticEntropy_le_log_card (tailCoverJoin_finite τ h𝒰_fin i)
              (tailCoverJoin_measurable hτ_meas h𝒰_meas i)
              (tailCoverJoin_isSetCover_univ τ h𝒰_cov i)).trans (le_max_right _ _)
          push_cast; linarith
      calc (1 / (N : ℝ)) * openCoverStaticEntropy μ
            (dynSetCover (T 0) (tailCoverJoin τ 𝒰 i) (blockStepLength a i N))
          ≤ (1 / (N : ℝ)) * ((blockStepLength a i N : ℝ) * max 0 (Real.log (cardT : ℝ))) :=
            mul_le_mul_of_nonneg_left hstat_le (one_div_nonneg.mpr (Nat.cast_nonneg N))
        _ ≤ (1 / (N : ℝ)) * (((weightPrefixSum a i + 1) * (N : ℝ)) *
              max 0 (Real.log (cardT : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Nat.cast_nonneg N))
            exact mul_le_mul_of_nonneg_right hL_le (le_max_left _ _)
        _ = (weightPrefixSum a i + 1) * max 0 (Real.log (cardT : ℝ)) := by field_simp
    choose M hM using htail_bdd
    refine ⟨∑ i : Fin (m + 1), M i, (eventually_ge_atTop 1).mono fun (N : ℕ) hN ↦ ?_⟩
    calc Hseq 𝒰 N
        ≤ (1 / (N : ℝ)) * ∑ i : Fin (m + 1), openCoverStaticEntropy μ
            (dynSetCover (T 0) (tailCoverJoin τ 𝒰 i) (blockStepLength a i N)) :=
          mul_le_mul_of_nonneg_left
            (openCoverStaticEntropy_weightedCoverJoin_le hT₀ hτ_meas a h𝒰_fin h𝒰_meas h𝒰_cov N)
            (one_div_nonneg.mpr (Nat.cast_nonneg N))
      _ = ∑ i : Fin (m + 1), (1 / (N : ℝ)) * openCoverStaticEntropy μ
            (dynSetCover (T 0) (tailCoverJoin τ 𝒰 i) (blockStepLength a i N)) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin (m + 1), M i := Finset.sum_le_sum fun i _ ↦ hM i N hN
  have hSup_inf_le_sup : SupLiminf ≤ SupLimsup := by
    refine iSup₂_le fun 𝒰 h𝒰 ↦ ?_
    have hbdd_ge : atTop.IsBoundedUnder (· ≥ ·) (Hseq 𝒰) :=
      ⟨0, eventually_atTop.mpr ⟨0, fun N _ ↦
        mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))
          (openCoverStaticEntropy_nonneg μ _)⟩⟩
    refine le_iSup₂_of_le 𝒰 h𝒰 ?_
    exact EReal.coe_le_coe_iff.mpr (liminf_le_limsup (hbdd_le_of_adm 𝒰 h𝒰) hbdd_ge)
  have hSup_sup_le_LHS : SupLimsup ≤ LHS := by
    refine iSup₂_le fun 𝒰 h𝒰 ↦ ?_
    have h𝒰_fin : ∀ i, (𝒰 i).Finite := fun i ↦ (h𝒰 i).1
    have h𝒰_open : ∀ i, ∀ V ∈ 𝒰 i, IsOpen V := fun i ↦ (h𝒰 i).2.1
    have h𝒰_meas : ∀ i, ∀ V ∈ 𝒰 i, MeasurableSet V := fun i V hV ↦ (h𝒰_open i V hV).measurableSet
    have h𝒰_cov : ∀ i, IsSetCover Set.univ (𝒰 i) := fun i ↦ (h𝒰 i).2.2
    have h1 := limsup_weightedCoverStaticEntropy_div_le_tail hT₀ hτ_meas ha h𝒰_fin h𝒰_meas h𝒰_cov
    have hcoe_eq : ((∑ i : Fin (m + 1),
          a i * romagnoliOpenCoverEntropy (T 0) μ (tailCoverJoin τ 𝒰 i) : ℝ) : EReal) =
        ∑ i : Fin (m + 1), ((ENNReal.ofReal
          (a i * romagnoliOpenCoverEntropy (T 0) μ (tailCoverJoin τ 𝒰 i)) : ℝ≥0∞) : EReal) := by
      rw [coe_real_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EReal.coe_ennreal_ofReal,
        max_eq_left (mul_nonneg (ha_nn i) (romagnoliOpenCoverEntropy_nonneg _ _ _))]
    refine (EReal.coe_le_coe_iff.mpr h1).trans ?_
    rw [hcoe_eq]
    exact weighted_romagnoliOpenCoverEntropy_tailCoverJoin_le hTower hT₀ ha h𝒰_fin h𝒰_open h𝒰_cov
  have hLHS_le_Sup_inf : LHS ≤ SupLiminf := by
    let MeasPart (i : Fin (m + 1)) :=
      {P : Finpartition (Set.univ : Set (X i)) // ∀ A ∈ P.parts, MeasurableSet A}
    have hne_part : ∀ i : Fin (m + 1), Nonempty (MeasPart i) := fun i ↦
      ⟨⟨⊤, fun A hA ↦ (Finset.mem_singleton.mp
        (Finpartition.parts_top_subset Set.univ hA)) ▸ MeasurableSet.univ⟩⟩
    have hLHS_eq : LHS =
        ((⨆ P : ∀ i : Fin (m + 1), MeasPart i, ∑ i : Fin (m + 1),
          ENNReal.ofReal (a i * dynamicalPartitionEntropy (T i) (μ.map (τ i)) (P i).1) :
          ℝ≥0∞) : EReal) := by
      dsimp only [LHS]
      rw [← coe_ennreal_finset_sum]
      congr 1
      let g : ∀ i : Fin (m + 1), MeasPart i → ℝ≥0∞ := fun i p ↦
        ENNReal.ofReal (a i * dynamicalPartitionEntropy (T i) (μ.map (τ i)) p.1)
      have hterm_eq : ∀ i : Fin (m + 1),
          ENNReal.ofReal (a i) * kolmogorovSinaiEntropy (T i) (μ.map (τ i)) =
            ⨆ p : MeasPart i, g i p := by
        intro i
        rw [kolmogorovSinaiEntropy_def, ENNReal.mul_iSup]
        refine le_antisymm ?_ ?_
        · refine iSup_le fun P_i ↦ ?_
          rw [ENNReal.mul_iSup]
          refine iSup_le fun hP_i ↦ ?_
          refine le_iSup_of_le ⟨P_i, hP_i⟩ ?_
          dsimp only [g]
          rw [ENNReal.ofReal_mul (ha_nn i)]
        · refine iSup_le fun P_i ↦ ?_
          dsimp only [g]
          rw [ENNReal.ofReal_mul (ha_nn i)]
          refine le_iSup_of_le P_i.1 ?_
          refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (a i))
          exact le_iSup (fun (_ : ∀ A ∈ P_i.1.parts, MeasurableSet A) ↦
            ENNReal.ofReal (dynamicalPartitionEntropy (T i) (μ.map (τ i)) P_i.1)) P_i.2
      simp_rw [hterm_eq]
      refine le_antisymm ?_ (iSup_le fun P ↦ Finset.sum_le_sum fun i _ ↦ le_iSup (g i) (P i))
      have hind : ∀ s : Finset (Fin (m + 1)),
          ∑ i ∈ s, (⨆ p : MeasPart i, g i p) ≤
            ⨆ P : ∀ i : Fin (m + 1), MeasPart i, ∑ i ∈ s, g i (P i) := by
        classical
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert i s hnot ih =>
          rw [Finset.sum_insert hnot]
          refine (add_le_add_right ih _).trans ?_
          rw [ENNReal.iSup_add]
          refine iSup_le fun p_i ↦ ?_
          rw [ENNReal.add_iSup]
          refine iSup_le fun P ↦ ?_
          let P' : ∀ j : Fin (m + 1), MeasPart j := Function.update P i p_i
          have hsum_upd : g i p_i + ∑ j ∈ s, g j (P j) = ∑ j ∈ insert i s, g j (P' j) := by
            rw [Finset.sum_insert hnot]
            have hi : P' i = p_i := Function.update_self i p_i P
            rw [hi]
            congr 1
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hji : j ≠ i := fun h ↦ hnot (h ▸ hj)
            simp [P', Function.update_of_ne hji]
          exact hsum_upd ▸ le_iSup (fun Q : ∀ j, MeasPart j ↦ ∑ j ∈ insert i s, g j (Q j)) P'
      exact hind Finset.univ
    rw [hLHS_eq]
    have hSup_nn : (0 : EReal) ≤ SupLiminf := by
      let 𝒰₀ : ∀ i : Fin (m + 1), Set (Set (X i)) := fun _ ↦ {Set.univ}
      have h𝒰₀ : IsAdm 𝒰₀ := fun _ ↦
        ⟨Set.finite_singleton Set.univ, fun _ hU ↦ (mem_singleton_iff.mp hU) ▸ isOpen_univ,
          isSetCover_singleton_univ Set.univ⟩
      have hcobdd₀ : atTop.IsCoboundedUnder (· ≥ ·) (Hseq 𝒰₀) :=
        (hbdd_le_of_adm 𝒰₀ h𝒰₀).isCoboundedUnder_ge
      have h0_le : (0 : ℝ) ≤ Filter.liminf (Hseq 𝒰₀) atTop :=
        le_liminf_of_le hcobdd₀
          (Filter.Eventually.of_forall fun (N : ℕ) ↦
            mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))
              (openCoverStaticEntropy_nonneg μ _))
      exact (EReal.coe_le_coe_iff.mpr h0_le).trans (le_iSup₂_of_le 𝒰₀ h𝒰₀ le_rfl)
    have hpart_bound : ∀ (P : ∀ i : Fin (m + 1), MeasPart i) {ε : ℝ}, 0 < ε →
        ((∑ i : Fin (m + 1),
          a i * dynamicalPartitionEntropy (T i) (μ.map (τ i)) (P i).1 : ℝ) : EReal) ≤
          SupLiminf + (((∑ i : Fin (m + 1), weightPrefixSum a i) * ε : ℝ) : EReal) := by
      intro P ε hε
      have hd_pos : ∀ i : Fin (m + 1), 1 ≤ (P i).1.parts.card := fun i ↦ by
        have hν_prob : IsProbabilityMeasure (μ.map (τ i)) := ⟨by
          rw [Measure.map_apply (hτ_meas i) .univ, Set.preimage_univ, measure_univ]⟩
        have huniv_ne : (Set.univ : Set (X i)) ≠ ⊥ := fun h ↦
          one_ne_zero ((measure_univ (μ := μ.map (τ i))).symm.trans
            (by rw [h, Set.bot_eq_empty, measure_empty]))
        exact ((P i).1.parts_nonempty huniv_ne).card_pos
      let d : Fin (m + 1) → ℕ := fun i ↦ (P i).1.parts.card
      let e : ∀ i : Fin (m + 1), Fin (d i) ≃ (P i).1.parts := fun i ↦
        (Fintype.equivFinOfCardEq (Fintype.card_coe (P i).1.parts)).symm
      let α : ∀ i : Fin (m + 1), Fin (d i) → Set (X i) := fun i r ↦ (e i r).1
      have hα_meas : ∀ i r, MeasurableSet (α i r) := fun i r ↦ (P i).2 _ (e i r).2
      have hα_disj : ∀ i, Pairwise (Disjoint on α i) := fun i r₁ r₂ hne ↦
        (P i).1.disjoint (e i r₁).2 (e i r₂).2 fun h ↦ hne ((e i).injective (Subtype.ext h))
      have hα_univ : ∀ i, (⋃ r, α i r) = Set.univ := fun i ↦ eq_univ_of_forall fun x ↦ by
        have hsup : (⋃ C ∈ (P i).1.parts, C) = Set.univ := by
          simpa [Finset.sup_id_set_eq_sUnion] using (P i).1.sup_parts
        obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
        exact mem_iUnion.mpr ⟨(e i).symm ⟨C, hC⟩, by simpa [α] using hxC⟩
      have hP_eq : ∀ i, indexedFinpartition (α i) (hα_disj i) (hα_univ i) = (P i).1 := fun i ↦ by
        ext C
        simp only [mem_parts_indexedFinpartition_iff]
        constructor
        · rintro ⟨_, r, rfl⟩
          exact (e i r).2
        · intro hC
          exact ⟨(P i).1.ne_bot hC, (e i).symm ⟨C, hC⟩, by simp [α]⟩
      choose U hU_open hU_univ hU_cond using fun i : Fin (m + 1) ↦
        exists_openCover_condPartitionEntropy_preimage_lt hT₀ (hTower.continuous_tau i)
          (hd_pos i) (hα_meas i) (hα_disj i) (hα_univ i) hε
      let 𝒰 : ∀ i : Fin (m + 1), Set (Set (X i)) := fun i ↦ Set.range (U i)
      have h𝒰_adm : IsAdm 𝒰 := fun i ↦
        ⟨Set.finite_range (U i), by rintro _ ⟨r, rfl⟩; exact hU_open i r,
          fun x _ ↦ by
            obtain ⟨r, hxr⟩ := mem_iUnion.mp ((hU_univ i).symm ▸ Set.mem_univ x)
            exact mem_sUnion.mpr ⟨U i r, ⟨r, rfl⟩, hxr⟩⟩
      let Q : Fin (m + 1) → Finpartition (Set.univ : Set (X 0)) := fun i ↦ (P i).1.preimage (τ i)
      have hQ_meas : ∀ i, ∀ A ∈ (Q i).parts, MeasurableSet A := fun i _ hA ↦
        Finpartition.measurableSet_of_mem_preimage (P i).2 (hτ_meas i) hA
      have hN_bound : ∀ N : ℕ,
          partitionEntropy μ (Finpartition.weightedDynJoin (T 0) a Q N) ≤
            openCoverStaticEntropy μ (weightedCoverJoin (T 0) τ a 𝒰 N) +
              (∑ i : Fin (m + 1), (weightedHorizon a i N : ℝ)) * ε := by
        intro N
        let Wcov := weightedCoverJoin (T 0) τ a 𝒰 N
        have hWcov_fin : Wcov.Finite := by
          have hfin : ∀ i : Fin (m + 1),
              Finite (dynSetCover (T 0) (coverPreimage (τ i) (𝒰 i)) (weightedHorizon a i N)) :=
            fun i ↦ (dynSetCover_finite (coverPreimage_finite _ (h𝒰_adm i).1) _).to_subtype
          refine (Set.finite_range fun W : ∀ i : Fin (m + 1),
              dynSetCover (T 0) (coverPreimage (τ i) (𝒰 i)) (weightedHorizon a i N) ↦
              ⋂ i, (W i).1).subset ?_
          intro E hE
          obtain ⟨W, hW, rfl⟩ := mem_weightedCoverJoin_iff.mp hE
          exact ⟨fun i ↦ ⟨W i, hW i⟩, rfl⟩
        have hWcov_meas : ∀ E ∈ Wcov, MeasurableSet E := by
          intro E hE
          obtain ⟨W, hW, rfl⟩ := mem_weightedCoverJoin_iff.mp hE
          exact MeasurableSet.iInter fun i ↦
            dynSetCover_measurable hT₀.measurable
              (coverPreimage_measurable (hτ_meas i)
                (fun V hV ↦ ((h𝒰_adm i).2.1 V hV).measurableSet))
              (weightedHorizon a i N) (W i) (hW i)
        have hWcov_cov : IsSetCover Set.univ Wcov := by
          intro x _
          choose W hW using fun i : Fin (m + 1) ↦
            mem_sUnion.mp ((coverPreimage_isSetCover_univ (τ i) (h𝒰_adm i).2.2).dynSetCover_univ
              Set.univ (weightedHorizon a i N) (Set.mem_univ x))
          exact mem_sUnion.mpr ⟨⋂ i, W i, mem_weightedCoverJoin_iff.mpr ⟨W, fun i ↦ (hW i).1, rfl⟩,
            mem_iInter.mpr fun i ↦ (hW i).2⟩
        obtain ⟨β₀, hβ₀_meas, hβ₀_ref, _⟩ :=
          exists_finpartition_refining_cover_card hWcov_fin hWcov_meas hWcov_cov
        rw [← sub_le_iff_le_add, openCoverStaticEntropy_def]
        refine le_csInf ⟨_, β₀, hβ₀_meas, hβ₀_ref, rfl⟩ ?_
        rintro _ ⟨β, hβ_meas, href_β, rfl⟩
        have href_step : ∀ (i : Fin (m + 1)) (j : ℕ), j < weightedHorizon a i N →
            IsCoverRefinement (β.parts : Set (Set (X 0)))
              (Set.range fun r ↦ ((T 0)^[j]) ⁻¹' (τ i ⁻¹' U i r)) := by
          intro i j hj B hB
          obtain ⟨E, hE, hBE⟩ := href_β B hB
          obtain ⟨W, hW, rfl⟩ := mem_weightedCoverJoin_iff.mp hE
          have hWi := hW i
          cases ht : weightedHorizon a i N with
          | zero => omega
          | succ d =>
            rw [ht, mem_dynSetCover_succ_iff] at hWi
            obtain ⟨V, hV, hWi_eq⟩ := hWi
            obtain ⟨_, ⟨r, rfl⟩, hVr⟩ := hV ⟨j, by omega⟩
            refine ⟨((T 0)^[j]) ⁻¹' (τ i ⁻¹' U i r), ⟨r, rfl⟩, ?_⟩
            intro x hxB
            have hxWi : x ∈ W i := mem_iInter.mp (hBE hxB) i
            rw [hWi_eq] at hxWi
            have hxV := mem_iInter.mp hxWi ⟨j, by omega⟩
            rwa [← hVr] at hxV
        have hcond_step : ∀ (i : Fin (m + 1)) (j : ℕ), j < weightedHorizon a i N →
            condPartitionEntropy μ ((Q i).preimage ((T 0)^[j])) β ≤ ε := by
          intro i j hj
          have hpre : (Q i).preimage ((T 0)^[j]) =
              (indexedFinpartition (α i) (hα_disj i) (hα_univ i)).preimage (τ i ∘ (T 0)^[j]) := by
            rw [hP_eq i]
            exact (Finpartition.preimage_comp _ (τ i) ((T 0)^[j])).symm
          rw [hpre]
          exact (hU_cond i j hβ_meas (href_step i j hj)).le
        have hwjoin_eq : Finpartition.weightedDynJoin (T 0) a Q N =
            Finset.univ.inf fun i : Fin (m + 1) ↦
              (Finset.range (weightedHorizon a i N)).inf fun j ↦ (Q i).preimage ((T 0)^[j]) := by
          rw [Finpartition.weightedDynJoin_def]
          refine Finset.inf_congr rfl fun i _ ↦ ?_
          rw [← weightedHorizon_apply]
          have hinf := Finpartition.inf_range_preimage_add_eq_preimage_dynamicalRefinement
            (T 0) (Q i) (Nat.zero_le (weightedHorizon a i N))
          simpa using hinf.symm
        have hcond_wjoin :
            condPartitionEntropy μ (Finpartition.weightedDynJoin (T 0) a Q N) β ≤
              (∑ i : Fin (m + 1), (weightedHorizon a i N : ℝ)) * ε := by
          rw [hwjoin_eq]
          refine (condPartitionEntropy_finset_inf_le μ Finset.univ _
            (fun i _ A hA ↦ (Q i).measurableSet_of_mem_dynamicalRefinement (hQ_meas i)
              hT₀.measurable (weightedHorizon a i N) (by
                have hinf := Finpartition.inf_range_preimage_add_eq_preimage_dynamicalRefinement
                  (T 0) (Q i) (Nat.zero_le (weightedHorizon a i N))
                have hinf' : (Finset.range (weightedHorizon a i N)).inf
                    (fun j ↦ (Q i).preimage ((T 0)^[j])) =
                    (Q i).dynamicalRefinement (T 0) (weightedHorizon a i N) := by
                  simpa using hinf
                rwa [← hinf'])) hβ_meas).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine (condPartitionEntropy_finset_inf_le μ (Finset.range (weightedHorizon a i N)) _
            (fun j _ A hA ↦ Finpartition.measurableSet_of_mem_preimage (hQ_meas i)
              ((hT₀.iterate j).measurable) hA) hβ_meas).trans ?_
          calc ∑ j ∈ Finset.range (weightedHorizon a i N),
                condPartitionEntropy μ ((Q i).preimage ((T 0)^[j])) β
              ≤ ∑ _ ∈ Finset.range (weightedHorizon a i N), ε :=
                Finset.sum_le_sum fun j hj ↦ hcond_step i j (Finset.mem_range.mp hj)
            _ = (weightedHorizon a i N : ℝ) * ε := by simp
        refine sub_le_iff_le_add.mpr ?_
        calc partitionEntropy μ (Finpartition.weightedDynJoin (T 0) a Q N)
            ≤ partitionEntropy μ (Finpartition.weightedDynJoin (T 0) a Q N ⊓ β) :=
              partitionEntropy_anti (fun _ hC ↦ Finpartition.measurableSet_of_mem_inf
                (fun _ hA ↦ Finpartition.measurableSet_of_mem_weightedDynJoin
                  hT₀.measurable a hQ_meas N hA) hβ_meas hC) inf_le_left
          _ = partitionEntropy μ β +
                condPartitionEntropy μ (Finpartition.weightedDynJoin (T 0) a Q N) β :=
              partitionEntropy_inf_eq_add_condPartitionEntropy μ _ _
          _ ≤ partitionEntropy μ β + (∑ i : Fin (m + 1), (weightedHorizon a i N : ℝ)) * ε :=
              add_le_add_right hcond_wjoin _
      have hlim_L := hT₀.tendsto_partitionEntropy_weightedDynJoin_div ha_nn hQ_meas
      have hlim_R : Tendsto (fun N : ℕ ↦
          (1 / (N : ℝ)) * ((∑ i : Fin (m + 1), (weightedHorizon a i N : ℝ)) * ε)) atTop
          (𝓝 ((∑ i : Fin (m + 1), weightPrefixSum a i) * ε)) := by
        have hsum : Tendsto (fun N : ℕ ↦ ∑ i : Fin (m + 1),
            (weightedHorizon a i N : ℝ) / (N : ℝ)) atTop
            (𝓝 (∑ i : Fin (m + 1), weightPrefixSum a i)) :=
          tendsto_finset_sum_nhds Finset.univ fun i _ ↦ by
            simp_rw [weightedHorizon_def]
            exact tendsto_natCeil_mul_div (ha.weightPrefixSum_pos i).le
        refine (hsum.mul_const ε).congr fun N ↦ ?_
        rw [← Finset.sum_div, one_div, inv_mul_eq_div, div_mul_eq_mul_div]
      have hlim_diff := hlim_L.sub hlim_R
      have hle_diff : ∀ᶠ (N : ℕ) in atTop,
          ((1 / (N : ℝ)) * partitionEntropy μ (Finpartition.weightedDynJoin (T 0) a Q N) -
            (1 / (N : ℝ)) * ((∑ i : Fin (m + 1), (weightedHorizon a i N : ℝ)) * ε)) ≤
            Hseq 𝒰 N := by
        refine (eventually_ge_atTop 1).mono fun (N : ℕ) _ ↦ ?_
        rw [sub_le_iff_le_add]
        calc (1 / (N : ℝ)) * partitionEntropy μ (Finpartition.weightedDynJoin (T 0) a Q N)
            ≤ (1 / (N : ℝ)) * (openCoverStaticEntropy μ (weightedCoverJoin (T 0) τ a 𝒰 N) +
                (∑ i : Fin (m + 1), (weightedHorizon a i N : ℝ)) * ε) :=
              mul_le_mul_of_nonneg_left (hN_bound N) (one_div_nonneg.mpr (Nat.cast_nonneg N))
          _ = Hseq 𝒰 N +
                (1 / (N : ℝ)) * ((∑ i : Fin (m + 1), (weightedHorizon a i N : ℝ)) * ε) := by
              dsimp only [Hseq]
              ring
      have hcobdd_H : atTop.IsCoboundedUnder (· ≥ ·) (Hseq 𝒰) :=
        (hbdd_le_of_adm 𝒰 h𝒰_adm).isCoboundedUnder_ge
      have hliminf_ge :
          (∑ i : Fin (m + 1),
            a i * dynamicalPartitionEntropy (T 0) μ (Finpartition.tailJoin Q i)) -
            (∑ i : Fin (m + 1), weightPrefixSum a i) * ε ≤ Filter.liminf (Hseq 𝒰) atTop :=
        hlim_diff.liminf_eq ▸ liminf_le_liminf hle_diff hlim_diff.isBoundedUnder_ge hcobdd_H
      have hdyn_le : ∑ i : Fin (m + 1),
          a i * dynamicalPartitionEntropy (T i) (μ.map (τ i)) (P i).1 ≤
          ∑ i : Fin (m + 1),
            a i * dynamicalPartitionEntropy (T 0) μ (Finpartition.tailJoin Q i) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (ha_nn i)
        have hτ_mp : MeasurePreserving (τ i) μ (μ.map (τ i)) := ⟨hτ_meas i, rfl⟩
        have hν_prob : IsProbabilityMeasure (μ.map (τ i)) := ⟨by
          rw [Measure.map_apply (hτ_meas i) .univ, Set.preimage_univ, measure_univ]⟩
        have hTi_mp : MeasurePreserving (T i) (μ.map (τ i)) (μ.map (τ i)) := by
          refine ⟨(hTower.continuous_map i).measurable, ?_⟩
          rw [Measure.map_map (hTower.continuous_map i).measurable (hτ_meas i),
            ← (hTower.semiconj_tau i).comp_eq,
            ← Measure.map_map (hτ_meas i) hT₀.measurable, hT₀.map_eq]
        have hsemi := MeasurePreserving.dynamicalPartitionEntropy_semiconj
          hTi_mp hτ_mp (hTower.semiconj_tau i) (P i).2
        rw [hsemi]
        have htail_le : Finpartition.tailJoin Q i ≤ Q i := by
          rw [Finpartition.tailJoin_def]
          exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)
        rw [dynamicalPartitionEntropy_def, dynamicalPartitionEntropy_def]
        refine le_csInf ⟨_, ⟨1, mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
        rintro _ ⟨n, hn, rfl⟩
        have hbdd_n : BddBelow ((fun k : ℕ ↦
            partitionEntropy μ ((Q i).dynamicalRefinement (T 0) k) / (k : ℝ)) '' Set.Ici 1) := by
          refine ⟨0, ?_⟩
          rintro _ ⟨k, _, rfl⟩
          exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg k)
        refine (csInf_le hbdd_n ⟨n, hn, rfl⟩).trans ?_
        refine div_le_div_of_nonneg_right (partitionEntropy_anti (fun _ hA ↦
          (Finpartition.tailJoin Q i).measurableSet_of_mem_dynamicalRefinement
            (fun A hA ↦ Finpartition.measurableSet_of_mem_tailJoin hQ_meas i hA)
            hT₀.measurable n hA) ?_) (Nat.cast_nonneg n)
        clear hn
        induction n with
        | zero => simp [Finpartition.dynamicalRefinement_zero]
        | succ n ih =>
          rw [Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ]
          exact inf_le_inf htail_le (Finpartition.preimage_mono ih (T 0))
      have hreal_bound :
          ∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T i) (μ.map (τ i)) (P i).1 ≤
            Filter.liminf (Hseq 𝒰) atTop + (∑ i : Fin (m + 1), weightPrefixSum a i) * ε := by
        linarith
      calc ((∑ i : Fin (m + 1),
            a i * dynamicalPartitionEntropy (T i) (μ.map (τ i)) (P i).1 : ℝ) : EReal)
          ≤ ((Filter.liminf (Hseq 𝒰) atTop +
              (∑ i : Fin (m + 1), weightPrefixSum a i) * ε : ℝ) : EReal) :=
            EReal.coe_le_coe_iff.mpr hreal_bound
        _ = ((Filter.liminf (Hseq 𝒰) atTop : ℝ) : EReal) +
              (((∑ i : Fin (m + 1), weightPrefixSum a i) * ε : ℝ) : EReal) := EReal.coe_add _ _
        _ ≤ SupLiminf + (((∑ i : Fin (m + 1), weightPrefixSum a i) * ε : ℝ) : EReal) :=
            add_le_add_left (le_iSup₂_of_le
              (f := fun 𝒰 (_ : IsAdm 𝒰) ↦ ((Filter.liminf (Hseq 𝒰) atTop : ℝ) : EReal))
              𝒰 h𝒰_adm le_rfl) _
    have hiSup_ereal :
        (⨆ P : ∀ i : Fin (m + 1), MeasPart i,
          ((∑ i : Fin (m + 1),
            ENNReal.ofReal (a i * dynamicalPartitionEntropy (T i) (μ.map (τ i)) (P i).1) :
            ℝ≥0∞) : EReal)) ≤ SupLiminf := by
      refine iSup_le fun P ↦ ?_
      have hsum_nn : 0 ≤ ∑ i : Fin (m + 1),
          a i * dynamicalPartitionEntropy (T i) (μ.map (τ i)) (P i).1 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) (dynamicalPartitionEntropy_nonneg _ _)
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        mul_nonneg (ha_nn i) (dynamicalPartitionEntropy_nonneg _ _),
        EReal.coe_ennreal_ofReal, max_eq_left hsum_nn]
      generalize hS : SupLiminf = S at hSup_nn hpart_bound
      induction S using EReal.rec with
      | bot => exact absurd hSup_nn (not_le_of_gt (EReal.bot_lt_coe 0))
      | top => exact le_top
      | coe r =>
        rw [EReal.coe_le_coe_iff]
        have hWpos : 0 < ∑ i : Fin (m + 1), weightPrefixSum a i :=
          Finset.sum_pos (fun i _ ↦ ha.weightPrefixSum_pos i) Finset.univ_nonempty
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        have hε : 0 < δ / (∑ i : Fin (m + 1), weightPrefixSum a i) := div_pos hδ hWpos
        have hb := hpart_bound P hε
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hb
        rwa [mul_div_cancel₀ _ hWpos.ne'] at hb
    cases hS : SupLiminf using EReal.rec with
    | bot => exact absurd (hS ▸ hSup_nn) (not_le_of_gt (EReal.bot_lt_coe 0))
    | top => exact le_top
    | coe r =>
      have hr_nn : 0 ≤ r := EReal.coe_le_coe_iff.mp (hS ▸ hSup_nn)
      have hr_coe : ((r : ℝ) : EReal) = ((ENNReal.ofReal r : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hr_nn]
      rw [hr_coe, EReal.coe_ennreal_le_coe_ennreal_iff]
      refine iSup_le fun P ↦ ?_
      have h1 := (le_iSup (fun Q : ∀ i : Fin (m + 1), MeasPart i ↦
        ((∑ i : Fin (m + 1),
          ENNReal.ofReal (a i * dynamicalPartitionEntropy (T i) (μ.map (τ i)) (Q i).1) :
          ℝ≥0∞) : EReal)) P).trans hiSup_ereal
      rw [hS, hr_coe, EReal.coe_ennreal_le_coe_ennreal_iff] at h1
      exact h1
  exact ⟨le_antisymm (hLHS_le_Sup_inf.trans hSup_inf_le_sup) hSup_sup_le_LHS,
    le_antisymm hLHS_le_Sup_inf (hSup_inf_le_sup.trans hSup_sup_le_LHS)⟩

/-- **Finite-entropy $\mathbb{R}$-valued version of Theorem 4.11**:
When every system $(X_i, T_i, \tau_i\mu)$ with $a_i > 0$ has finite Kolmogorov–Sinai entropy,
the weighted Kolmogorov–Sinai entropy $\sum_{i=0}^m a_i h_{\tau_i\mu}(T_i)$ equals the real-valued
open-cover suprema of both the $\limsup$ and $\liminf$ normalized static cover entropies. -/
theorem weightedKolmogorovSinaiEntropy_real_eq_iSup_limsup_and_liminf
    {m : ℕ} {X : Fin (m + 1) → Type u} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {μ : Measure (X 0)} [IsProbabilityMeasure μ] (hT₀ : MeasurePreserving (T 0) μ μ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    (hfin : ∀ i : Fin (m + 1), a i = 0 ∨ kolmogorovSinaiEntropy (T i) (μ.map (τ i)) < ⊤) :
    ((∑ i : Fin (m + 1),
        a i * (kolmogorovSinaiEntropy (T i) (μ.map (τ i))).toReal : ℝ) : EReal) =
      (⨆ (𝒰 : ∀ i, Set (Set (X i)))
        (_ : ∀ i, (𝒰 i).Finite ∧ (∀ U ∈ 𝒰 i, IsOpen U) ∧ IsSetCover Set.univ (𝒰 i)),
        ((Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
          openCoverStaticEntropy μ (weightedCoverJoin (T 0) τ a 𝒰 N)) atTop : ℝ) : EReal)) ∧
    ((∑ i : Fin (m + 1),
        a i * (kolmogorovSinaiEntropy (T i) (μ.map (τ i))).toReal : ℝ) : EReal) =
      (⨆ (𝒰 : ∀ i, Set (Set (X i)))
        (_ : ∀ i, (𝒰 i).Finite ∧ (∀ U ∈ 𝒰 i, IsOpen U) ∧ IsSetCover Set.univ (𝒰 i)),
        ((Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
          openCoverStaticEntropy μ (weightedCoverJoin (T 0) τ a 𝒰 N)) atTop : ℝ) : EReal)) := by
  have ha_nn := (isValidWeights_iff.mp ha).2
  have hterm_eq : ∀ i : Fin (m + 1),
      ((ENNReal.ofReal (a i) * kolmogorovSinaiEntropy (T i) (μ.map (τ i)) : ℝ≥0∞) : EReal) =
        ((a i * (kolmogorovSinaiEntropy (T i) (μ.map (τ i))).toReal : ℝ) : EReal) := by
    intro i
    rcases hfin i with hai0 | hks_lt
    · simp [hai0]
    · calc ((ENNReal.ofReal (a i) * kolmogorovSinaiEntropy (T i) (μ.map (τ i)) : ℝ≥0∞) : EReal)
          = ((ENNReal.ofReal (a i * (kolmogorovSinaiEntropy (T i) (μ.map (τ i))).toReal) :
              ℝ≥0∞) : EReal) := by
            rw [ENNReal.ofReal_mul (ha_nn i), ENNReal.ofReal_toReal hks_lt.ne]
        _ = ((a i * (kolmogorovSinaiEntropy (T i) (μ.map (τ i))).toReal : ℝ) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg (ha_nn i) ENNReal.toReal_nonneg)]
  have hsum_eq :
      (∑ i : Fin (m + 1),
        ((ENNReal.ofReal (a i) * kolmogorovSinaiEntropy (T i) (μ.map (τ i)) : ℝ≥0∞) : EReal)) =
      ((∑ i : Fin (m + 1),
        a i * (kolmogorovSinaiEntropy (T i) (μ.map (τ i))).toReal : ℝ) : EReal) := by
    simp_rw [hterm_eq]; rw [coe_real_finset_sum]
  obtain ⟨h1, h2⟩ := weightedKolmogorovSinaiEntropy_eq_iSup_limsup_and_liminf hTower hT₀ ha
  exact ⟨hsum_eq.symm.trans h1, hsum_eq.symm.trans h2⟩

/-- **Corollary 4.12**: For any factor tower $(X_i, T_i)_{i=0}^m$, any valid weight vector
$\mathbf{a}$, and any $T_0$-invariant Borel probability measure $\mu$ on $X_0$,
$$\sup_{\{\mathcal{U}_i\}_{i=0}^m} \sum_{i=0}^{m} a_i
  h_\mu^+\Bigl(T_0, \bigvee_{j \ge i} \tau_j^{-1}\mathcal{U}_j\Bigr) =
  \sum_{i=0}^{m} a_i h_{\tau_i\mu}(T_i),$$
where the supremum is taken over all tuples of finite open covers $\mathcal{U}_i$ of $X_i$. -/
theorem iSup_weighted_romagnoliOpenCoverEntropy_tailCoverJoin_eq
    {m : ℕ} {X : Fin (m + 1) → Type u} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {μ : Measure (X 0)} [IsProbabilityMeasure μ] (hT₀ : MeasurePreserving (T 0) μ μ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) :
    (⨆ (𝒰 : ∀ i, Set (Set (X i)))
      (_ : ∀ i, (𝒰 i).Finite ∧ (∀ U ∈ 𝒰 i, IsOpen U) ∧ IsSetCover Set.univ (𝒰 i)),
      ((∑ i : Fin (m + 1),
        a i * romagnoliOpenCoverEntropy (T 0) μ (tailCoverJoin τ 𝒰 i) : ℝ) : EReal)) =
    ∑ i : Fin (m + 1),
      ((ENNReal.ofReal (a i) * kolmogorovSinaiEntropy (T i) (μ.map (τ i)) : ℝ≥0∞) : EReal) := by
  have ha_nn := (isValidWeights_iff.mp ha).2
  have hτ_meas : ∀ i, Measurable (τ i) := fun i ↦ (hTower.continuous_tau i).measurable
  obtain ⟨h411, -⟩ := weightedKolmogorovSinaiEntropy_eq_iSup_limsup_and_liminf hTower hT₀ ha
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun 𝒰 h𝒰 ↦ ?_
    rw [coe_real_finset_sum]
    have hcoe_eq : (∑ i : Fin (m + 1),
          ((a i * romagnoliOpenCoverEntropy (T 0) μ (tailCoverJoin τ 𝒰 i) : ℝ) : EReal)) =
        ∑ i : Fin (m + 1), ((ENNReal.ofReal
          (a i * romagnoliOpenCoverEntropy (T 0) μ (tailCoverJoin τ 𝒰 i)) : ℝ≥0∞) : EReal) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EReal.coe_ennreal_ofReal,
        max_eq_left (mul_nonneg (ha_nn i) (romagnoliOpenCoverEntropy_nonneg _ _ _))]
    rw [hcoe_eq]
    exact weighted_romagnoliOpenCoverEntropy_tailCoverJoin_le hTower hT₀ ha
      (fun i ↦ (h𝒰 i).1) (fun i ↦ (h𝒰 i).2.1) (fun i ↦ (h𝒰 i).2.2)
  · rw [h411]
    refine iSup₂_le fun 𝒰 h𝒰 ↦ ?_
    have hle := limsup_weightedCoverStaticEntropy_div_le_tail hT₀ hτ_meas ha
      (fun i ↦ (h𝒰 i).1) (fun i V hV ↦ ((h𝒰 i).2.1 V hV).measurableSet) (fun i ↦ (h𝒰 i).2.2)
    exact (EReal.coe_le_coe_iff.mpr hle).trans (le_iSup₂_of_le 𝒰 h𝒰 le_rfl)

end Papers.arxiv_2307_08021
