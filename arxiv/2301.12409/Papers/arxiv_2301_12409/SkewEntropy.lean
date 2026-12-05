module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wen Huang, Song Shao, and Xiangdong Ye,
"A counterexample on polynomial multiple convergence without commutativity",
arXiv:2301.12409 (staged post-referee revision; initial arXiv date 2023-01-29),
https://arxiv.org/abs/2301.12409. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2301_12409.SkewErgodicity

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Zero Kolmogorov–Sinai Entropy of the Skew-Product Transformation

Formalization of the zero-entropy half of Proposition 2.1 in Huang, Shao,
and Ye (`arXiv:2301.12409`): for an irrational rotation `y ↦ y + α` on `𝕋` and an integrable
zero-mean integer-valued cocycle `f : 𝕋 → ℤ` with `g = 2 f`, the skew-product transformation
`T(y, ω) = (y + α, σ^{g(y)} ω)` on `(𝕋 × Σ, m × ν)` has zero Kolmogorov–Sinai metric entropy.

## Main declarations

- `Papers.arxiv_2301_12409.kolmogorovSinaiEntropy_skewMap_eq_zero`: proof that
  `kolmogorovSinaiEntropy (skewMap α (hf_meas.const_mul 2)) phaseMeas = 0`.

## Source correspondence

`main.tex`:
- Proposition 2.1 (`\label{prop-zero}`, lines 384–386 and 438–473):
  `kolmogorovSinaiEntropy_skewMap_eq_zero`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology symmDiff

namespace Papers.arxiv_2301_12409

section FiberConditionalEntropy

private lemma integrable_finset_sum_of {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    convert h1 using 1
    ext a
    exact Finset.sum_insert hi

private lemma integral_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsum : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hsum, integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_of s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma sum_erase_empty_image {α X M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set X) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩,
      fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := by
    intro a₁ h₁ a₂ h₂ h12
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, Finset.sum_image hinj,
    ← Finset.sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    Finset.sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (Finset.mem_filter.mp ha).2, hg],
    add_zero]

private lemma sum_parts_inf {X M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Set.univ : Set X)) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  rw [Finpartition.parts_inf, Set.bot_eq_empty,
    sum_erase_empty_image (P.parts ×ˢ Q.parts) (fun bc ↦ bc.1 ∩ bc.2)
      (fun bc₁ h₁ bc₂ h₂ hne ↦ ?_) g hg,
    ← Finset.sum_product']
  rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
  · exact (P.disjoint (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1 h1).mono
      Set.inter_subset_left Set.inter_subset_left
  · exact (Q.disjoint (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2
      fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right

private lemma sum_measureReal_inter_parts {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {B : Set X} (hB : MeasurableSet B) :
    ∑ A ∈ P.parts, μ.real (A ∩ B) = μ.real B := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  have hunion : (⋃ A ∈ P.parts, A ∩ B) = B :=
    Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right) fun x hxB ↦
      let ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
      Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩
  conv_rhs => rw [← hunion]
  exact (measureReal_biUnion_finset (μ := μ) (f := fun A ↦ A ∩ B)
    (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
    (fun A hA ↦ (hP A hA).inter hB)).symm

private noncomputable def condPartTerm {X : Type*} [MeasurableSpace X] (μ : Measure X) (A : Set X)
    (Q : Finpartition (Set.univ : Set X)) : ℝ :=
  ∑ B ∈ Q.parts, μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B)

private lemma condPartitionEntropy_eq_sum_condPartTerm {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    condPartitionEntropy μ P Q = ∑ A ∈ P.parts, condPartTerm μ A Q := by
  rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def,
    sum_parts_inf P Q _ (by simp), Finset.sum_comm]
  have hterm (B : Set X) (hB : B ∈ Q.parts) : ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) =
      Real.negMulLog (μ.real B) +
        ∑ A ∈ P.parts, μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
    by_cases hB0 : μ.real B = 0
    · have hAB0 (A : Set X) : μ.real (A ∩ B) = 0 := le_antisymm
        ((measureReal_mono (μ := μ) Set.inter_subset_right).trans_eq hB0) measureReal_nonneg
      rw [Finset.sum_eq_zero fun A _ ↦ by rw [hAB0 A, Real.negMulLog_zero], hB0,
        Real.negMulLog_zero, zero_add, Finset.sum_eq_zero fun _ _ ↦ by simp]
    · have hexp (A : Set X) (_ : A ∈ P.parts) : Real.negMulLog (μ.real (A ∩ B)) =
          (μ.real (A ∩ B) / μ.real B) * Real.negMulLog (μ.real B) +
            μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
        conv_lhs => rw [show μ.real (A ∩ B) = μ.real B * (μ.real (A ∩ B) / μ.real B) from
          (mul_div_cancel₀ _ hB0).symm]
        exact Real.negMulLog_mul _ _
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        sum_measureReal_inter_parts hP (hQ B hB), div_self hB0, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_sub_cancel_left, Finset.sum_comm]
  rfl

private lemma condPartTerm_mono {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {Q R : Finpartition (Set.univ : Set X)} {A : Set X}
    (hA : MeasurableSet A) (hR : ∀ C ∈ R.parts, MeasurableSet C) (hRQ : R ≤ Q) :
    condPartTerm μ A R ≤ condPartTerm μ A Q := by
  classical
  have hbi : R.parts = Q.parts.biUnion fun B ↦ R.parts.filter (· ⊆ B) :=
    Finset.Subset.antisymm
      (fun C hC ↦ let ⟨B, hB, hCB⟩ := hRQ hC
        Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_filter.mpr ⟨hC, hCB⟩⟩)
      (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
  have hdisj : (Q.parts : Set (Set X)).PairwiseDisjoint fun B ↦ R.parts.filter (· ⊆ B) :=
    fun B₁ h₁ B₂ h₂ hne ↦ Finset.disjoint_left.mpr fun C hC₁ hC₂ ↦ R.ne_bot
      (Finset.mem_filter.mp hC₁).1 (Set.bot_eq_empty ▸ disjoint_self.mp ((Q.disjoint h₁ h₂ hne).mono
        (Finset.mem_filter.mp hC₁).2 (Finset.mem_filter.mp hC₂).2))
  dsimp only [condPartTerm]
  nth_rw 1 [hbi]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum fun B hB ↦ ?_
  let S := R.parts.filter (· ⊆ B)
  have hBM := Finpartition.measurableSet_of_mem_of_le hR hRQ hB
  have hsumD (D : Set X) (hD : MeasurableSet D) : ∑ C ∈ S, μ.real (D ∩ C) = μ.real (D ∩ B) := by
    have hrest : ∑ C ∈ R.parts.filter (fun C ↦ ¬C ⊆ B), μ.real (C ∩ (D ∩ B)) = 0 :=
      Finset.sum_eq_zero fun C hC ↦ by
        rcases Finpartition.inter_part_eq_self_or_eq_empty_of_le hRQ
          (Finset.mem_filter.mp hC).1 hB with hCB | hCB
        · exact absurd (Set.inter_eq_left.mp hCB) (Finset.mem_filter.mp hC).2
        · rw [show C ∩ (D ∩ B) = D ∩ (C ∩ B) by ac_rfl, hCB, Set.inter_empty, measureReal_empty]
    rw [← sum_measureReal_inter_parts (μ := μ) hR (hD.inter hBM),
      ← Finset.sum_filter_add_sum_filter_not R.parts (· ⊆ B), hrest, add_zero]
    exact Finset.sum_congr rfl fun C hC ↦ by
      rw [Set.inter_left_comm, Set.inter_eq_left.mpr (Finset.mem_filter.mp hC).2]
  by_cases hB0 : μ.real B = 0
  · rw [Finset.sum_eq_zero fun C hC ↦ by
      rw [le_antisymm ((measureReal_mono (μ := μ) (Finset.mem_filter.mp hC).2).trans_eq hB0)
        measureReal_nonneg, zero_mul], hB0, zero_mul]
  · have hw1 : ∑ C ∈ S, μ.real C / μ.real B = 1 := by
      rw [← Finset.sum_div, show ∑ C ∈ S, μ.real C = μ.real B by simpa using hsumD Set.univ .univ,
        div_self hB0]
    have hj := Real.concaveOn_negMulLog.le_map_sum (p := fun C ↦ μ.real (A ∩ C) / μ.real C)
      (fun _ _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg) hw1
      fun _ _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg
    have hpt (C : Set X) (_ : C ∈ S) : (μ.real C / μ.real B) • (μ.real (A ∩ C) / μ.real C) =
        μ.real (A ∩ C) / μ.real B := by
      simp only [smul_eq_mul]
      by_cases hC0 : μ.real C = 0
      · simp [hC0, le_antisymm ((measureReal_mono (μ := μ) Set.inter_subset_right).trans_eq hC0)
          measureReal_nonneg]
      · exact div_mul_div_cancel₀' hC0 _ _
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_div, hsumD A hA] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (measureReal_nonneg (μ := μ) (s := B))
    rw [Finset.mul_sum] at hmul
    exact (Finset.sum_congr rfl fun C _ ↦ by
      simp only [smul_eq_mul]
      rw [← mul_assoc, mul_div_cancel₀ _ hB0]).le.trans hmul

private noncomputable def fibPartition (P : Finpartition (Set.univ : Set PhaseSpace))
    (y : Circle) : Finpartition (Set.univ : Set ShiftSpace) := by
  refine Finpartition.ofErase (P.parts.image fun E ↦ Prod.mk y ⁻¹' E) ?_ ?_
  · refine Finset.supIndep_iff_pairwiseDisjoint.mpr fun s hs t ht hst ↦ ?_
    obtain ⟨E₁, hE₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
    obtain ⟨E₂, hE₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    exact (P.disjoint hE₁ hE₂ fun hE ↦ hst (by rw [hE])).preimage (Prod.mk y)
  · ext ω
    rw [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion]
    simp only [Finset.mem_coe, Finset.mem_image, Set.mem_preimage, exists_exists_and_eq_and,
      Set.mem_univ, iff_true]
    have hmem : (y, ω) ∈ P.parts.sup id := by rw [P.sup_parts]; exact Set.mem_univ (y, ω)
    rw [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion] at hmem
    obtain ⟨E, hE, hyω⟩ := hmem
    exact ⟨E, hE, hyω⟩

private lemma parts_fibPartition (P : Finpartition (Set.univ : Set PhaseSpace)) (y : Circle) :
    (fibPartition P y).parts = (P.parts.image fun E ↦ Prod.mk y ⁻¹' E).erase ∅ := rfl

private lemma measurableSet_of_mem_fibPartition
    {P : Finpartition (Set.univ : Set PhaseSpace)} (hP : ∀ E ∈ P.parts, MeasurableSet E)
    (y : Circle) {B : Set ShiftSpace} (hB : B ∈ (fibPartition P y).parts) : MeasurableSet B := by
  rw [parts_fibPartition, Finset.mem_erase, Finset.mem_image] at hB
  obtain ⟨_, E, hE, rfl⟩ := hB
  exact (hP E hE).preimage measurable_prodMk_left

private lemma sum_negMulLog_fiber_eq_partitionEntropy
    (P : Finpartition (Set.univ : Set PhaseSpace)) (y : Circle) :
    ∑ E ∈ P.parts, Real.negMulLog (shiftMeas.real (Prod.mk y ⁻¹' E)) =
      partitionEntropy shiftMeas (fibPartition P y) := by
  classical
  rw [partitionEntropy_def, parts_fibPartition]
  have heq : (P.parts.image fun E ↦ Prod.mk y ⁻¹' E).erase ∅ =
      (P.parts.filter fun E ↦ Prod.mk y ⁻¹' E ≠ ∅).image (fun E ↦ Prod.mk y ⁻¹' E) := by
    ext B
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨hB, E, hE, h⟩ ↦ ⟨E, ⟨hE, h ▸ hB⟩, h⟩,
      fun ⟨E, ⟨hE, hne⟩, h⟩ ↦ ⟨h ▸ hne, E, hE, h⟩⟩
  have hinj : Set.InjOn (fun E : Set PhaseSpace ↦ Prod.mk y ⁻¹' E)
      ↑(P.parts.filter fun E ↦ Prod.mk y ⁻¹' E ≠ ∅) := by
    intro E₁ h₁ E₂ h₂ h12
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    by_contra hne
    have hd : Disjoint (Prod.mk y ⁻¹' E₁) (Prod.mk y ⁻¹' E₂) :=
      (P.disjoint h₁.1 h₂.1 hne).preimage (Prod.mk y)
    dsimp only at h12
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, Finset.sum_image hinj,
    ← Finset.sum_filter_add_sum_filter_not P.parts (fun E ↦ Prod.mk y ⁻¹' E ≠ ∅),
    Finset.sum_eq_zero (s := P.parts.filter fun E ↦ ¬Prod.mk y ⁻¹' E ≠ ∅) fun E hE ↦ by
      rw [Classical.not_not.mp (Finset.mem_filter.mp hE).2, measureReal_empty,
        Real.negMulLog_zero],
    add_zero]

private lemma fibPartition_inf (P₁ P₂ : Finpartition (Set.univ : Set PhaseSpace))
    (y : Circle) : fibPartition (P₁ ⊓ P₂) y = fibPartition P₁ y ⊓ fibPartition P₂ y := by
  ext B
  simp only [parts_fibPartition, Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty,
    Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨hB, _, ⟨_, E₁, E₂, ⟨hE₁, hE₂⟩, rfl⟩, rfl⟩
    rw [Set.preimage_inter] at hB ⊢
    refine ⟨hB, Prod.mk y ⁻¹' E₁, Prod.mk y ⁻¹' E₂, ⟨⟨?_, E₁, hE₁, rfl⟩, ⟨?_, E₂, hE₂, rfl⟩⟩, rfl⟩
    · intro h1; exact hB (by rw [h1, Set.empty_inter])
    · intro h2; exact hB (by rw [h2, Set.inter_empty])
  · rintro ⟨hB, _, _, ⟨⟨_, E₁, hE₁, rfl⟩, ⟨_, E₂, hE₂, rfl⟩⟩, rfl⟩
    rw [← Set.preimage_inter] at hB ⊢
    refine ⟨hB, E₁ ∩ E₂, ⟨?_, E₁, E₂, ⟨hE₁, hE₂⟩, rfl⟩, rfl⟩
    intro h12; exact hB (by rw [h12, Set.preimage_empty])

private lemma fibPartition_preimage_top_prod_iterate (α : Circle) {g : Circle → ℤ}
    (hg : Measurable g) (R : Finpartition (Set.univ : Set ShiftSpace)) (n : ℕ) (y : Circle) :
    fibPartition
        ((finpartitionProd (⊤ : Finpartition (Set.univ : Set Circle)) R).preimage
          ((skewMap α hg)^[n])) y =
      R.preimage (shiftPow (birkhoffSum (· + α) g n y)) := by
  ext B
  simp only [parts_fibPartition, Finpartition.mem_parts_preimage_iff,
    mem_parts_finpartitionProd_iff,
    Finpartition.parts_top (Set.univ_nonempty.ne_empty : (Set.univ : Set Circle) ≠ ⊥),
    Finset.mem_singleton, exists_eq_left, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hB, _, ⟨_, _, ⟨C, hC, rfl⟩, rfl⟩, rfl⟩
    have hpre : Prod.mk y ⁻¹' (((skewMap α hg)^[n]) ⁻¹' (Set.univ ×ˢ C)) =
        (shiftPow (birkhoffSum (· + α) g n y)) ⁻¹' C := by
      ext ω
      simp [skewMap_iterate_apply]
    refine ⟨hB, C, hC, hpre.symm⟩
  · rintro ⟨hB, C, hC, rfl⟩
    have hpre : Prod.mk y ⁻¹' (((skewMap α hg)^[n]) ⁻¹' (Set.univ ×ˢ C)) =
        (shiftPow (birkhoffSum (· + α) g n y)) ⁻¹' C := by
      ext ω
      simp [skewMap_iterate_apply]
    refine ⟨hB, ((skewMap α hg)^[n]) ⁻¹' (Set.univ ×ˢ C), ⟨?_, Set.univ ×ˢ C, ⟨C, hC, rfl⟩, rfl⟩,
      hpre⟩
    intro hemp
    exact hB (by rw [← hpre, hemp, Set.preimage_empty])

private lemma fibPartition_dynamicalRefinement_skewMap (α : Circle) {g : Circle → ℤ}
    (hg : Measurable g) (R : Finpartition (Set.univ : Set ShiftSpace)) (N : ℕ) (y : Circle) :
    fibPartition
        ((finpartitionProd (⊤ : Finpartition (Set.univ : Set Circle)) R).dynamicalRefinement
          (skewMap α hg) N) y =
      (Finset.range N).inf (fun n ↦ R.preimage (shiftPow (birkhoffSum (· + α) g n y))) := by
  induction N with
  | zero =>
    rw [Finpartition.dynamicalRefinement_zero, Finset.range_zero, Finset.inf_empty]
    ext B
    simp only [parts_fibPartition,
      Finpartition.parts_top
        (Set.univ_nonempty.ne_empty : (Set.univ : Set PhaseSpace) ≠ ⊥),
      Finpartition.parts_top
        (Set.univ_nonempty.ne_empty : (Set.univ : Set ShiftSpace) ≠ ⊥),
      Finset.mem_erase, Finset.mem_image, Finset.mem_singleton, exists_eq_left,
      Set.preimage_univ]
    exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ Set.univ_nonempty.ne_empty, h.symm⟩⟩
  | succ N ih =>
    rw [Finpartition.dynamicalRefinement_add _ _ N 1, Finpartition.dynamicalRefinement_one,
      fibPartition_inf, ih, fibPartition_preimage_top_prod_iterate, Finset.range_add_one,
      Finset.inf_insert, inf_comm]

private lemma card_parts_finset_inf_le {X : Type*} {ι : Type*} (s : Finset ι)
    (F : ι → Finpartition (Set.univ : Set X)) (m : ℕ) (hm : ∀ i ∈ s, (F i).parts.card ≤ m) :
    (s.inf F).parts.card ≤ m ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, Finset.card_empty, pow_zero]
    exact (Finset.card_le_card (Finpartition.parts_top_subset Set.univ)).trans_eq
      (Finset.card_singleton _)
  | @insert a s ha ih =>
    rw [Finset.inf_insert, Finset.card_insert_of_notMem ha, pow_succ']
    refine (Finpartition.card_parts_inf_le_mul (F a) (s.inf F)).trans ?_
    exact Nat.mul_le_mul (hm a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hm i (Finset.mem_insert_of_mem hi))

private lemma card_parts_fibPartition_dynamicalRefinement_le (α : Circle) {g : Circle → ℤ}
    (hg : Measurable g) (K N : ℕ) (y : Circle) :
    (fibPartition ((finpartitionProd (⊤ : Finpartition (Set.univ : Set Circle))
        (symCylinderPartition K)).dynamicalRefinement (skewMap α hg) N) y).parts.card ≤
      2 ^ ((2 * K + 1) * birkhoffRangeCard α g N y) := by
  classical
  rw [fibPartition_dynamicalRefinement_skewMap]
  let vals : Finset ℤ := (Finset.range N).image (fun n ↦ birkhoffSum (· + α) g n y)
  have hinf_eq :
      (Finset.range N).inf (fun n ↦ (symCylinderPartition K).preimage
        (shiftPow (birkhoffSum (· + α) g n y))) =
      vals.inf (fun z ↦ (symCylinderPartition K).preimage (shiftPow z)) := by
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf fun z hz ↦ ?_
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.inf_le hn
    · refine Finset.le_inf fun n hn ↦ ?_
      exact Finset.inf_le (Finset.mem_image.mpr ⟨n, hn, rfl⟩)
  rw [hinf_eq, pow_mul]
  refine card_parts_finset_inf_le vals _ (2 ^ (2 * K + 1)) fun z _ ↦ ?_
  calc ((symCylinderPartition K).preimage (shiftPow z)).parts.card
      ≤ (symCylinderPartition K).parts.card := by
        rw [Finpartition.parts_preimage]
        exact (Finset.card_le_card (Finset.erase_subset _ _)).trans Finset.card_image_le
    _ = 2 ^ (2 * K + 1) := card_parts_symCylinderPartition K

private noncomputable def refineByFinset (Q : Finpartition (Set.univ : Set Circle))
    (F : Finset (Set Circle)) : Finpartition (Set.univ : Set Circle) :=
  Q ⊓ F.inf fun A ↦ Finpartition.bipartition A

private lemma refineByFinset_le (Q : Finpartition (Set.univ : Set Circle))
    (F : Finset (Set Circle)) : refineByFinset Q F ≤ Q :=
  inf_le_left

private lemma measurableSet_of_mem_refineByFinset
    {Q : Finpartition (Set.univ : Set Circle)} (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    {F : Finset (Set Circle)} (hF : ∀ A ∈ F, MeasurableSet A) :
    ∀ B ∈ (refineByFinset Q F).parts, MeasurableSet B := by
  classical
  have hFinf : ∀ C ∈ (F.inf fun A ↦ Finpartition.bipartition A).parts, MeasurableSet C := by
    induction F using Finset.induction_on with
    | empty =>
      intro C hC
      rw [Finset.inf_empty] at hC
      exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hC)) ▸
        MeasurableSet.univ
    | @insert A F ha ih =>
      intro C hC
      rw [Finset.inf_insert] at hC
      exact Finpartition.measurableSet_of_mem_inf
        (fun _ ↦ Finpartition.measurableSet_of_mem_bipartition (hF A (Finset.mem_insert_self A F)))
        (ih fun A' hA' ↦ hF A' (Finset.mem_insert_of_mem hA')) hC
  exact fun _ hB ↦ Finpartition.measurableSet_of_mem_inf hQ hFinf hB

private lemma subset_or_subset_compl_of_mem_refineByFinset
    (Q : Finpartition (Set.univ : Set Circle)) (F : Finset (Set Circle))
    {B : Set Circle} (hB : B ∈ (refineByFinset Q F).parts) {A : Set Circle} (hA : A ∈ F) :
    B ⊆ A ∨ B ⊆ Aᶜ := by
  have hle : refineByFinset Q F ≤ Finpartition.bipartition A :=
    inf_le_right.trans (Finset.inf_le hA)
  obtain ⟨C, hC, hBC⟩ := hle hB
  rw [Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert,
    Finset.mem_singleton] at hC
  rcases hC.2 with rfl | rfl
  · exact Or.inl hBC
  · exact Or.inr hBC

private lemma setIntegral_biUnion_finset_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {t : ι → Set α} (ht : ∀ i ∈ s, MeasurableSet (t i))
    (hdisj : (s : Set ι).PairwiseDisjoint t) {f : α → ℝ} (hf : Integrable f μ) :
    ∫ x in ⋃ i ∈ s, t i, f x ∂μ = ∑ i ∈ s, ∫ x in t i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hunion : (⋃ j ∈ insert i s, t j) = t i ∪ ⋃ j ∈ s, t j := by
      ext x; simp
    have hdisj_i : Disjoint (t i) (⋃ j ∈ s, t j) :=
      Set.disjoint_iUnion₂_right.mpr fun j hj ↦
        hdisj (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
          (ne_of_mem_of_not_mem hj hi).symm
    have hmeas_s : MeasurableSet (⋃ j ∈ s, t j) :=
      Finset.measurableSet_biUnion s fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)
    rw [hunion, setIntegral_union hdisj_i hmeas_s hf.integrableOn hf.integrableOn,
      Finset.sum_insert hi, ih (fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert i s)))]

private lemma condPartTerm_finpartitionProd_top_le_of_cell
    {Q_Y : Finpartition (Set.univ : Set Circle)} (hQY_meas : ∀ B ∈ Q_Y.parts, MeasurableSet B)
    {L : ℕ} (hL_pos : (0 : ℝ) < L) {γ η : ℝ} (hL_inv : 1 / (L : ℝ) < γ)
    (hunif : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      dist x y < γ → dist (Real.negMulLog x) (Real.negMulLog y) < η)
    {E : Set PhaseSpace} (hE_meas : MeasurableSet E)
    (hB_in_cell : ∀ B ∈ Q_Y.parts, ∃ k < L, ∀ y ∈ B,
      (k : ℝ) / (L : ℝ) ≤ shiftMeas.real (Prod.mk y ⁻¹' E) ∧
        shiftMeas.real (Prod.mk y ⁻¹' E) ≤ ((k + 1 : ℕ) : ℝ) / (L : ℝ)) :
    condPartTerm phaseMeas E
        (finpartitionProd Q_Y (⊤ : Finpartition (Set.univ : Set ShiftSpace))) ≤
      (∫ y, Real.negMulLog (shiftMeas.real (Prod.mk y ⁻¹' E)) ∂circleMeas) + η := by
  classical
  let p : Circle → ℝ := fun y ↦ shiftMeas.real (Prod.mk y ⁻¹' E)
  have hp_meas : Measurable p := (measurable_measure_prodMk_left hE_meas).ennreal_toReal
  have hp_nonneg : ∀ y, 0 ≤ p y := fun _ ↦ measureReal_nonneg
  have hp_le_one : ∀ y, p y ≤ 1 := fun y ↦
    (measureReal_mono (μ := shiftMeas) (Set.subset_univ _)).trans_eq (by simp [Measure.real])
  have hint_negMulLog : Integrable (fun y ↦ Real.negMulLog (p y)) circleMeas := by
    refine Integrable.of_bound
      ((Real.continuous_negMulLog.measurable.comp hp_meas).aestronglyMeasurable) 1 ?_
    refine Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg (hp_nonneg y) (hp_le_one y))]
    exact (Real.negMulLog_le_one_sub_self (hp_nonneg y)).trans (by linarith [hp_nonneg y])
  have hinj_prod : Set.InjOn (fun ab : Set Circle × Set ShiftSpace ↦ ab.1 ×ˢ ab.2)
      ↑(Q_Y.parts.map (Function.Embedding.sectL (Set Circle) (Set.univ : Set ShiftSpace))) := by
    rintro ⟨B₁, S₁⟩ h₁ ⟨B₂, S₂⟩ h₂ h
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe,
      Function.Embedding.sectL_apply, Prod.mk.injEq] at h₁ h₂
    obtain ⟨B₁', -, rfl, rfl⟩ := h₁
    obtain ⟨B₂', -, rfl, rfl⟩ := h₂
    refine Prod.ext ?_ rfl
    ext y
    have hy := Set.ext_iff.mp h (y, Classical.arbitrary ShiftSpace)
    simpa using hy
  dsimp only [condPartTerm]
  rw [parts_finpartitionProd,
    Finpartition.parts_top (Set.univ_nonempty.ne_empty : (Set.univ : Set ShiftSpace) ≠ ⊥),
    Finset.product_singleton, Finset.sum_image hinj_prod, Finset.sum_map]
  have hpiece : ∀ B ∈ Q_Y.parts,
      phaseMeas.real (B ×ˢ (Set.univ : Set ShiftSpace)) *
        Real.negMulLog (phaseMeas.real (E ∩ (B ×ˢ Set.univ)) /
          phaseMeas.real (B ×ˢ Set.univ)) ≤
      ∫ y in B, (Real.negMulLog (p y) + η) ∂circleMeas := by
    intro B hB
    have hB_meas : MeasurableSet B := hQY_meas B hB
    have hB_vol : phaseMeas.real (B ×ˢ (Set.univ : Set ShiftSpace)) = circleMeas.real B := by
      simp [phaseMeas_def, Measure.real, Measure.prod_prod]
    have hEB_vol : phaseMeas.real (E ∩ (B ×ˢ (Set.univ : Set ShiftSpace))) =
        ∫ y in B, p y ∂circleMeas := by
      have hprod := Measure.prod_apply (μ := circleMeas) (ν := shiftMeas)
        (hE_meas.inter (hB_meas.prod MeasurableSet.univ))
      have hfib : ∀ y : Circle,
          shiftMeas (Prod.mk y ⁻¹' (E ∩ (B ×ˢ (Set.univ : Set ShiftSpace)))) =
            B.indicator (fun y ↦ shiftMeas (Prod.mk y ⁻¹' E)) y := by
        intro y
        by_cases hy : y ∈ B
        · have : Prod.mk y ⁻¹' (E ∩ (B ×ˢ Set.univ)) = Prod.mk y ⁻¹' E := by ext ω; simp [hy]
          rw [this, Set.indicator_of_mem hy]
        · have : Prod.mk y ⁻¹' (E ∩ (B ×ˢ Set.univ)) = ∅ := by ext ω; simp [hy]
          rw [this, measure_empty, Set.indicator_of_notMem hy]
      rw [phaseMeas_def, Measure.real, hprod]
      simp_rw [hfib]
      rw [lintegral_indicator hB_meas,
        integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ measureReal_nonneg)
          hp_meas.aestronglyMeasurable.restrict]
      congr 1
      refine setLIntegral_congr_fun hB_meas fun y _ ↦ ?_
      dsimp only [p, Measure.real]
      exact (ENNReal.ofReal_toReal (measure_ne_top shiftMeas _)).symm
    rw [hB_vol, hEB_vol]
    by_cases hB_zero : circleMeas B = 0
    · have hB0 : circleMeas.real B = 0 := by simp [Measure.real, hB_zero]
      rw [hB0, zero_mul, Measure.restrict_eq_zero.mpr hB_zero, integral_zero_measure]
    · have hB_pos : 0 < circleMeas.real B :=
        ENNReal.toReal_pos hB_zero (measure_ne_top circleMeas B)
      obtain ⟨k, hk, hBk⟩ := hB_in_cell B hB
      let avg : ℝ := (∫ y in B, p y ∂circleMeas) / circleMeas.real B
      have havg_lo : (k : ℝ) / (L : ℝ) ≤ avg := by
        rw [le_div_iff₀ hB_pos]
        calc ((k : ℝ) / (L : ℝ)) * circleMeas.real B
            = ∫ _ in B, ((k : ℝ) / (L : ℝ)) ∂circleMeas := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ y in B, p y ∂circleMeas :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top circleMeas B))
                (Integrable.integrableOn (Integrable.of_bound
                  hp_meas.aestronglyMeasurable 1
                  (Eventually.of_forall fun y ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hp_nonneg y)]; exact hp_le_one y)))
                hB_meas fun y hy ↦ (hBk y hy).1
      have havg_hi : avg ≤ ((k + 1 : ℕ) : ℝ) / (L : ℝ) := by
        rw [div_le_iff₀ hB_pos]
        calc ∫ y in B, p y ∂circleMeas
            ≤ ∫ _ in B, (((k + 1 : ℕ) : ℝ) / (L : ℝ)) ∂circleMeas :=
              setIntegral_mono_on
                (Integrable.integrableOn (Integrable.of_bound
                  hp_meas.aestronglyMeasurable 1
                  (Eventually.of_forall fun y ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hp_nonneg y)]; exact hp_le_one y)))
                (integrableOn_const (measure_ne_top circleMeas B))
                hB_meas fun y hy ↦ (hBk y hy).2
          _ = (((k + 1 : ℕ) : ℝ) / (L : ℝ)) * circleMeas.real B := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      have havg_mem : avg ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨le_trans (by positivity) havg_lo, havg_hi.trans ?_⟩
        rw [div_le_one hL_pos]
        exact_mod_cast hk
      have hpt : ∀ y ∈ B, Real.negMulLog avg ≤ Real.negMulLog (p y) + η := by
        intro y hy
        have hdist : dist avg (p y) < γ := by
          rw [Real.dist_eq, abs_lt]
          have hy1 := (hBk y hy).1
          have hy2 := (hBk y hy).2
          have hstep : ((k + 1 : ℕ) : ℝ) / (L : ℝ) - (k : ℝ) / (L : ℝ) = 1 / (L : ℝ) := by
            push_cast; ring
          constructor <;> linarith
        have hd := hunif avg havg_mem (p y) ⟨hp_nonneg y, hp_le_one y⟩ hdist
        rw [Real.dist_eq] at hd
        linarith [(le_abs_self _).trans_lt hd]
      calc circleMeas.real B * Real.negMulLog avg
          = ∫ _ in B, Real.negMulLog avg ∂circleMeas := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in B, (Real.negMulLog (p y) + η) ∂circleMeas :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top circleMeas B))
              (hint_negMulLog.integrableOn.add
                (integrableOn_const (measure_ne_top circleMeas B)))
              hB_meas hpt
  have hdisj : (Q_Y.parts : Set (Set Circle)).PairwiseDisjoint id := fun _ h₁ _ h₂ hne ↦
    Q_Y.disjoint h₁ h₂ hne
  have huniv_eq : (⋃ B ∈ Q_Y.parts, B) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using Q_Y.sup_parts
  calc ∑ B ∈ Q_Y.parts,
        phaseMeas.real (B ×ˢ (Set.univ : Set ShiftSpace)) *
          Real.negMulLog (phaseMeas.real (E ∩ (B ×ˢ Set.univ)) /
            phaseMeas.real (B ×ˢ Set.univ))
      ≤ ∑ B ∈ Q_Y.parts, ∫ y in B, (Real.negMulLog (p y) + η) ∂circleMeas :=
        Finset.sum_le_sum hpiece
    _ = ∫ y in ⋃ B ∈ Q_Y.parts, B, (Real.negMulLog (p y) + η) ∂circleMeas :=
        (setIntegral_biUnion_finset_eq Q_Y.parts hQY_meas hdisj
          (hint_negMulLog.add (integrable_const η))).symm
    _ = ∫ y, (Real.negMulLog (p y) + η) ∂circleMeas := by
        rw [huniv_eq, Measure.restrict_univ]
    _ = (∫ y, Real.negMulLog (p y) ∂circleMeas) + η := by
        rw [integral_add hint_negMulLog (integrable_const η), integral_const]
        simp

private lemma exists_refinement_cell_cover
    (P_X : Finpartition (Set.univ : Set PhaseSpace)) (hPX : ∀ E ∈ P_X.parts, MeasurableSet E)
    (P_Y : Finpartition (Set.univ : Set Circle)) (hPY : ∀ B ∈ P_Y.parts, MeasurableSet B)
    {L : ℕ} (hL_pos : (0 : ℝ) < L) :
    ∃ Q_Y : Finpartition (Set.univ : Set Circle),
      Q_Y ≤ P_Y ∧ (∀ B ∈ Q_Y.parts, MeasurableSet B) ∧
      ∀ E ∈ P_X.parts, ∀ B ∈ Q_Y.parts, ∃ k < L, ∀ y ∈ B,
        (k : ℝ) / (L : ℝ) ≤ shiftMeas.real (Prod.mk y ⁻¹' E) ∧
          shiftMeas.real (Prod.mk y ⁻¹' E) ≤ ((k + 1 : ℕ) : ℝ) / (L : ℝ) := by
  classical
  let p : Set PhaseSpace → Circle → ℝ := fun E y ↦ shiftMeas.real (Prod.mk y ⁻¹' E)
  have hp_meas : ∀ E ∈ P_X.parts, Measurable (p E) := fun E hE ↦
    (measurable_measure_prodMk_left (hPX E hE)).ennreal_toReal
  have hp_nonneg : ∀ E y, 0 ≤ p E y := fun _ _ ↦ measureReal_nonneg
  have hp_le_one : ∀ E y, p E y ≤ 1 := fun E y ↦
    (measureReal_mono (μ := shiftMeas) (Set.subset_univ _)).trans_eq (by simp [Measure.real])
  let cell (E : Set PhaseSpace) (k : ℕ) : Set Circle :=
    {y : Circle | (k : ℝ) / (L : ℝ) ≤ p E y ∧ p E y ≤ ((k + 1 : ℕ) : ℝ) / (L : ℝ)}
  let F : Finset (Set Circle) :=
    (P_X.parts ×ˢ Finset.range L).image fun Ek ↦ cell Ek.1 Ek.2
  have hF_meas : ∀ A ∈ F, MeasurableSet A := by
    intro A hA
    obtain ⟨⟨E, k⟩, hEk, rfl⟩ := Finset.mem_image.mp hA
    have hE := (Finset.mem_product.mp hEk).1
    exact (measurableSet_le measurable_const (hp_meas E hE)).inter
      (measurableSet_le (hp_meas E hE) measurable_const)
  have hcell_cover : ∀ (E : Set PhaseSpace) (y : Circle), ∃ k < L, y ∈ cell E k := by
    intro E y
    have hL1 : 1 ≤ L := by exact_mod_cast hL_pos
    let k : ℕ := min (Nat.floor (p E y * (L : ℝ))) (L - 1)
    have hk_lt : k < L := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
    refine ⟨k, hk_lt, ?_, ?_⟩
    · rw [div_le_iff₀ hL_pos]
      exact (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans
        (Nat.floor_le (mul_nonneg (hp_nonneg E y) hL_pos.le))
    · rw [le_div_iff₀ hL_pos]
      by_cases htop : Nat.floor (p E y * (L : ℝ)) ≤ L - 1
      · have hk_eq : k = Nat.floor (p E y * (L : ℝ)) := Nat.min_eq_left htop
        rw [hk_eq, Nat.cast_add, Nat.cast_one]
        exact (Nat.lt_floor_add_one _).le
      · have hk_eq : k = L - 1 := Nat.min_eq_right (by omega)
        rw [hk_eq, Nat.sub_add_cancel hL1]
        nlinarith [hp_le_one E y]
  refine ⟨refineByFinset P_Y F, refineByFinset_le P_Y F,
    measurableSet_of_mem_refineByFinset hPY hF_meas, ?_⟩
  intro E hE B hB
  obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr ((refineByFinset P_Y F).ne_bot hB)
  obtain ⟨k, hk, hy₀k⟩ := hcell_cover E y₀
  have hmemF : cell E k ∈ F := Finset.mem_image.mpr
    ⟨(E, k), Finset.mem_product.mpr ⟨hE, Finset.mem_range.mpr hk⟩, rfl⟩
  rcases subset_or_subset_compl_of_mem_refineByFinset P_Y F hB hmemF with hsub | hcompl
  · exact ⟨k, hk, fun y hy ↦ hsub hy⟩
  · exact absurd hy₀k (hcompl hy₀)

private lemma condPartitionEntropy_finpartitionProd_top_le_sum
    (P_X : Finpartition (Set.univ : Set PhaseSpace)) (hPX : ∀ E ∈ P_X.parts, MeasurableSet E)
    (Q_Y : Finpartition (Set.univ : Set Circle)) (hQY_meas : ∀ B ∈ Q_Y.parts, MeasurableSet B)
    {L : ℕ} (hL_pos : (0 : ℝ) < L) {γ η : ℝ} (hL_inv : 1 / (L : ℝ) < γ)
    (hunif : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      dist x y < γ → dist (Real.negMulLog x) (Real.negMulLog y) < η)
    (hB_in_cell : ∀ E ∈ P_X.parts, ∀ B ∈ Q_Y.parts, ∃ k < L, ∀ y ∈ B,
      (k : ℝ) / (L : ℝ) ≤ shiftMeas.real (Prod.mk y ⁻¹' E) ∧
        shiftMeas.real (Prod.mk y ⁻¹' E) ≤ ((k + 1 : ℕ) : ℝ) / (L : ℝ)) :
    condPartitionEntropy phaseMeas P_X
        (finpartitionProd Q_Y (⊤ : Finpartition (Set.univ : Set ShiftSpace))) ≤
      (∫ y, partitionEntropy shiftMeas (fibPartition P_X y) ∂circleMeas) +
        (P_X.parts.card : ℝ) * η := by
  classical
  have hprod_QY_meas : ∀ C ∈ (finpartitionProd Q_Y
      (⊤ : Finpartition (Set.univ : Set ShiftSpace))).parts, MeasurableSet C := fun _ ↦
    measurableSet_of_mem_finpartitionProd hQY_meas fun _ hU ↦
      (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hU)) ▸
        MeasurableSet.univ
  have hint_negMulLog : ∀ E ∈ P_X.parts,
      Integrable (fun y ↦ Real.negMulLog (shiftMeas.real (Prod.mk y ⁻¹' E))) circleMeas := by
    intro E hE
    have hp_m : Measurable (fun y ↦ shiftMeas.real (Prod.mk y ⁻¹' E)) :=
      (measurable_measure_prodMk_left (hPX E hE)).ennreal_toReal
    refine Integrable.of_bound
      ((Real.continuous_negMulLog.measurable.comp hp_m).aestronglyMeasurable) 1 ?_
    refine Eventually.of_forall fun y ↦ ?_
    have h0 : 0 ≤ shiftMeas.real (Prod.mk y ⁻¹' E) := measureReal_nonneg
    have h1 : shiftMeas.real (Prod.mk y ⁻¹' E) ≤ 1 :=
      (measureReal_mono (μ := shiftMeas) (Set.subset_univ _)).trans_eq (by simp [Measure.real])
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg h0 h1)]
    exact (Real.negMulLog_le_one_sub_self h0).trans (by linarith)
  calc condPartitionEntropy phaseMeas P_X
        (finpartitionProd Q_Y (⊤ : Finpartition (Set.univ : Set ShiftSpace)))
      = ∑ E ∈ P_X.parts, condPartTerm phaseMeas E
          (finpartitionProd Q_Y (⊤ : Finpartition (Set.univ : Set ShiftSpace))) :=
        condPartitionEntropy_eq_sum_condPartTerm hPX hprod_QY_meas
    _ ≤ ∑ E ∈ P_X.parts,
          ((∫ y, Real.negMulLog (shiftMeas.real (Prod.mk y ⁻¹' E)) ∂circleMeas) + η) :=
        Finset.sum_le_sum fun E hE ↦
          condPartTerm_finpartitionProd_top_le_of_cell hQY_meas hL_pos hL_inv hunif (hPX E hE)
            fun B hB ↦ hB_in_cell E hE B hB
    _ = (∑ E ∈ P_X.parts, ∫ y, Real.negMulLog (shiftMeas.real (Prod.mk y ⁻¹' E)) ∂circleMeas) +
          (P_X.parts.card : ℝ) * η := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ = (∫ y, ∑ E ∈ P_X.parts, Real.negMulLog (shiftMeas.real (Prod.mk y ⁻¹' E)) ∂circleMeas) +
          (P_X.parts.card : ℝ) * η := by
        rw [← integral_finset_sum_eq _ hint_negMulLog]
    _ = (∫ y, partitionEntropy shiftMeas (fibPartition P_X y) ∂circleMeas) +
          (P_X.parts.card : ℝ) * η := by
        simp_rw [sum_negMulLog_fiber_eq_partitionEntropy]

private lemma exists_circleArc_union_symmDiff_lt {B : Set Circle} (hB : MeasurableSet B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (hM : 3 ≤ M) (S : Finset (Set Circle)),
      S ⊆ (circleArcPartition M hM).parts ∧
      circleMeas.real (B ∆ (⋃ I ∈ S, I)) < δ := by
  classical
  obtain ⟨M, hM, K, SP, hSP, hlt⟩ :=
    exists_product_union_symmDiff_lt (hB.prod MeasurableSet.univ) (ENNReal.ofReal_pos.mpr hδ)
  let U : Set PhaseSpace := ⋃ C ∈ SP, C
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion SP fun C hC ↦
    measurableSet_of_mem_finpartitionProd (fun _ ↦ measurableSet_of_mem_circleArcPartition hM)
      (fun _ ↦ measurableSet_of_mem_symCylinderPartition K) (hSP hC)
  have hsymm_meas : MeasurableSet ((B ×ˢ (Set.univ : Set ShiftSpace)) ∆ U) :=
    (hB.prod MeasurableSet.univ).symmDiff hU_meas
  have hprod_symm : phaseMeas ((B ×ˢ (Set.univ : Set ShiftSpace)) ∆ U) =
      ∫⁻ ω : ShiftSpace, circleMeas {y : Circle | (y, ω) ∈
        (B ×ˢ (Set.univ : Set ShiftSpace)) ∆ U} ∂shiftMeas := by
    rw [phaseMeas_def]
    exact Measure.prod_apply_symm hsymm_meas
  have hex_ω : ∃ ω₀ : ShiftSpace,
      circleMeas {y : Circle | (y, ω₀) ∈ (B ×ˢ (Set.univ : Set ShiftSpace)) ∆ U} <
        ENNReal.ofReal δ := by
    by_contra! hall
    have hge : ENNReal.ofReal δ ≤
        ∫⁻ ω : ShiftSpace, circleMeas {y : Circle | (y, ω) ∈
          (B ×ˢ (Set.univ : Set ShiftSpace)) ∆ U} ∂shiftMeas := by
      calc ENNReal.ofReal δ = ∫⁻ _ : ShiftSpace, ENNReal.ofReal δ ∂shiftMeas := by simp
        _ ≤ ∫⁻ ω : ShiftSpace, circleMeas {y : Circle | (y, ω) ∈
              (B ×ˢ (Set.univ : Set ShiftSpace)) ∆ U} ∂shiftMeas := lintegral_mono hall
    rw [← hprod_symm] at hge
    exact not_le.mpr hlt hge
  obtain ⟨ω₀, hω₀⟩ := hex_ω
  let slice (C : Set PhaseSpace) : Set Circle := {y : Circle | (y, ω₀) ∈ C}
  have hslice_mem : ∀ C ∈ SP, slice C = ∅ ∨ slice C ∈ (circleArcPartition M hM).parts := by
    intro C hC
    obtain ⟨A, hA, D, _, rfl⟩ := mem_parts_finpartitionProd_iff.mp (hSP hC)
    by_cases hωD : ω₀ ∈ D
    · right
      have heq : slice (A ×ˢ D) = A := by ext y; simp [slice, hωD]
      rwa [heq]
    · left
      ext y; simp [slice, hωD]
  let S : Finset (Set Circle) := (SP.image slice).erase ∅
  have hS_sub : S ⊆ (circleArcPartition M hM).parts := by
    intro I hI
    rw [Finset.mem_erase, Finset.mem_image] at hI
    obtain ⟨hne, C, hC, rfl⟩ := hI
    exact (hslice_mem C hC).resolve_left hne
  have hunion_eq : (⋃ I ∈ S, I) = {y : Circle | (y, ω₀) ∈ U} := by
    ext y
    simp only [S, U, slice, Finset.mem_erase, Finset.mem_image, Set.mem_iUnion, exists_prop,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨I, ⟨_, C, hC, rfl⟩, hy⟩
      exact ⟨C, hC, hy⟩
    · rintro ⟨C, hC, hy⟩
      refine ⟨slice C, ⟨?_, C, hC, rfl⟩, hy⟩
      intro hemp
      change y ∈ slice C at hy
      rw [hemp] at hy
      exact hy
  have hfib_eq : {y : Circle | (y, ω₀) ∈ (B ×ˢ (Set.univ : Set ShiftSpace)) ∆ U} =
      B ∆ (⋃ I ∈ S, I) := by
    rw [hunion_eq]
    ext y
    simp [Set.mem_symmDiff]
  rw [hfib_eq] at hω₀
  exact ⟨M, hM, S, hS_sub, ENNReal.toReal_lt_of_lt_ofReal hω₀⟩

private lemma condPartTerm_bipartition_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {B A : Set X} (hB : MeasurableSet B) :
    condPartTerm μ B (Finpartition.bipartition A) ≤
      μ.real (B ∆ A) + Real.negMulLog (μ.real (B \ A)) := by
  classical
  let φ (E : Set X) : ℝ := μ.real E * Real.negMulLog (μ.real (B ∩ E) / μ.real E)
  have hφ_nn (E : Set X) : 0 ≤ φ E := mul_nonneg measureReal_nonneg
    (Real.negMulLog_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
      (div_le_one_of_le₀ (measureReal_mono (μ := μ) Set.inter_subset_right) measureReal_nonneg))
  have hsum_le : condPartTerm μ B (Finpartition.bipartition A) ≤ φ A + φ Aᶜ := by
    dsimp only [condPartTerm]
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finpartition.parts_bipartition A ▸ Finset.erase_subset _ _)
      fun E _ _ ↦ hφ_nn E).trans ?_
    by_cases hAA : A = Aᶜ <;> [simp [← hAA, hφ_nn A]; rw [Finset.sum_pair hAA]]
  have hφA : φ A ≤ μ.real (B ∆ A) := by
    by_cases hA0 : μ.real A = 0
    · simp [φ, hA0]
    have hq_nn : 0 ≤ μ.real (B ∩ A) / μ.real A :=
      div_nonneg measureReal_nonneg measureReal_nonneg
    have h1 := mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self hq_nn)
      (measureReal_nonneg (μ := μ) (s := A))
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hA0,
      show μ.real A - μ.real (B ∩ A) = μ.real (A \ B) by
        rw [← measureReal_inter_add_sdiff (μ := μ) hB (s := A) (h := measure_ne_top μ A),
          Set.inter_comm, add_sub_cancel_left]] at h1
    exact h1.trans (measureReal_mono (μ := μ) (fun _ hx ↦ Or.inr hx : A \ B ⊆ B ∆ A))
  have hφAc : φ Aᶜ ≤ Real.negMulLog (μ.real (B \ A)) := by
    by_cases hAc0 : μ.real Aᶜ = 0
    · have hBA0 : μ.real (B \ A) = 0 := le_antisymm
        ((measureReal_mono (μ := μ) (s₁ := B \ A) (s₂ := Aᶜ)
          fun _ hx ↦ hx.2).trans_eq hAc0) measureReal_nonneg
      simp [φ, hAc0, hBA0]
    · have hexp : Real.negMulLog (μ.real (B \ A)) =
          (μ.real (B \ A) / μ.real Aᶜ) * Real.negMulLog (μ.real Aᶜ) + φ Aᶜ := by
        dsimp only [φ]
        rw [show B ∩ Aᶜ = B \ A from rfl]
        conv_lhs => rw [show μ.real (B \ A) =
          μ.real Aᶜ * (μ.real (B \ A) / μ.real Aᶜ) from (mul_div_cancel₀ _ hAc0).symm]
        exact Real.negMulLog_mul _ _
      have hprob_Ac : μ.real Aᶜ ≤ 1 :=
        (measureReal_mono (μ := μ) (Set.subset_univ _)).trans_eq (by simp [Measure.real])
      linarith [mul_nonneg (div_nonneg (measureReal_nonneg (μ := μ) (s := B \ A))
        (measureReal_nonneg (μ := μ) (s := Aᶜ)))
        (Real.negMulLog_nonneg measureReal_nonneg hprob_Ac)]
  linarith

private lemma dynamicalPartitionEntropy_inf_le_add {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    dynamicalPartitionEntropy T μ (P ⊓ Q) ≤
      dynamicalPartitionEntropy T μ P + dynamicalPartitionEntropy T μ Q := by
  have hPQ : ∀ C ∈ (P ⊓ Q).parts, MeasurableSet C := fun _ ↦
    Finpartition.measurableSet_of_mem_inf hP hQ
  have hlim_sum : Tendsto (fun N : ℕ ↦
      partitionEntropy μ (P.dynamicalRefinement T N) / (N : ℝ) +
        partitionEntropy μ (Q.dynamicalRefinement T N) / (N : ℝ))
      atTop (𝓝 (dynamicalPartitionEntropy T μ P + dynamicalPartitionEntropy T μ Q)) :=
    (hT.tendsto_partitionEntropy_div hP).add (hT.tendsto_partitionEntropy_div hQ)
  refine le_of_tendsto_of_tendsto (hT.tendsto_partitionEntropy_div hPQ) hlim_sum
    ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  dsimp only
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hP_N : ∀ A ∈ (P.dynamicalRefinement T N).parts, MeasurableSet A := fun _ ↦
    Finpartition.measurableSet_of_mem_dynamicalRefinement hP hT.measurable N
  have hQ_N : ∀ B ∈ (Q.dynamicalRefinement T N).parts, MeasurableSet B := fun _ ↦
    Finpartition.measurableSet_of_mem_dynamicalRefinement hQ hT.measurable N
  rw [dynamicalRefinement_inf, ← add_div]
  exact div_le_div_of_nonneg_right (partitionEntropy_inf_le_add hP_N hQ_N) hN_pos.le

private lemma dynamicalPartitionEntropy_circle_eq_zero (α : Circle)
    (Q : Finpartition (Set.univ : Set Circle)) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    dynamicalPartitionEntropy (· + α) circleMeas Q = 0 := by
  classical
  have hrot : MeasurePreserving (· + α) circleMeas circleMeas := by
    rw [circleMeas_def]; exact measurePreserving_add_right AddCircle.haarAddCircle α
  refine le_antisymm ?_ (dynamicalPartitionEntropy_nonneg (μ := circleMeas) (· + α) Q)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  rw [zero_add]
  have hQ_card_pos : (0 : ℝ) < Q.parts.card :=
    Nat.cast_pos.mpr (Q.parts_nonempty Set.univ_nonempty.ne_empty).card_pos
  let ε' : ℝ := ε / (Q.parts.card : ℝ)
  have hε' : 0 < ε' := div_pos hε hQ_card_pos
  obtain ⟨δ₁, hδ₁, hη⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 2) (half_pos hε')
  let δ : ℝ := min (ε' / 2) δ₁
  have hδ : 0 < δ := lt_min (half_pos hε') hδ₁
  choose MB hMB SB hSB hB_lt using fun B : Q.parts ↦
    exists_circleArc_union_symmDiff_lt (hQ B.1 B.2) hδ
  have hInf_meas : ∀ (s : Finset Q.parts),
      ∀ C ∈ (s.inf fun B : Q.parts ↦ circleArcPartition (MB B) (hMB B)).parts,
        MeasurableSet C := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro C hC
      rw [Finset.inf_empty] at hC
      exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hC)) ▸
        MeasurableSet.univ
    | @insert B s _ ih =>
      intro C hC
      rw [Finset.inf_insert] at hC
      exact Finpartition.measurableSet_of_mem_inf
        (fun _ ↦ measurableSet_of_mem_circleArcPartition (hMB B)) ih hC
  let P : Finpartition (Set.univ : Set Circle) :=
    Finset.univ.inf fun B : Q.parts ↦ circleArcPartition (MB B) (hMB B)
  have hP_meas : ∀ C ∈ P.parts, MeasurableSet C := hInf_meas Finset.univ
  have hP_zero : dynamicalPartitionEntropy (· + α) circleMeas P = 0 := by
    suffices ∀ (s : Finset Q.parts),
        dynamicalPartitionEntropy (· + α) circleMeas
          (s.inf fun B : Q.parts ↦ circleArcPartition (MB B) (hMB B)) = 0 from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty]
      refine le_antisymm ?_ (dynamicalPartitionEntropy_nonneg (μ := circleMeas) _ _)
      refine le_of_tendsto_of_tendsto
        (hrot.tendsto_partitionEntropy_div fun _ hC ↦
          (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hC)) ▸
            MeasurableSet.univ)
        tendsto_const_nhds ((eventually_ge_atTop 1).mono fun N _ ↦ ?_)
      have htop_ref : ∀ n : ℕ,
          (⊤ : Finpartition (Set.univ : Set Circle)).dynamicalRefinement (· + α) n = ⊤ := by
        intro n
        induction n with
        | zero => rfl
        | succ k ihk =>
          rw [Finpartition.dynamicalRefinement_succ, ihk, Finpartition.preimage_top, inf_idem]
      dsimp only
      rw [htop_ref N, partitionEntropy_top, zero_div]
    | @insert B s hBs ih =>
      rw [Finset.inf_insert]
      have hB_meas : ∀ C ∈ (circleArcPartition (MB B) (hMB B)).parts, MeasurableSet C :=
        fun _ ↦ measurableSet_of_mem_circleArcPartition (hMB B)
      have hB_zero : dynamicalPartitionEntropy (· + α) circleMeas
          (circleArcPartition (MB B) (hMB B)) = 0 :=
        tendsto_nhds_unique (hrot.tendsto_partitionEntropy_div hB_meas)
          (tendsto_partitionEntropy_circleArcPartition_div α (hMB B))
      have hle := dynamicalPartitionEntropy_inf_le_add hrot hB_meas (hInf_meas s)
      have hnonneg := dynamicalPartitionEntropy_nonneg (μ := circleMeas) (· + α)
        (circleArcPartition (MB B) (hMB B) ⊓
          s.inf fun B' : Q.parts ↦ circleArcPartition (MB B') (hMB B'))
      linarith
  have hcond_lt : condPartitionEntropy circleMeas Q P < ε := by
    rw [condPartitionEntropy_eq_sum_condPartTerm hQ hP_meas, ← Finset.sum_coe_sort Q.parts]
    let _ : Nonempty Q.parts :=
      Finset.Nonempty.coe_sort (Q.parts_nonempty Set.univ_nonempty.ne_empty)
    refine (Finset.sum_lt_sum_of_nonempty (g := fun _ ↦ ε') Finset.univ_nonempty
      fun B _ ↦ ?_).trans_eq ?_
    · let AB : Set Circle := ⋃ I ∈ SB B, I
      have hP_le_B : P ≤ circleArcPartition (MB B) (hMB B) :=
        Finset.inf_le (Finset.mem_univ B)
      have hP_bip : P ≤ Finpartition.bipartition AB :=
        hP_le_B.trans (le_bipartition_of_biUnion_parts _ (SB B) (hSB B))
      have hreal_lt : circleMeas.real (B.1 ∆ AB) < δ := hB_lt B
      have hd := hη (x := circleMeas.real (B.1 \ AB)) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
        exact ((measureReal_mono (μ := circleMeas) (s₁ := B.1 \ AB) (s₂ := B.1 ∆ AB)
          fun _ hx ↦ Or.inl hx).trans_lt hreal_lt).trans_le (min_le_right _ _))
      rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd
      calc condPartTerm circleMeas B.1 P
          ≤ condPartTerm circleMeas B.1 (Finpartition.bipartition AB) :=
            condPartTerm_mono (hQ B.1 B.2) hP_meas hP_bip
        _ ≤ circleMeas.real (B.1 ∆ AB) + Real.negMulLog (circleMeas.real (B.1 \ AB)) :=
            condPartTerm_bipartition_le (hQ B.1 B.2)
        _ < ε' / 2 + ε' / 2 := by
            linarith [(le_abs_self _).trans_lt hd, hreal_lt.trans_le (min_le_left (ε' / 2) δ₁)]
        _ = ε' := add_halves ε'
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        mul_div_cancel₀ _ hQ_card_pos.ne']
  linarith [hrot.dynamicalPartitionEntropy_le_add hP_meas hQ]

private lemma finpartitionProd_inf_top_left (P₁ P₂ : Finpartition (Set.univ : Set Circle)) :
    finpartitionProd (P₁ ⊓ P₂) (⊤ : Finpartition (Set.univ : Set ShiftSpace)) =
      finpartitionProd P₁ (⊤ : Finpartition (Set.univ : Set ShiftSpace)) ⊓
        finpartitionProd P₂ (⊤ : Finpartition (Set.univ : Set ShiftSpace)) := by
  rw [finpartitionProd_inf_finpartitionProd, inf_top_eq]

private lemma dynamicalRefinement_finpartitionProd_top_circle (α : Circle) {g : Circle → ℤ}
    (hg : Measurable g) (Q : Finpartition (Set.univ : Set Circle)) (N : ℕ) :
    (finpartitionProd Q (⊤ : Finpartition (Set.univ : Set ShiftSpace))).dynamicalRefinement
        (skewMap α hg) N =
      finpartitionProd (Q.dynamicalRefinement (· + α) N)
        (⊤ : Finpartition (Set.univ : Set ShiftSpace)) := by
  induction N with
  | zero =>
    rw [Finpartition.dynamicalRefinement_zero, Finpartition.dynamicalRefinement_zero]
    ext C
    simp only [mem_parts_finpartitionProd_iff,
      Finpartition.parts_top (Set.univ_nonempty.ne_empty : (Set.univ : Set PhaseSpace) ≠ ⊥),
      Finpartition.parts_top (Set.univ_nonempty.ne_empty : (Set.univ : Set Circle) ≠ ⊥),
      Finpartition.parts_top (Set.univ_nonempty.ne_empty : (Set.univ : Set ShiftSpace) ≠ ⊥),
      Finset.mem_singleton]
    exact ⟨fun hC ↦ ⟨Set.univ, rfl, Set.univ, rfl, Set.univ_prod_univ.trans hC.symm⟩,
      fun ⟨_, rfl, _, rfl, hC⟩ ↦ hC.symm.trans Set.univ_prod_univ⟩
  | succ N ih =>
    have hpre :
        (finpartitionProd (Q.dynamicalRefinement (· + α) N)
          (⊤ : Finpartition (Set.univ : Set ShiftSpace))).preimage (skewMap α hg) =
        finpartitionProd ((Q.dynamicalRefinement (· + α) N).preimage (· + α))
          (⊤ : Finpartition (Set.univ : Set ShiftSpace)) := by
      ext C
      simp only [Finpartition.mem_parts_preimage_iff, mem_parts_finpartitionProd_iff,
        Finpartition.parts_top (Set.univ_nonempty.ne_empty : (Set.univ : Set ShiftSpace) ≠ ⊥),
        Finset.mem_singleton]
      constructor
      · rintro ⟨hC, _, ⟨A, hA, B, rfl, rfl⟩, rfl⟩
        have hpreA : (skewMap α hg) ⁻¹' (A ×ˢ (Set.univ : Set ShiftSpace)) =
            ((· + α) ⁻¹' A) ×ˢ (Set.univ : Set ShiftSpace) := by
          ext p; simp [skewMap_apply]
        refine ⟨(· + α) ⁻¹' A, ⟨?_, A, hA, rfl⟩, Set.univ, rfl, hpreA.symm⟩
        intro hemp
        exact hC (by rw [hpreA, hemp, Set.empty_prod])
      · rintro ⟨A, ⟨hA_ne, A', hA', rfl⟩, B, rfl, rfl⟩
        have hpreA : (skewMap α hg) ⁻¹' (A' ×ˢ (Set.univ : Set ShiftSpace)) =
            ((· + α) ⁻¹' A') ×ˢ (Set.univ : Set ShiftSpace) := by
          ext p; simp [skewMap_apply]
        refine ⟨?_, A' ×ˢ (Set.univ : Set ShiftSpace), ⟨A', hA', Set.univ, rfl, rfl⟩, hpreA⟩
        intro hemp
        exact Set.prod_eq_empty_iff.mp hemp |>.elim
          (fun h0 ↦ hA_ne h0) (fun h0 ↦ Set.univ_nonempty.ne_empty h0)
    rw [Finpartition.dynamicalRefinement_succ, ih, hpre, ← finpartitionProd_inf_top_left,
      ← Finpartition.dynamicalRefinement_succ]

private lemma dynamicalPartitionEntropy_finpartitionProd_top_circle (α : Circle) {g : Circle → ℤ}
    (hg : Measurable g) (Q : Finpartition (Set.univ : Set Circle))
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    dynamicalPartitionEntropy (skewMap α hg) phaseMeas
      (finpartitionProd Q (⊤ : Finpartition (Set.univ : Set ShiftSpace))) = 0 := by
  have hT : MeasurePreserving (skewMap α hg) phaseMeas phaseMeas := measurePreserving_skewMap α hg
  have hrot : MeasurePreserving (· + α) circleMeas circleMeas := by
    rw [circleMeas_def]; exact measurePreserving_add_right AddCircle.haarAddCircle α
  have hP_meas : ∀ C ∈ (finpartitionProd Q
      (⊤ : Finpartition (Set.univ : Set ShiftSpace))).parts, MeasurableSet C := fun _ ↦
    measurableSet_of_mem_finpartitionProd hQ fun _ hU ↦
      (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hU)) ▸ MeasurableSet.univ
  have heq : (fun N : ℕ ↦ partitionEntropy phaseMeas
      ((finpartitionProd Q (⊤ : Finpartition (Set.univ : Set ShiftSpace))).dynamicalRefinement
        (skewMap α hg) N) / (N : ℝ)) =
      fun N : ℕ ↦ partitionEntropy circleMeas (Q.dynamicalRefinement (· + α) N) / (N : ℝ) := by
    ext N
    rw [dynamicalRefinement_finpartitionProd_top_circle, phaseMeas_def,
      partitionEntropy_finpartitionProd_top]
  have hlim1 := hT.tendsto_partitionEntropy_div hP_meas
  rw [heq] at hlim1
  exact (tendsto_nhds_unique hlim1 (hrot.tendsto_partitionEntropy_div hQ)).trans
    (dynamicalPartitionEntropy_circle_eq_zero α Q hQ)

private lemma dynamicalRefinement_iterate_mul {X : Type*} (T : X → X)
    (P : Finpartition (Set.univ : Set X)) (N₀ : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (P.dynamicalRefinement T N₀).dynamicalRefinement (T^[N₀]) m =
      P.dynamicalRefinement T (N₀ * m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finpartition.dynamicalRefinement_add _ (T^[N₀]) (k + 1) 1,
      Finpartition.dynamicalRefinement_one, ih (Nat.succ_pos k), ← Function.iterate_mul,
      ← Finpartition.dynamicalRefinement_add, show N₀ * (k + 1) + N₀ = N₀ * (k + 1 + 1) by ring]

private lemma mul_dynamicalPartitionEntropy_le_iterate {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    {P : Finpartition (Set.univ : Set X)} {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    (N₀ : ℝ) * dynamicalPartitionEntropy T μ P ≤
      dynamicalPartitionEntropy (T^[N₀]) μ (P.dynamicalRefinement T N₀) := by
  have hN₀_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN₀
  rw [dynamicalPartitionEntropy_def]
  refine le_csInf ?_ ?_
  · exact ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
  · rintro _ ⟨m, hm, rfl⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    dsimp only
    rw [dynamicalRefinement_iterate_mul T P N₀ hm]
    have hmem : partitionEntropy μ (P.dynamicalRefinement T (N₀ * m)) / ((N₀ * m : ℕ) : ℝ) ∈
        (fun n : ℕ ↦ partitionEntropy μ (P.dynamicalRefinement T n) / (n : ℝ)) '' Set.Ici 1 :=
      ⟨N₀ * m, Nat.mul_pos hN₀ hm, rfl⟩
    have hbdd : BddBelow
        ((fun n : ℕ ↦ partitionEntropy μ (P.dynamicalRefinement T n) / (n : ℝ)) '' Set.Ici 1) :=
      ⟨0, by rintro _ ⟨n, _, rfl⟩; exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg n)⟩
    have hle := csInf_le hbdd hmem
    calc (N₀ : ℝ) * dynamicalPartitionEntropy T μ P
        = (N₀ : ℝ) * sInf ((fun n : ℕ ↦ partitionEntropy μ (P.dynamicalRefinement T n) / (n : ℝ)) ''
            Set.Ici 1) := by rw [dynamicalPartitionEntropy_def]
      _ ≤ (N₀ : ℝ) * (partitionEntropy μ (P.dynamicalRefinement T (N₀ * m)) /
            ((N₀ * m : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hle hN₀_pos.le
      _ = partitionEntropy μ (P.dynamicalRefinement T (N₀ * m)) / (m : ℝ) := by
          rw [Nat.cast_mul]; field_simp [hN₀_pos.ne', hm_pos.ne']

private lemma dynamicalPartitionEntropy_iterate_le_mul {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {R : Finpartition (Set.univ : Set X)} (hR : ∀ A ∈ R.parts, MeasurableSet A)
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    dynamicalPartitionEntropy (T^[N₀]) μ (R.dynamicalRefinement T N₀) ≤
      (N₀ : ℝ) * dynamicalPartitionEntropy T μ R := by
  have hN₀_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN₀
  have hR_N₀ : ∀ A ∈ (R.dynamicalRefinement T N₀).parts, MeasurableSet A := fun _ ↦
    Finpartition.measurableSet_of_mem_dynamicalRefinement hR hT.measurable N₀
  have hmul_tendsto : Tendsto (fun m : ℕ ↦ N₀ * m) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_left N₀ hab)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hN₀⟩
  have hrhs_lim : Tendsto (fun m : ℕ ↦
      (N₀ : ℝ) * (partitionEntropy μ (R.dynamicalRefinement T (N₀ * m)) / ((N₀ * m : ℕ) : ℝ)))
      atTop (𝓝 ((N₀ : ℝ) * dynamicalPartitionEntropy T μ R)) :=
    ((hT.tendsto_partitionEntropy_div hR).comp hmul_tendsto).const_mul (N₀ : ℝ)
  refine le_of_tendsto_of_tendsto ((hT.iterate N₀).tendsto_partitionEntropy_div hR_N₀) hrhs_lim
    ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  dsimp only
  rw [dynamicalRefinement_iterate_mul T R N₀ hm, Nat.cast_mul, ← mul_div_assoc,
    mul_div_mul_left _ _ hN₀_pos.ne']

private lemma partitionEntropy_fibPartition_le (α : Circle) {f : Circle → ℤ}
    (hf_meas : Measurable f) (K N₀ : ℕ) (y : Circle) :
    partitionEntropy shiftMeas
      (fibPartition ((finpartitionProd (⊤ : Finpartition (Set.univ : Set Circle))
        (symCylinderPartition K)).dynamicalRefinement
        (skewMap α (hf_meas.const_mul 2)) N₀) y) ≤
      (((2 * K + 1 : ℕ) : ℝ) * Real.log 2) *
        (birkhoffRangeCard α (fun z ↦ 2 * f z) N₀ y : ℝ) := by
  let hg : Measurable (fun z ↦ 2 * f z) := hf_meas.const_mul 2
  let P_X := (finpartitionProd (⊤ : Finpartition (Set.univ : Set Circle))
    (symCylinderPartition K)).dynamicalRefinement (skewMap α hg) N₀
  have hPX_meas : ∀ E ∈ P_X.parts, MeasurableSet E := fun _ ↦
    Finpartition.measurableSet_of_mem_dynamicalRefinement
      (fun _ ↦ measurableSet_of_mem_finpartitionProd
        (fun _ hU ↦ (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hU)) ▸
          MeasurableSet.univ)
        (fun _ ↦ measurableSet_of_mem_symCylinderPartition K))
      (measurePreserving_skewMap α hg).measurable N₀
  have hfib_meas : ∀ B ∈ (fibPartition P_X y).parts, MeasurableSet B := fun _ ↦
    measurableSet_of_mem_fibPartition hPX_meas y
  have hcard_pos : (0 : ℝ) < (fibPartition P_X y).parts.card :=
    Nat.cast_pos.mpr ((fibPartition P_X y).parts_nonempty Set.univ_nonempty.ne_empty).card_pos
  have hcard : ((fibPartition P_X y).parts.card : ℝ) ≤
      ((2 ^ ((2 * K + 1) * birkhoffRangeCard α (fun z ↦ 2 * f z) N₀ y) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_parts_fibPartition_dynamicalRefinement_le α hg K N₀ y)
  calc partitionEntropy shiftMeas (fibPartition P_X y)
      ≤ Real.log ((fibPartition P_X y).parts.card : ℝ) :=
        partitionEntropy_le_log_card hfib_meas
    _ ≤ Real.log
          ((2 ^ ((2 * K + 1) * birkhoffRangeCard α (fun z ↦ 2 * f z) N₀ y) : ℕ) : ℝ) :=
        Real.log_le_log hcard_pos hcard
    _ = (((2 * K + 1 : ℕ) : ℝ) * Real.log 2) *
          (birkhoffRangeCard α (fun z ↦ 2 * f z) N₀ y : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]
        ring

private lemma dynamicalPartitionEntropy_finpartitionProd_skewMap_eq_zero
    (α : Circle) (hα : addOrderOf α = 0) {f : Circle → ℤ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun y ↦ (f y : ℝ)) circleMeas)
    (hf_mean : ∫ y, (f y : ℝ) ∂circleMeas = 0) (M : ℕ) (hM : 3 ≤ M) (K : ℕ) :
    dynamicalPartitionEntropy (skewMap α (hf_meas.const_mul 2)) phaseMeas
      (finpartitionProd (circleArcPartition M hM) (symCylinderPartition K)) = 0 := by
  let hg : Measurable (fun y ↦ 2 * f y) := hf_meas.const_mul 2
  let T := skewMap α hg
  have hT : MeasurePreserving T phaseMeas phaseMeas := measurePreserving_skewMap α hg
  let P_Circle := circleArcPartition M hM
  let P_Shift := symCylinderPartition K
  let P := finpartitionProd P_Circle P_Shift
  have hP_meas : ∀ C ∈ P.parts, MeasurableSet C := fun _ ↦
    measurableSet_of_mem_finpartitionProd (fun _ ↦ measurableSet_of_mem_circleArcPartition hM)
      (fun _ ↦ measurableSet_of_mem_symCylinderPartition K)
  refine le_antisymm ?_ (dynamicalPartitionEntropy_nonneg (μ := phaseMeas) T P)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  rw [zero_add]
  let cK : ℝ := ((2 * K + 1 : ℕ) : ℝ) * Real.log 2
  have hcK : 0 ≤ cK := by positivity
  have hlim_range : Tendsto (fun N : ℕ ↦
      cK * ∫ y, ((birkhoffRangeCard α (fun y ↦ 2 * f y) N y : ℝ) / (N : ℝ)) ∂circleMeas)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_integral_birkhoffRangeCard_div_zero α hα hf_meas hf_int hf_mean).const_mul cK
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hlim_range.eventually (eventually_lt_nhds (half_pos hε)))
  let N₀ : ℕ := max N₁ 1
  have hN₀ : 1 ≤ N₀ := le_max_right N₁ 1
  have hN₀_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN₀
  have hrange_lt :
      cK * ∫ y, ((birkhoffRangeCard α (fun y ↦ 2 * f y) N₀ y : ℝ) / (N₀ : ℝ)) ∂circleMeas <
        ε / 2 :=
    hN₁ N₀ (le_max_left N₁ 1)
  let P_X :=
    (finpartitionProd (⊤ : Finpartition (Set.univ : Set Circle)) P_Shift).dynamicalRefinement T N₀
  let P_Y := P_Circle.dynamicalRefinement (· + α) N₀
  have hPX_meas : ∀ E ∈ P_X.parts, MeasurableSet E := fun _ ↦
    Finpartition.measurableSet_of_mem_dynamicalRefinement
      (fun _ ↦ measurableSet_of_mem_finpartitionProd
        (fun _ hU ↦ (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hU)) ▸
          MeasurableSet.univ)
        (fun _ ↦ measurableSet_of_mem_symCylinderPartition K))
      hT.measurable N₀
  have hPY_meas : ∀ B ∈ P_Y.parts, MeasurableSet B := fun _ ↦
    Finpartition.measurableSet_of_mem_dynamicalRefinement
      (fun _ ↦ measurableSet_of_mem_circleArcPartition hM) (measurable_id.add measurable_const) N₀
  have hPX_card_pos : (0 : ℝ) < P_X.parts.card :=
    Nat.cast_pos.mpr (P_X.parts_nonempty Set.univ_nonempty.ne_empty).card_pos
  let η : ℝ := ((N₀ : ℝ) * (ε / 2)) / (P_X.parts.card : ℝ)
  have hη : 0 < η := by positivity
  obtain ⟨γ, hγ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      Real.continuous_negMulLog.continuousOn)
    η hη
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (1 / γ)
  let L : ℕ := max L₀ 1
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (le_max_right L₀ 1)
  have hL_inv : 1 / (L : ℝ) < γ := by
    rw [div_lt_iff₀ hL_pos, mul_comm, ← div_lt_iff₀ hγ]
    exact hL₀.trans_le (Nat.cast_le.mpr (le_max_left L₀ 1))
  obtain ⟨Q_Y, _, hQY_meas, hB_in_cell⟩ := exists_refinement_cell_cover P_X hPX_meas
    (⊤ : Finpartition (Set.univ : Set Circle))
    (fun _ hU ↦ (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hU)) ▸
      MeasurableSet.univ)
    hL_pos
  let R := finpartitionProd (P_Circle ⊓ Q_Y) (⊤ : Finpartition (Set.univ : Set ShiftSpace))
  have hPCQ_meas : ∀ B ∈ (P_Circle ⊓ Q_Y).parts, MeasurableSet B := fun _ ↦
    Finpartition.measurableSet_of_mem_inf
      (fun _ ↦ measurableSet_of_mem_circleArcPartition hM) hQY_meas
  have hR_meas : ∀ C ∈ R.parts, MeasurableSet C := fun _ ↦
    measurableSet_of_mem_finpartitionProd hPCQ_meas fun _ hU ↦
      (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hU)) ▸ MeasurableSet.univ
  have hR_zero : dynamicalPartitionEntropy T phaseMeas R = 0 :=
    dynamicalPartitionEntropy_finpartitionProd_top_circle α hg (P_Circle ⊓ Q_Y) hPCQ_meas
  have hP_ref_eq : P.dynamicalRefinement T N₀ =
      finpartitionProd P_Y (⊤ : Finpartition (Set.univ : Set ShiftSpace)) ⊓ P_X := by
    rw [show P = finpartitionProd P_Circle ⊤ ⊓ finpartitionProd ⊤ P_Shift from
      finpartitionProd_eq_inf P_Circle P_Shift,
      dynamicalRefinement_inf, dynamicalRefinement_finpartitionProd_top_skewMap]
  have hR_ref_eq : R.dynamicalRefinement T N₀ =
      finpartitionProd (P_Y ⊓ Q_Y.dynamicalRefinement (· + α) N₀)
        (⊤ : Finpartition (Set.univ : Set ShiftSpace)) := by
    rw [dynamicalRefinement_finpartitionProd_top_circle, dynamicalRefinement_inf]
  have hR_le_PY : R.dynamicalRefinement T N₀ ≤
      finpartitionProd P_Y (⊤ : Finpartition (Set.univ : Set ShiftSpace)) := by
    rw [hR_ref_eq]
    exact finpartitionProd_mono inf_le_left le_rfl
  have hR_le_QY : R.dynamicalRefinement T N₀ ≤
      finpartitionProd Q_Y (⊤ : Finpartition (Set.univ : Set ShiftSpace)) := by
    rw [hR_ref_eq]
    refine finpartitionProd_mono (inf_le_right.trans ?_) le_rfl
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hN₀
    rw [hk, Finpartition.dynamicalRefinement_succ]
    exact inf_le_left
  have hR_N₀_meas : ∀ C ∈ (R.dynamicalRefinement T N₀).parts, MeasurableSet C := fun _ ↦
    Finpartition.measurableSet_of_mem_dynamicalRefinement hR_meas hT.measurable N₀
  have hPY_top_meas : ∀ C ∈ (finpartitionProd P_Y
      (⊤ : Finpartition (Set.univ : Set ShiftSpace))).parts, MeasurableSet C := fun _ ↦
    measurableSet_of_mem_finpartitionProd hPY_meas fun _ hU ↦
      (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hU)) ▸ MeasurableSet.univ
  have hQY_top_meas : ∀ C ∈ (finpartitionProd Q_Y
      (⊤ : Finpartition (Set.univ : Set ShiftSpace))).parts, MeasurableSet C := fun _ ↦
    measurableSet_of_mem_finpartitionProd hQY_meas fun _ hU ↦
      (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hU)) ▸ MeasurableSet.univ
  have hfib_pt : ∀ y : Circle,
      partitionEntropy shiftMeas (fibPartition P_X y) ≤
        cK * (birkhoffRangeCard α (fun y ↦ 2 * f y) N₀ y : ℝ) :=
    partitionEntropy_fibPartition_le α hf_meas K N₀
  have hfib_int :
      (∫ y, partitionEntropy shiftMeas (fibPartition P_X y) ∂circleMeas) / (N₀ : ℝ) ≤
        cK * ∫ y, ((birkhoffRangeCard α (fun y ↦ 2 * f y) N₀ y : ℝ) / (N₀ : ℝ)) ∂circleMeas := by
    have hint_left :
        Integrable (fun y ↦ partitionEntropy shiftMeas (fibPartition P_X y)) circleMeas := by
      have hmeas_sum : Measurable
          (fun y ↦ ∑ E ∈ P_X.parts, Real.negMulLog (shiftMeas.real (Prod.mk y ⁻¹' E))) :=
        Finset.measurable_sum P_X.parts fun E hE ↦
          Real.continuous_negMulLog.measurable.comp
            (measurable_measure_prodMk_left (hPX_meas E hE)).ennreal_toReal
      have heq_fn : (fun y ↦ partitionEntropy shiftMeas (fibPartition P_X y)) =
          (fun y ↦ ∑ E ∈ P_X.parts, Real.negMulLog (shiftMeas.real (Prod.mk y ⁻¹' E))) := by
        ext y; exact (sum_negMulLog_fiber_eq_partitionEntropy P_X y).symm
      rw [heq_fn]
      exact Integrable.of_bound hmeas_sum.aestronglyMeasurable (P_X.parts.card : ℝ)
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun E _ ↦
            Real.negMulLog_nonneg measureReal_nonneg
              ((measureReal_mono (μ := shiftMeas) (Set.subset_univ _)).trans_eq
                (by simp [Measure.real])))]
          calc ∑ E ∈ P_X.parts, Real.negMulLog (shiftMeas.real (Prod.mk y ⁻¹' E))
              ≤ ∑ _E ∈ P_X.parts, (1 : ℝ) := Finset.sum_le_sum fun E _ ↦
                (Real.negMulLog_le_one_sub_self measureReal_nonneg).trans
                  (by linarith [measureReal_nonneg (μ := shiftMeas) (s := Prod.mk y ⁻¹' E)])
            _ = (P_X.parts.card : ℝ) := by simp)
    have hint_right : Integrable
        (fun y ↦ cK * (birkhoffRangeCard α (fun y ↦ 2 * f y) N₀ y : ℝ)) circleMeas :=
      Integrable.of_bound
        ((measurable_from_top.comp (measurable_birkhoffRangeCard α hg N₀)).const_mul
          cK).aestronglyMeasurable
        (cK * (N₀ : ℝ)) (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcK (Nat.cast_nonneg _))]
          exact mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (Finset.card_image_le.trans_eq (Finset.card_range N₀))) hcK)
    calc (∫ y, partitionEntropy shiftMeas (fibPartition P_X y) ∂circleMeas) / (N₀ : ℝ)
        ≤ (∫ y, cK * (birkhoffRangeCard α (fun y ↦ 2 * f y) N₀ y : ℝ) ∂circleMeas) / (N₀ : ℝ) :=
          div_le_div_of_nonneg_right (integral_mono hint_left hint_right hfib_pt) hN₀_pos.le
      _ = ∫ y, (cK * (birkhoffRangeCard α (fun y ↦ 2 * f y) N₀ y : ℝ)) / (N₀ : ℝ) ∂circleMeas :=
          (integral_div (N₀ : ℝ) _).symm
      _ = ∫ y, cK * ((birkhoffRangeCard α (fun y ↦ 2 * f y) N₀ y : ℝ) / (N₀ : ℝ)) ∂circleMeas := by
          simp_rw [mul_div_assoc]
      _ = cK * ∫ y, ((birkhoffRangeCard α (fun y ↦ 2 * f y) N₀ y : ℝ) / (N₀ : ℝ)) ∂circleMeas :=
          integral_const_mul cK _
  have hcond_bound :
      condPartitionEntropy phaseMeas (P.dynamicalRefinement T N₀) (R.dynamicalRefinement T N₀) ≤
        (∫ y, partitionEntropy shiftMeas (fibPartition P_X y) ∂circleMeas) +
          (P_X.parts.card : ℝ) * η := by
    calc condPartitionEntropy phaseMeas (P.dynamicalRefinement T N₀) (R.dynamicalRefinement T N₀)
        = condPartitionEntropy phaseMeas
            (finpartitionProd P_Y (⊤ : Finpartition (Set.univ : Set ShiftSpace)) ⊓ P_X)
            (R.dynamicalRefinement T N₀) := by rw [hP_ref_eq]
      _ ≤ condPartitionEntropy phaseMeas
            (finpartitionProd P_Y (⊤ : Finpartition (Set.univ : Set ShiftSpace)))
            (R.dynamicalRefinement T N₀) +
          condPartitionEntropy phaseMeas P_X (R.dynamicalRefinement T N₀) :=
          condPartitionEntropy_inf_le_add hPY_top_meas hPX_meas hR_N₀_meas
      _ = 0 + condPartitionEntropy phaseMeas P_X (R.dynamicalRefinement T N₀) := by
          rw [condPartitionEntropy_eq_zero_of_le phaseMeas hR_le_PY]
      _ ≤ condPartitionEntropy phaseMeas P_X
            (finpartitionProd Q_Y (⊤ : Finpartition (Set.univ : Set ShiftSpace))) := by
          rw [zero_add]
          exact condPartitionEntropy_mono_right (μ := phaseMeas) hPX_meas hR_N₀_meas hR_le_QY
      _ ≤ (∫ y, partitionEntropy shiftMeas (fibPartition P_X y) ∂circleMeas) +
            (P_X.parts.card : ℝ) * η :=
          condPartitionEntropy_finpartitionProd_top_le_sum P_X hPX_meas Q_Y hQY_meas
            hL_pos hL_inv hunif hB_in_cell
  have hP_N₀_meas : ∀ C ∈ (P.dynamicalRefinement T N₀).parts, MeasurableSet C := fun _ ↦
    Finpartition.measurableSet_of_mem_dynamicalRefinement hP_meas hT.measurable N₀
  have hstep1 := mul_dynamicalPartitionEntropy_le_iterate (μ := phaseMeas) (T := T) (P := P) hN₀
  have hstep2 := (hT.iterate N₀).dynamicalPartitionEntropy_le_add hR_N₀_meas hP_N₀_meas
  have hstep3 := dynamicalPartitionEntropy_iterate_le_mul hT hR_meas hN₀
  have hmul_η : (P_X.parts.card : ℝ) * η = (N₀ : ℝ) * (ε / 2) := by
    dsimp only [η]
    field_simp [hPX_card_pos.ne']
  have hN₀_mul_lt : (N₀ : ℝ) * dynamicalPartitionEntropy T phaseMeas P < (N₀ : ℝ) * ε := by
    calc (N₀ : ℝ) * dynamicalPartitionEntropy T phaseMeas P
        ≤ dynamicalPartitionEntropy (T^[N₀]) phaseMeas (P.dynamicalRefinement T N₀) := hstep1
      _ ≤ dynamicalPartitionEntropy (T^[N₀]) phaseMeas (R.dynamicalRefinement T N₀) +
            condPartitionEntropy phaseMeas (P.dynamicalRefinement T N₀)
              (R.dynamicalRefinement T N₀) := hstep2
      _ ≤ (N₀ : ℝ) * dynamicalPartitionEntropy T phaseMeas R +
            ((∫ y, partitionEntropy shiftMeas (fibPartition P_X y) ∂circleMeas) +
              (P_X.parts.card : ℝ) * η) := add_le_add hstep3 hcond_bound
      _ = (N₀ : ℝ) * (((∫ y, partitionEntropy shiftMeas (fibPartition P_X y) ∂circleMeas) /
            (N₀ : ℝ)) + ε / 2) := by
          rw [hR_zero, mul_zero, zero_add, hmul_η]
          field_simp [hN₀_pos.ne']
      _ < (N₀ : ℝ) * (ε / 2 + ε / 2) :=
          mul_lt_mul_of_pos_left
            (add_lt_add_of_lt_of_le (hfib_int.trans_lt hrange_lt) le_rfl) hN₀_pos
      _ = (N₀ : ℝ) * ε := by rw [add_halves]
  exact lt_of_mul_lt_mul_left hN₀_mul_lt hN₀_pos.le

/-- Proposition 2.1: for any irrational rotation `y ↦ y + α`
(`addOrderOf α = 0`) and any integrable zero-mean cocycle `f : 𝕋 → ℤ` with `g = 2 f`, the
skew-product transformation `skewMap α (hf_meas.const_mul 2)` has zero Kolmogorov–Sinai metric
entropy. -/
theorem kolmogorovSinaiEntropy_skewMap_eq_zero (α : Circle) (hα : addOrderOf α = 0)
    {f : Circle → ℤ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun y ↦ (f y : ℝ)) circleMeas)
    (hf_mean : ∫ y, (f y : ℝ) ∂circleMeas = 0) :
    MeasureTheory.kolmogorovSinaiEntropy (skewMap α (hf_meas.const_mul 2)) phaseMeas = 0 := by
  let hg : Measurable (fun y ↦ 2 * f y) := hf_meas.const_mul 2
  let T := skewMap α hg
  have hT : MeasurePreserving T phaseMeas phaseMeas := measurePreserving_skewMap α hg
  rw [kolmogorovSinaiEntropy_def]
  refine le_antisymm (iSup₂_le fun Q hQ ↦ ?_) bot_le
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  rw [zero_add]
  have hQ_card_pos : (0 : ℝ) < Q.parts.card :=
    Nat.cast_pos.mpr (Q.parts_nonempty Set.univ_nonempty.ne_empty).card_pos
  let ε' : ℝ := ε / (Q.parts.card : ℝ)
  have hε' : 0 < ε' := div_pos hε hQ_card_pos
  obtain ⟨δ₁, hδ₁, hη⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 2) (half_pos hε')
  let δ : ℝ := min (ε' / 2) δ₁
  have hδ : 0 < δ := lt_min (half_pos hε') hδ₁
  choose MB hMB KB SB hSB hB_lt using fun B : Q.parts ↦
    exists_product_union_symmDiff_lt (hQ B.1 B.2) (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨M, hM, K, href⟩ := exists_common_product_refinement Finset.univ MB (fun B _ ↦ hMB B) KB
  let P := finpartitionProd (circleArcPartition M hM) (symCylinderPartition K)
  have hP_meas : ∀ C ∈ P.parts, MeasurableSet C := fun _ ↦
    measurableSet_of_mem_finpartitionProd (fun _ ↦ measurableSet_of_mem_circleArcPartition hM)
      (fun _ ↦ measurableSet_of_mem_symCylinderPartition K)
  have hcond_lt : condPartitionEntropy phaseMeas Q P < ε := by
    rw [condPartitionEntropy_eq_sum_condPartTerm hQ hP_meas, ← Finset.sum_coe_sort Q.parts]
    let _ : Nonempty Q.parts :=
      Finset.Nonempty.coe_sort (Q.parts_nonempty Set.univ_nonempty.ne_empty)
    refine (Finset.sum_lt_sum_of_nonempty (g := fun _ ↦ ε') Finset.univ_nonempty
      fun B _ ↦ ?_).trans_eq ?_
    · obtain ⟨TB, hTB, hUB⟩ := isProductRectUnion_of_le hM (hMB B)
        (href B (Finset.mem_univ B)) (hSB B)
      let AB : Set PhaseSpace := ⋃ C ∈ TB, C
      have hP_bip : P ≤ Finpartition.bipartition AB :=
        le_bipartition_of_biUnion_parts P TB hTB
      have hB_lt' : phaseMeas (B.1 ∆ AB) < ENNReal.ofReal δ := by
        dsimp only [AB]; rw [← hUB]; exact hB_lt B
      have hreal_lt : phaseMeas.real (B.1 ∆ AB) < δ :=
        ENNReal.toReal_lt_of_lt_ofReal hB_lt'
      have hd := hη (x := phaseMeas.real (B.1 \ AB)) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
        exact ((measureReal_mono (μ := phaseMeas) (s₁ := B.1 \ AB) (s₂ := B.1 ∆ AB)
          fun _ hx ↦ Or.inl hx).trans_lt hreal_lt).trans_le (min_le_right _ _))
      rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd
      calc condPartTerm phaseMeas B.1 P
          ≤ condPartTerm phaseMeas B.1 (Finpartition.bipartition AB) :=
            condPartTerm_mono (hQ B.1 B.2) hP_meas hP_bip
        _ ≤ phaseMeas.real (B.1 ∆ AB) + Real.negMulLog (phaseMeas.real (B.1 \ AB)) :=
            condPartTerm_bipartition_le (hQ B.1 B.2)
        _ < ε' / 2 + ε' / 2 := by
            linarith [(le_abs_self _).trans_lt hd, hreal_lt.trans_le (min_le_left (ε' / 2) δ₁)]
        _ = ε' := add_halves ε'
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        mul_div_cancel₀ _ hQ_card_pos.ne']
  have hP_zero :=
    dynamicalPartitionEntropy_finpartitionProd_skewMap_eq_zero α hα hf_meas hf_int hf_mean M hM K
  linarith [hT.dynamicalPartitionEntropy_le_add hP_meas hQ]

end FiberConditionalEntropy

end Papers.arxiv_2301_12409
