module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivekanand Paligadu, Oliver Johnson,
   Matthew Aldridge, "Small Error Algorithms for Tropical Group Testing", arXiv:2309.07264 (v2),
   https://arxiv.org/abs/2309.07264v2 (arXiv:2309.07264v2), DOI:
   https://doi.org/10.1109/tit.2024.3445271. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2309_07264.TestCounts

/-!
# Conditional Distributions of Tropical DD Witness and Intruder Counts (`arXiv:2309.07264v2`)

Formalization of the product-measure conditioning infrastructure and the conditional Binomial
distributions for `intrudingNondefCount`, `ddWitnessCount`, and `testedNondefCount` from
Section 6.3 and Appendix B.2 of *Small Error Algorithms for Tropical Group Testing* by Paligadu,
Johnson, and Aldridge (`arXiv:2309.07264v2`, `revised.tex`, lines 785–849 and
1400–1412). Re-exports all Section 6.1–6.2 definitions and multinomial results from
`Papers.arxiv-2309.07264.WitnessCounts` and `Papers.arxiv-2309.07264.TestCounts`.

## Main declarations

- **Conditional distribution of `G_r`**:
  `bernoulliDesignMeasure_real_intruding_and_mVectorCounts`,
  `hasLaw_intrudingNondefCount_cond_mVectorCounts`,
  `bernoulliDesignMeasure_real_intruding_and_aboveLevel`,
  `bernoulliDesignMeasure_real_intruding_eq_zero_and_aboveLevel`,
  `hasLaw_intrudingNondefCount_cond_aboveLevel`.
- **Conditional distribution of `L_{r,s}`**:
  `bernoulliDesignMeasure_real_ddWitnessCount_and_soleDefective_and_intruding`,
  `bernoulliDesignMeasure_real_ddWitnessCount_eq_zero_and_soleDefective_and_intruding`,
  `hasLaw_ddWitnessCount_cond_soleDefective_and_intruding`.
- **Conditional distribution of `H_\ell`**:
  `bernoulliDesignMeasure_real_testedNondef_and_levelTest_and_intruding`,
  `bernoulliDesignMeasure_real_testedNondef_eq_zero_and_levelTest_and_intruding`,
  `hasLaw_testedNondefCount_cond_levelTest_and_intruding`.
- **Non-vacuity benchmark witness**: `distributions_benchmark_witness`.

## Source correspondence

- `revised.tex` lines 785–793:
  `bernoulliDesignMeasure_real_ddWitnessCount_and_soleDefective_and_intruding`,
  `bernoulliDesignMeasure_real_ddWitnessCount_eq_zero_and_soleDefective_and_intruding`,
  `hasLaw_ddWitnessCount_cond_soleDefective_and_intruding`.
- `revised.tex` lines 836–849:
  `bernoulliDesignMeasure_real_intruding_and_mVectorCounts`,
  `hasLaw_intrudingNondefCount_cond_mVectorCounts`,
  `bernoulliDesignMeasure_real_intruding_and_aboveLevel`,
  `hasLaw_intrudingNondefCount_cond_aboveLevel`.
- `revised.tex` lines 1402–1410:
  `bernoulliDesignMeasure_real_testedNondef_and_levelTest_and_intruding`,
  `bernoulliDesignMeasure_real_testedNondef_eq_zero_and_levelTest_and_intruding`,
  `hasLaw_testedNondefCount_cond_levelTest_and_intruding`.

## Formalization Notes

- **`revised.tex` lines 785–793, 836–839, 1402–1410**: Conditional `HasLaw` statements on `P[| A]`
  carry `P A ≠ 0` to guard against Lean's `P[| A] = 0` convention on null sets, paired with
  unconditional joint identities.
-/

open Convexity MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2309_07264

@[expose] public section

/-! ### Private product-measure conditioning and block-splitting helpers -/

private lemma hasLaw_cond_of_real_inter_eq {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] [Countable γ] (P : Measure Ω) [IsFiniteMeasure P]
    {A : Set Ω} (hA : MeasurableSet A) (hPA : P A ≠ 0)
    {W : Ω → γ} (hW : Measurable W) (ν : Measure γ) [IsProbabilityMeasure ν]
    (h : ∀ k : γ, P.real (A ∩ W ⁻¹' {k}) = ν.real {k} * P.real A) :
    HasLaw W ν P[| A] := by
  refine ⟨hW.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def,
    map_measureReal_apply hW (measurableSet_singleton k), measureReal_def, cond_apply hA,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, h k]
  have hpos : P.real A ≠ 0 := (ENNReal.toReal_pos hPA (measure_ne_top P A)).ne'
  field_simp [hpos]

private lemma measureReal_prod_filter_and_eq_mul {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : α → Prop) (B₁ B₂ : α → β → Prop) (c : ℝ)
    (hB : ∀ a, A a → ν.real {b | B₁ a b ∧ B₂ a b} = c * ν.real {b | B₁ a b}) :
    (μ.prod ν).real {z : α × β | A z.1 ∧ B₁ z.1 z.2 ∧ B₂ z.1 z.2} =
      c * (μ.prod ν).real {z : α × β | A z.1 ∧ B₁ z.1 z.2} := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hprod : ∀ E : Set (α × β),
      (μ.prod ν).real E = ∑ a : α, μ.real {a} * ν.real {b | (a, b) ∈ E} := fun E ↦ by
    rw [measureReal_def, Measure.prod_apply MeasurableSet.of_discrete, lintegral_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [ENNReal.toReal_mul, mul_comm, ← measureReal_def, ← measureReal_def]; rfl
  rw [hprod, hprod, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : A a
  · have hE1 : {b | (a, b) ∈ {z : α × β | A z.1 ∧ B₁ z.1 z.2 ∧ B₂ z.1 z.2}} =
        {b | B₁ a b ∧ B₂ a b} := by ext; simp [ha]
    have hE2 : {b | (a, b) ∈ {z : α × β | A z.1 ∧ B₁ z.1 z.2}} = {b | B₁ a b} := by
      ext; simp [ha]
    rw [hE1, hE2, hB a ha, mul_left_comm]
  · have hE1 : {b | (a, b) ∈ {z : α × β | A z.1 ∧ B₁ z.1 z.2 ∧ B₂ z.1 z.2}} = ∅ := by
      ext; simp [ha]
    have hE2 : {b | (a, b) ∈ {z : α × β | A z.1 ∧ B₁ z.1 z.2}} = ∅ := by ext; simp [ha]
    rw [hE1, hE2, measureReal_empty, mul_zero, mul_zero]

private lemma measureReal_prod_filter_eq_mul {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : α → Prop) (B : α → β → Prop) (c : ℝ) (hB : ∀ a, A a → ν.real {b | B a b} = c) :
    (μ.prod ν).real {z : α × β | A z.1 ∧ B z.1 z.2} =
      c * (μ.prod ν).real {z : α × β | A z.1} := by
  have h := measureReal_prod_filter_and_eq_mul μ ν A (fun _ _ ↦ True) B c fun a ha ↦ by
    simpa [probReal_univ] using hB a ha
  simpa using h

private lemma measurePreserving_transpose_bernoulliDesignMeasure (T N : ℕ) (p : unitInterval) :
    MeasurePreserving (fun (x : TestMatrix T N) (i : Fin N) (t : Fin T) ↦ x t i)
      (bernoulliDesignMeasure T N p) (bernoulliDesignMeasure N T p) := by
  refine ⟨Measurable.of_discrete, Measure.ext_of_singleton fun y ↦ ?_⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def,
    map_measureReal_apply Measurable.of_discrete (measurableSet_singleton y)]
  have hpre : (fun (x : TestMatrix T N) (i : Fin N) (t : Fin T) ↦ x t i) ⁻¹' {y} =
      {fun t i ↦ y i t} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ funext fun t ↦ funext fun i ↦ congrFun (congrFun h i) t, fun h ↦ h ▸ rfl⟩
  rw [hpre, bernoulliDesignMeasure_real_singleton, bernoulliDesignMeasure_real_singleton,
    Finset.prod_comm]

private lemma hasLaw_card_filter_forall_false_cols {T N : ℕ} (p : unitInterval) :
    HasLaw (fun x : TestMatrix T N ↦
        (Finset.univ.filter fun i : Fin N ↦ ∀ t : Fin T, x t i = false).card)
      Bin(N, (unitInterval.symm p) ^ T) (bernoulliDesignMeasure T N p) := by
  classical
  have hq : (bernoulliRowMeasure T p).real {v : Fin T → Bool | ∀ t : Fin T, v t = false} =
      ((unitInterval.symm p) ^ T : ℝ) := by
    rw [show {v : Fin T → Bool | ∀ t : Fin T, v t = false} =
        {v | ∀ t ∈ Finset.univ, v t = false} from by ext; simp,
      bernoulliRowMeasure_real_forall_false, Finset.card_univ, Fintype.card_fin,
      unitInterval.coe_symm_eq]
  exact (hasLaw_card_filter_rows (T := N) p _ ((unitInterval.symm p) ^ T) hq).comp
    ⟨Measurable.of_discrete.aemeasurable,
      (measurePreserving_transpose_bernoulliDesignMeasure T N p).map_eq⟩

private lemma hasLaw_card_filter_exists_true_cols {T N : ℕ} (p : unitInterval) :
    HasLaw (fun x : TestMatrix T N ↦
        (Finset.univ.filter fun i : Fin N ↦ ∃ t : Fin T, x t i = true).card)
      Bin(N, unitInterval.symm ((unitInterval.symm p) ^ T)) (bernoulliDesignMeasure T N p) := by
  classical
  have hq : (bernoulliRowMeasure T p).real {v : Fin T → Bool | ∃ t : Fin T, v t = true} =
      (unitInterval.symm ((unitInterval.symm p) ^ T) : ℝ) := by
    have hcomp : {v : Fin T → Bool | ∃ t : Fin T, v t = true} =
        {v | ∀ t ∈ Finset.univ, v t = false}ᶜ := by ext v; simp [Bool.not_eq_false]
    rw [hcomp, measureReal_compl MeasurableSet.of_discrete, probReal_univ,
      bernoulliRowMeasure_real_forall_false, Finset.card_univ, Fintype.card_fin,
      unitInterval.coe_symm_eq, Set.Icc.coe_pow, unitInterval.coe_symm_eq]
  exact (hasLaw_card_filter_rows (T := N) p _ (unitInterval.symm ((unitInterval.symm p) ^ T))
    hq).comp ⟨Measurable.of_discrete.aemeasurable,
      (measurePreserving_transpose_bernoulliDesignMeasure T N p).map_eq⟩

private lemma card_defective_eq_sum {N d : ℕ} {K : Fin d → ℕ} {u₀ : Fin N → DefectivityLevel d}
    (hu₀ : u₀ ∈ defectiveVectors d N K) :
    (Finset.univ.filter fun i : Fin N ↦ u₀ i < ⊤).card = ∑ s : Fin d, K s := by
  rw [card_filter_u_lt_top]; exact Finset.sum_congr rfl fun s _ ↦ mem_defectiveVectors.mp hu₀ s

private lemma split_testOutcome_eq {T N d : ℕ} [NeZero d] {u₀ : Fin N → DefectivityLevel d}
    {D : Finset (Fin N)} (hD : D = Finset.univ.filter fun i : Fin N ↦ u₀ i < ⊤)
    (eD : {i : Fin N // i ∈ D} ≃ Fin D.card) (x : TestMatrix T N) (t : Fin T) :
    testOutcome x u₀ t =
      testOutcome (fun s j ↦ x s (eD.symm j).1) (fun j ↦ u₀ (eD.symm j).1) t := by
  rw [testOutcome_def, testOutcome_def]
  refine le_antisymm (Finset.le_inf fun j hj ↦ ?_) (Finset.le_inf fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hlt : u₀ i < ⊤
    · let i' := eD ⟨i, hD ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩
      have hi' : (fun s j ↦ x s (eD.symm j).1) t i' = true := by simpa [i'] using hi
      have hle := testOutcome_le (x := fun s j ↦ x s (eD.symm j).1)
        (u := fun j ↦ u₀ (eD.symm j).1) hi'
      rw [testOutcome_def] at hle
      simpa [i'] using hle
    · rw [not_lt, top_le_iff] at hlt; rw [hlt]; exact le_top

private lemma split_soleDefective_iff {T N d : ℕ} {u₀ : Fin N → DefectivityLevel d}
    {D : Finset (Fin N)} (hD : D = Finset.univ.filter fun i : Fin N ↦ u₀ i < ⊤)
    (eD : {i : Fin N // i ∈ D} ≃ Fin D.card) (x : TestMatrix T N) {i : Fin N} (hi : u₀ i < ⊤)
    (t : Fin T) :
    (x t i = true ∧ ∀ j : Fin N, j ≠ i → u₀ j ≤ u₀ i → x t j = false) ↔
      ((fun s j ↦ x s (eD.symm j).1) t
        (eD ⟨i, hD ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) = true ∧
        ∀ k, k ≠ eD ⟨i, hD ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩ →
          u₀ (eD.symm k).1 ≤ u₀ (eD.symm (eD ⟨i, hD ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, hi⟩⟩)).1 → (fun s j ↦ x s (eD.symm j).1) t k = false) := by
  let iD := eD ⟨i, hD ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have heq : (eD.symm iD).1 = i := by simp [iD]
  refine ⟨fun ⟨hti, hsole⟩ ↦ ⟨by simpa [iD] using hti, fun k hki hle ↦ ?_⟩,
    fun ⟨hti, hsole⟩ ↦ ⟨by simpa [iD] using hti, fun j hji hle ↦ ?_⟩⟩
  · refine hsole (eD.symm k).1 (fun h ↦ hki ?_) (heq ▸ hle)
    exact (eD.apply_symm_apply k).symm.trans (congrArg eD (Subtype.ext h))
  · have hjlt : u₀ j < ⊤ := hle.trans_lt hi
    let jD := eD ⟨j, hD ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt⟩⟩
    have hjne : jD ≠ iD := fun h ↦ hji (by
      simpa [jD, iD] using congrArg Subtype.val (eD.injective h))
    simpa [jD] using hsole jD hjne (by simpa [jD, iD] using hle)

private lemma split_intrudingNondefCount {T N d : ℕ} [NeZero d]
    {u₀ : Fin N → DefectivityLevel d} (r : Fin d) {D : Finset (Fin N)}
    (hD : D = Finset.univ.filter fun i : Fin N ↦ u₀ i < ⊤)
    (eN : {i : Fin N // i ∉ D} ≃ Fin (N - D.card)) (x : TestMatrix T N) :
    intrudingNondefCount x u₀ (r : DefectivityLevel d) =
      (Finset.univ.filter fun k ↦
        ∀ t : Fin T, (r : DefectivityLevel d) < testOutcome x u₀ t →
          x t (eN.symm k).1 = false).card := by
  rw [intrudingNondefCount_def]
  refine Finset.card_bij
    (fun i hi ↦ eN ⟨i, by rw [hD]; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      not_lt, top_le_iff]; exact (Finset.mem_filter.mp hi).2.1⟩)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro t hlt; by_contra hnot
      have hxt : x t i = true := Bool.eq_true_of_not_eq_false (by simpa using hnot)
      exact absurd ((testOutcome_le_itemMaxOutcome hxt).trans hi.2) (not_le_of_gt hlt))
    (fun _ _ _ _ h ↦ by simpa using congrArg Subtype.val (eN.injective h))
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hk_top : u₀ (eN.symm k).1 = ⊤ := by
        have hp : (eN.symm k).1 ∉ Finset.univ.filter fun i : Fin N ↦ u₀ i < ⊤ :=
          hD ▸ (eN.symm k).2
        simpa [not_lt, top_le_iff] using hp
      refine ⟨(eN.symm k).1, ⟨hk_top, itemMaxOutcome_le_iff.mpr fun t ht ↦ ?_⟩, by simp⟩
      by_contra hnot; exact absurd ht (by simp [hk t (lt_of_not_ge hnot)]))

private lemma split_testedNondefCount {T N d : ℕ} [NeZero d]
    {u₀ : Fin N → DefectivityLevel d} (l : Fin d) {D : Finset (Fin N)}
    (hD : D = Finset.univ.filter fun i : Fin N ↦ u₀ i < ⊤)
    (eN : {i : Fin N // i ∉ D} ≃ Fin (N - D.card)) (x : TestMatrix T N) :
    testedNondefCount x u₀ (l : DefectivityLevel d) =
      (Finset.univ.filter fun k ↦
        (∀ t : Fin T, (l : DefectivityLevel d) < testOutcome x u₀ t →
          x t (eN.symm k).1 = false) ∧
        (∃ t : Fin T, testOutcome x u₀ t = (l : DefectivityLevel d) ∧
          x t (eN.symm k).1 = true)).card := by
  rw [testedNondefCount_def]
  refine Finset.card_bij
    (fun i hi ↦ eN ⟨i, by rw [hD]; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      not_lt, top_le_iff]; exact (Finset.mem_filter.mp hi).2.1⟩)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨fun t hlt ↦ by_contra fun hnot ↦ ?_, ?_⟩
      · have hti : x t i = true := Bool.eq_true_of_not_eq_false (by simpa using hnot)
        exact absurd (hi.2.2 ▸ testOutcome_le_itemMaxOutcome hti) (not_le_of_gt hlt)
      · obtain ⟨t, hti, hyt⟩ :=
          exists_eq_itemMaxOutcome_of_tested (u := u₀) (isTestedItem_iff.mp hi.2.1)
        exact ⟨t, hyt.trans hi.2.2, by simpa using hti⟩)
    (fun _ _ _ _ h ↦ by simpa using congrArg Subtype.val (eN.injective h))
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hk_top : u₀ (eN.symm k).1 = ⊤ := by
        have hp : (eN.symm k).1 ∉ Finset.univ.filter fun i : Fin N ↦ u₀ i < ⊤ :=
          hD ▸ (eN.symm k).2
        simpa [not_lt, top_le_iff] using hp
      obtain ⟨t₀, ht₀, htk⟩ := hk.2
      refine ⟨(eN.symm k).1, ⟨hk_top, isTestedItem_iff.mpr ⟨t₀, htk⟩, le_antisymm ?_ ?_⟩, by simp⟩
      · exact itemMaxOutcome_le_iff.mpr fun t ht ↦ by_contra fun hnot ↦
          absurd ht (by simp [hk.1 t (lt_of_not_ge hnot)])
      · exact ht₀ ▸ testOutcome_le_itemMaxOutcome htk)

/-! ### Conditional distribution of `G_r` -/

/-- Joint probability identity for `(mVectorCounts u₀ x = m, intrudingNondefCount x u₀ r = g)`. -/
theorem bernoulliDesignMeasure_real_intruding_and_mVectorCounts {T N d : ℕ} [NeZero d]
    {K : Fin d → ℕ} {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K)
    (p : unitInterval) (r : Fin d) (m : Option (Fin d ⊕ {i : Fin N // u₀ i < ⊤}) → ℕ)
    (g : ℕ) :
    (bernoulliDesignMeasure T N p).real
        ({x | mVectorCounts u₀ x = m} ∩
          (fun x ↦ intrudingNondefCount x u₀ (r : DefectivityLevel d)) ⁻¹' {g}) =
      Bin(N - ∑ s, K s, (unitInterval.symm p) ^ aboveCountSum u₀ r m).real {g} *
        (bernoulliDesignMeasure T N p).real {x | mVectorCounts u₀ x = m} := by
  classical
  let D := Finset.univ.filter fun i : Fin N ↦ u₀ i < ⊤
  have hDc : D.card = ∑ s, K s := card_defective_eq_sum hu₀
  let eD := Fintype.equivFinOfCardEq (Fintype.card_coe D)
  let eN := Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl] :
    Fintype.card {i : Fin N // i ∉ D} = N - D.card)
  let split : TestMatrix T N → TestMatrix T D.card × TestMatrix T (N - D.card) := fun x ↦
    ((fun t j ↦ x t (eD.symm j).1), (fun t j ↦ x t (eN.symm j).1))
  have hmp : MeasurePreserving split (bernoulliDesignMeasure T N p)
      ((bernoulliDesignMeasure T D.card p).prod (bernoulliDesignMeasure T (N - D.card) p)) :=
    measurePreserving_splitCols_equiv_bernoulliDesignMeasure T D eD eN p
  let uD : Fin D.card → DefectivityLevel d := fun j ↦ u₀ (eD.symm j).1
  let isMV : TestMatrix T D.card → Prop := fun xD ↦
    (fun e ↦ match e with
      | none => negTestCount xD uD
      | some (Sum.inl s) => multiLevelTestCount xD uD s
      | some (Sum.inr i) => soleDefectiveTestCount xD uD
          (eD ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, i.2⟩⟩)) = m
  have hmvec : ∀ x, mVectorCounts u₀ x = m ↔ isMV (split x).1 := fun x ↦ by
    simp only [isMV, funext_iff]; constructor <;> intro h e <;> cases e with
    | none => simpa [negTestCount_def, split_testOutcome_eq rfl eD x] using h none
    | some s => cases s with
      | inl s =>
        have hs_eq := h (some (Sum.inl s))
        simp only [mVectorCounts_inl, multiLevelTestCount_def,
          split_testOutcome_eq rfl eD x] at hs_eq ⊢
        have hcard : ∀ t, (Finset.univ.filter fun j : Fin N ↦
              u₀ j = (s : DefectivityLevel d) ∧ x t j = true).card =
            (Finset.univ.filter fun j : Fin D.card ↦
              uD j = (s : DefectivityLevel d) ∧ (split x).1 t j = true).card := fun t ↦
          Finset.card_bij (fun j hj ↦ eD ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,
              (Finset.mem_filter.mp hj).2.1 ▸ WithTop.coe_lt_top s⟩⟩)
            (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [split, uD] using (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h' ↦ by simpa using congrArg Subtype.val (eD.injective h'))
            (fun j hj ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, split, uD] at hj
              exact ⟨(eD.symm j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, by simp⟩)
        simpa [hcard] using hs_eq
      | inr i =>
        have hi_eq := h (some (Sum.inr i))
        simp only [mVectorCounts_inr, soleDefectiveTestCount_def] at hi_eq ⊢
        simpa [split_soleDefective_iff rfl eD x i.2, uD, split] using hi_eq
  let Rgt : TestMatrix T D.card → Finset (Fin T) := fun xD ↦
    Finset.univ.filter fun t : Fin T ↦ (r : DefectivityLevel d) < testOutcome xD uD t
  have hintr : ∀ x, intrudingNondefCount x u₀ (r : DefectivityLevel d) =
      (Finset.univ.filter fun k : Fin (N - D.card) ↦
        ∀ t ∈ Rgt (split x).1, (split x).2 t k = false).card := fun x ↦ by
    rw [split_intrudingNondefCount r rfl eN x]; congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rgt, split, uD]
    exact forall_congr' fun t ↦ by rw [split_testOutcome_eq rfl eD x t]
  let B : TestMatrix T D.card → TestMatrix T (N - D.card) → Prop := fun xD xN ↦
    (Finset.univ.filter fun k ↦ ∀ t ∈ Rgt xD, xN t k = false).card = g
  have hpre1 : ({x : TestMatrix T N | mVectorCounts u₀ x = m} ∩
      (fun x ↦ intrudingNondefCount x u₀ (r : DefectivityLevel d)) ⁻¹' {g}) =
      split ⁻¹' {z | isMV z.1 ∧ B z.1 z.2} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      hmvec x, hintr x, B]
  have hpre2 : {x : TestMatrix T N | mVectorCounts u₀ x = m} = split ⁻¹' {z | isMV z.1} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hmvec x]
  rw [hpre1, hpre2]
  conv_lhs => rw [measureReal_def, hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
    ← measureReal_def]
  conv_rhs =>
    arg 2
    rw [measureReal_def, hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
      ← measureReal_def]
  refine measureReal_prod_filter_eq_mul _ _ isMV B _ fun xD hxD ↦ ?_
  have hRc : (Rgt xD).card = aboveCountSum u₀ r m := by
    let x₀ : TestMatrix T N := fun t i ↦ if hi : i ∈ D then xD t (eD ⟨i, hi⟩) else false
    have hx₀_split : (split x₀).1 = xD := by funext t j; simp [split, x₀, (eD.symm j).2]
    have hx₀_m : mVectorCounts u₀ x₀ = m := (hmvec x₀).mpr (hx₀_split ▸ hxD)
    have habove : (Rgt xD).card = aboveLevelTestCount x₀ u₀ r := by
      rw [aboveLevelTestCount_def]; congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rgt,
        split_testOutcome_eq rfl eD x₀ t]
      rw [show (fun s j ↦ x₀ s (eD.symm j).1) = xD from hx₀_split]
    rw [habove, ← aboveCountSum_mVectorCounts u₀ x₀ r, hx₀_m]
  let eR1 := Fintype.equivFinOfCardEq (Fintype.card_coe (Rgt xD))
  let eR2 := Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl] :
    Fintype.card {t : Fin T // t ∉ Rgt xD} = T - (Rgt xD).card)
  have hmpR := measurePreserving_splitRows_equiv_bernoulliDesignMeasure (N - D.card) (Rgt xD)
    eR1 eR2 p
  let g₁ : TestMatrix (Rgt xD).card (N - D.card) → ℕ := fun y ↦
    (Finset.univ.filter fun k ↦ ∀ s, y s k = false).card
  have hpreR : {xN : TestMatrix T (N - D.card) | B xD xN} =
      (fun xN ↦ ((fun s ↦ xN (eR1.symm s).1), (fun s ↦ xN (eR2.symm s).1))) ⁻¹'
        ((g₁ ⁻¹' {g}) ×ˢ Set.univ) := by
    ext xN; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_univ, and_true, B, g₁]
    rw [show (Finset.univ.filter fun k ↦ ∀ t ∈ Rgt xD, xN t k = false) =
        Finset.univ.filter fun k ↦ ∀ s, xN (eR1.symm s).1 k = false by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h s ↦ h _ (eR1.symm s).2, fun h t ht ↦ by simpa using h (eR1 ⟨t, ht⟩)⟩]
  rw [hpreR, measureReal_def, hmpR.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
    Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
    ← map_measureReal_apply Measurable.of_discrete (measurableSet_singleton g),
    (hasLaw_card_filter_forall_false_cols (T := (Rgt xD).card) (N := N - D.card) p).map_eq,
    hDc, hRc]

/-- Conditional Binomial distribution of `G_r` given `M = m`. -/
theorem hasLaw_intrudingNondefCount_cond_mVectorCounts {T N d : ℕ} [NeZero d] {K : Fin d → ℕ}
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) (p : unitInterval)
    (r : Fin d) (m : Option (Fin d ⊕ {i : Fin N // u₀ i < ⊤}) → ℕ)
    (hpos : bernoulliDesignMeasure T N p {x | mVectorCounts u₀ x = m} ≠ 0) :
    HasLaw (fun x : TestMatrix T N ↦ intrudingNondefCount x u₀ (r : DefectivityLevel d))
      Bin(N - ∑ s, K s, (unitInterval.symm p) ^ aboveCountSum u₀ r m)
      (bernoulliDesignMeasure T N p)[| {x | mVectorCounts u₀ x = m}] :=
  hasLaw_cond_of_real_inter_eq _ MeasurableSet.of_discrete hpos Measurable.of_discrete _
    fun g ↦ bernoulliDesignMeasure_real_intruding_and_mVectorCounts hu₀ p r m g

/-- Joint probability identity for `(\overline{M}_r = a, G_r = g)`. -/
theorem bernoulliDesignMeasure_real_intruding_and_aboveLevel {T N d : ℕ} [NeZero d]
    {K : Fin d → ℕ} {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K)
    (p : unitInterval) (r : Fin d) (a g : ℕ) :
    (bernoulliDesignMeasure T N p).real
        ({x | aboveLevelTestCount x u₀ r = a} ∩
          (fun x ↦ intrudingNondefCount x u₀ (r : DefectivityLevel d)) ⁻¹' {g}) =
      Bin(N - ∑ s, K s, (unitInterval.symm p) ^ a).real {g} *
        (bernoulliDesignMeasure T N p).real {x | aboveLevelTestCount x u₀ r = a} := by
  classical
  let M_a : Finset (Option (Fin d ⊕ {i : Fin N // u₀ i < ⊤}) → ℕ) :=
    ((Finset.univ : Finset (TestMatrix T N)).image (mVectorCounts u₀)).filter
      fun m ↦ aboveCountSum u₀ r m = a
  have hpart_A : {x : TestMatrix T N | aboveLevelTestCount x u₀ r = a} =
      ⋃ m ∈ M_a, {x | mVectorCounts u₀ x = m} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and, M_a]
    exact ⟨fun ha ↦ ⟨mVectorCounts u₀ x, ⟨⟨x, rfl⟩, (aboveCountSum_mVectorCounts u₀ x r).trans ha⟩,
        rfl⟩,
      fun ⟨m, ⟨_, hm⟩, hx⟩ ↦ by rw [← aboveCountSum_mVectorCounts u₀ x r, hx, hm]⟩
  have hdisj : (M_a : Set _).PairwiseDisjoint
      fun m ↦ {x : TestMatrix T N | mVectorCounts u₀ x = m} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hdisj_int : (M_a : Set _).PairwiseDisjoint fun m ↦
      {x : TestMatrix T N | mVectorCounts u₀ x = m} ∩
        (fun x ↦ intrudingNondefCount x u₀ (r : DefectivityLevel d)) ⁻¹' {g} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  rw [hpart_A, Set.iUnion₂_inter,
    measureReal_biUnion_finset hdisj_int (fun _ _ ↦ MeasurableSet.of_discrete),
    measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [bernoulliDesignMeasure_real_intruding_and_mVectorCounts hu₀ p r m g,
    (Finset.mem_filter.mp hm).2]

/-- Joint zero-intruder probability `P(\overline{M}_r = a ∧ G_r = 0)`. -/
theorem bernoulliDesignMeasure_real_intruding_eq_zero_and_aboveLevel {T N d : ℕ} [NeZero d]
    {K : Fin d → ℕ} {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K)
    (p : unitInterval) (r : Fin d) (a : ℕ) :
    (bernoulliDesignMeasure T N p).real
        {x | aboveLevelTestCount x u₀ r = a ∧
          intrudingNondefCount x u₀ (r : DefectivityLevel d) = 0} =
      (1 - (1 - (p : ℝ)) ^ a) ^ (N - ∑ s, K s) *
        (bernoulliDesignMeasure T N p).real {x | aboveLevelTestCount x u₀ r = a} := by
  have h := bernoulliDesignMeasure_real_intruding_and_aboveLevel (T := T) hu₀ p r a 0
  rw [binomial_real_zero, Set.Icc.coe_pow, unitInterval.coe_symm_eq] at h; exact h

/-- Conditional Binomial distribution of `G_r` given `\overline{M}_r = a`. -/
theorem hasLaw_intrudingNondefCount_cond_aboveLevel {T N d : ℕ} [NeZero d] {K : Fin d → ℕ}
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) (p : unitInterval)
    (r : Fin d) (a : ℕ)
    (hpos : bernoulliDesignMeasure T N p {x | aboveLevelTestCount x u₀ r = a} ≠ 0) :
    HasLaw (fun x : TestMatrix T N ↦ intrudingNondefCount x u₀ (r : DefectivityLevel d))
      Bin(N - ∑ s, K s, (unitInterval.symm p) ^ a)
      (bernoulliDesignMeasure T N p)[| {x | aboveLevelTestCount x u₀ r = a}] :=
  hasLaw_cond_of_real_inter_eq _ MeasurableSet.of_discrete hpos Measurable.of_discrete _
    fun g ↦ bernoulliDesignMeasure_real_intruding_and_aboveLevel hu₀ p r a g

/-! ### Shared subblock helper for `\label{lem:Lrscond}` and `\label{lem:hdist}` -/

private lemma split_subblock_cond {T N d : ℕ} [NeZero d] {u₀ : Fin N → DefectivityLevel d}
    (p : unitInterval) (r : Fin d) {D : Finset (Fin N)}
    (hD : D = Finset.univ.filter fun i : Fin N ↦ u₀ i < ⊤)
    (eD : {i : Fin N // i ∈ D} ≃ Fin D.card) (eN : {i : Fin N // i ∉ D} ≃ Fin (N - D.card))
    (A : TestMatrix T D.card → Prop) (R₂ : TestMatrix T D.card → Finset (Fin T))
    (W_full : TestMatrix T N → ℕ)
    (W_sub : ∀ (m' : ℕ), Finset (Fin (N - D.card)) → TestMatrix m' (N - D.card) → ℕ)
    (m g k : ℕ) (c : ℝ)
    (hdisj : ∀ xD, Disjoint (Finset.univ.filter fun t : Fin T ↦
      (r : DefectivityLevel d) < testOutcome xD (fun j ↦ u₀ (eD.symm j).1) t) (R₂ xD))
    (hcard : ∀ xD, A xD → (R₂ xD).card = m)
    (hW : ∀ x, W_full x =
      let xD : TestMatrix T D.card := fun t j ↦ x t (eD.symm j).1
      let xN : TestMatrix T (N - D.card) := fun t j ↦ x t (eN.symm j).1
      let S : Finset (Fin (N - D.card)) := Finset.univ.filter fun q ↦
        ∀ t : Fin T, (r : DefectivityLevel d) < testOutcome xD (fun j ↦ u₀ (eD.symm j).1) t →
          xN t q = false
      let eR := Fintype.equivFinOfCardEq (Fintype.card_coe (R₂ xD))
      W_sub (R₂ xD).card S (fun s ↦ xN (eR.symm s).1))
    (hW_perm : ∀ {m' : ℕ} (σ : Equiv.Perm (Fin m')) (S : Finset (Fin (N - D.card)))
      (z : TestMatrix m' (N - D.card)), W_sub m' S (fun s ↦ z (σ s)) = W_sub m' S z)
    (hc : ∀ S : Finset (Fin (N - D.card)), S.card = g →
      (bernoulliDesignMeasure m (N - D.card) p).real {z | W_sub m S z = k} = c)
    (EA : TestMatrix T N → Prop)
    (hEA : ∀ x, EA x ↔ A (fun t j ↦ x t (eD.symm j).1)) :
    (bernoulliDesignMeasure T N p).real
        ({x | EA x ∧ intrudingNondefCount x u₀ (r : DefectivityLevel d) = g} ∩ W_full ⁻¹' {k}) =
      c * (bernoulliDesignMeasure T N p).real
        {x | EA x ∧ intrudingNondefCount x u₀ (r : DefectivityLevel d) = g} := by
  classical
  let split : TestMatrix T N → TestMatrix T D.card × TestMatrix T (N - D.card) := fun x ↦
    ((fun t j ↦ x t (eD.symm j).1), (fun t j ↦ x t (eN.symm j).1))
  have hmp : MeasurePreserving split (bernoulliDesignMeasure T N p)
      ((bernoulliDesignMeasure T D.card p).prod (bernoulliDesignMeasure T (N - D.card) p)) :=
    measurePreserving_splitCols_equiv_bernoulliDesignMeasure T D eD eN p
  let uD : Fin D.card → DefectivityLevel d := fun j ↦ u₀ (eD.symm j).1
  let Rgt : TestMatrix T D.card → Finset (Fin T) := fun xD ↦
    Finset.univ.filter fun t : Fin T ↦ (r : DefectivityLevel d) < testOutcome xD uD t
  let Sfn : TestMatrix T D.card → TestMatrix T (N - D.card) → Finset (Fin (N - D.card)) :=
    fun xD xN ↦ Finset.univ.filter fun q ↦ ∀ t ∈ Rgt xD, xN t q = false
  have hS_card : ∀ x, (Sfn (split x).1 (split x).2).card =
      intrudingNondefCount x u₀ (r : DefectivityLevel d) := fun x ↦ by
    rw [split_intrudingNondefCount r hD eN x]; congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rgt, split, uD, Sfn]
    exact forall_congr' fun t ↦ by rw [split_testOutcome_eq hD eD x t]
  have hpre1 : ({x | EA x ∧ intrudingNondefCount x u₀ (r : DefectivityLevel d) = g} ∩
      W_full ⁻¹' {k}) = split ⁻¹' {z | A z.1 ∧ (Sfn z.1 z.2).card = g ∧
        W_sub (R₂ z.1).card (Sfn z.1 z.2) (fun s ↦ z.2 ((Fintype.equivFinOfCardEq
          (Fintype.card_coe (R₂ z.1))).symm s).1) = k} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      hEA x, ← hS_card x, hW x]
    have hS_eq : Sfn (split x).1 (split x).2 = Finset.univ.filter fun q ↦
        ∀ t, (r : DefectivityLevel d) < testOutcome (split x).1 uD t → (split x).2 t q = false := by
      ext q; simp [Rgt, Sfn]
    dsimp only [split, uD] at hS_eq ⊢; rw [← hS_eq, and_assoc]
  have hpre2 : {x | EA x ∧ intrudingNondefCount x u₀ (r : DefectivityLevel d) = g} =
      split ⁻¹' {z | A z.1 ∧ (Sfn z.1 z.2).card = g} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hEA x, ← hS_card x]; rfl
  rw [hpre1, hpre2, measureReal_def, measureReal_def,
    hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
    hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet, ← measureReal_def,
    ← measureReal_def]
  refine measureReal_prod_filter_and_eq_mul _ _ A (fun xD xN ↦ (Sfn xD xN).card = g)
    (fun xD xN ↦ W_sub (R₂ xD).card (Sfn xD xN) (fun s ↦ xN ((Fintype.equivFinOfCardEq
      (Fintype.card_coe (R₂ xD))).symm s).1) = k) _ fun xD hxD ↦ ?_
  let eR1 := Fintype.equivFinOfCardEq (Fintype.card_coe (Rgt xD))
  let eR2 := Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl] :
    Fintype.card {t : Fin T // t ∉ Rgt xD} = T - (Rgt xD).card)
  let splitR : TestMatrix T (N - D.card) →
      TestMatrix (Rgt xD).card (N - D.card) × TestMatrix (T - (Rgt xD).card) (N - D.card) :=
    fun xN ↦ ((fun s ↦ xN (eR1.symm s).1), (fun s ↦ xN (eR2.symm s).1))
  have hmpR : MeasurePreserving splitR (bernoulliDesignMeasure T (N - D.card) p)
      ((bernoulliDesignMeasure (Rgt xD).card (N - D.card) p).prod
        (bernoulliDesignMeasure (T - (Rgt xD).card) (N - D.card) p)) :=
    measurePreserving_splitRows_equiv_bernoulliDesignMeasure (N - D.card) (Rgt xD) eR1 eR2 p
  let R₂2 : Finset (Fin (T - (Rgt xD).card)) :=
    Finset.univ.filter fun s ↦ (eR2.symm s).1 ∈ R₂ xD
  have hR₂2_card : R₂2.card = (R₂ xD).card :=
    Finset.card_bij (fun s _ ↦ (eR2.symm s).1) (fun _ hs ↦ (Finset.mem_filter.mp hs).2)
      (fun _ _ _ _ h ↦ eR2.symm.injective (Subtype.ext h))
      (fun t ht ↦ ⟨eR2 ⟨t, Finset.disjoint_right.mp (hdisj xD) ht⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ht⟩, by simp⟩)
  let SG : TestMatrix (Rgt xD).card (N - D.card) → Finset (Fin (N - D.card)) := fun y₁ ↦
    Finset.univ.filter fun q ↦ ∀ s, y₁ s q = false
  let eS1 := Fintype.equivFinOfCardEq (Fintype.card_coe R₂2)
  let eS2 := Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl] :
    Fintype.card {s : Fin (T - (Rgt xD).card) // s ∉ R₂2} = (T - (Rgt xD).card) - R₂2.card)
  let eR := Fintype.equivFinOfCardEq (Fintype.card_coe (R₂ xD))
  let eC : Fin R₂2.card ≃ Fin (R₂ xD).card :=
    ((Equiv.mk
      (fun s : {s // s ∈ R₂2} ↦ (⟨(eR2.symm s.1).1, (Finset.mem_filter.mp s.2).2⟩ :
        {t // t ∈ R₂ xD}))
      (fun t : {t // t ∈ R₂ xD} ↦ ⟨eR2 ⟨t.1, Finset.disjoint_right.mp (hdisj xD) t.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩)
      (fun _ ↦ Subtype.ext (by simp))
      (fun _ ↦ Subtype.ext (by simp))).symm.trans eS1).symm.trans eR
  have hW_eq : ∀ xN : TestMatrix T (N - D.card),
      W_sub (R₂ xD).card (Sfn xD xN) (fun s ↦ xN (eR.symm s).1) =
        W_sub (R₂ xD).card (SG (splitR xN).1)
          (fun s ↦ (splitR xN).2 (eS1.symm (Fin.cast hR₂2_card.symm s)).1) := fun xN ↦ by
    have hSG : Sfn xD xN = SG (splitR xN).1 := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sfn, SG, splitR]
      exact ⟨fun h s ↦ h _ (eR1.symm s).2, fun h t ht ↦ by simpa using h (eR1 ⟨t, ht⟩)⟩
    rw [hSG]
    let finCast : Fin R₂2.card ≃ Fin (R₂ xD).card :=
      ⟨Fin.cast hR₂2_card, Fin.cast hR₂2_card.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let pσ : Equiv.Perm (Fin (R₂ xD).card) := eC.symm.trans finCast
    have hfun : (fun s ↦ xN (eR.symm s).1) =
        fun s ↦ (splitR xN).2 (eS1.symm (Fin.cast hR₂2_card.symm (pσ s))).1 := by
      funext s; dsimp only [splitR]
      have hcast : Fin.cast hR₂2_card.symm (pσ s) =
          eS1 ⟨eR2 ⟨(eR.symm s).1, Finset.disjoint_right.mp (hdisj xD) (eR.symm s).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩ := by
        apply Fin.ext; rfl
      rw [hcast]; simp
    rw [hfun, hW_perm pσ (SG (splitR xN).1)
      (fun s ↦ (splitR xN).2 (eS1.symm (Fin.cast hR₂2_card.symm s)).1)]
  have hpreR1 : {xN | (Sfn xD xN).card = g ∧
      W_sub (R₂ xD).card (Sfn xD xN) (fun s ↦ xN (eR.symm s).1) = k} =
      splitR ⁻¹' {w | (SG w.1).card = g ∧
        W_sub (R₂ xD).card (SG w.1)
          (fun s ↦ w.2 (eS1.symm (Fin.cast hR₂2_card.symm s)).1) = k} := by
    ext xN; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hSG : Sfn xD xN = SG (splitR xN).1 := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sfn, SG, splitR]
      exact ⟨fun h s ↦ h _ (eR1.symm s).2, fun h t ht ↦ by simpa using h (eR1 ⟨t, ht⟩)⟩
    rw [hW_eq xN, hSG]
  have hpreR2 : {xN | (Sfn xD xN).card = g} = splitR ⁻¹' {w | (SG w.1).card = g} := by
    ext xN; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hSG : Sfn xD xN = SG (splitR xN).1 := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sfn, SG, splitR]
      exact ⟨fun h s ↦ h _ (eR1.symm s).2, fun h t ht ↦ by simpa using h (eR1 ⟨t, ht⟩)⟩
    rw [hSG]
  rw [hpreR1, hpreR2]
  conv_lhs =>
    rw [measureReal_def, hmpR.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
      ← measureReal_def]
  conv_rhs =>
    rw [measureReal_def, hmpR.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
      ← measureReal_def]
  refine measureReal_prod_filter_eq_mul _ _ (fun y₁ ↦ (SG y₁).card = g)
    (fun (y₁ : TestMatrix (Rgt xD).card (N - D.card))
        (y₂ : TestMatrix (T - (Rgt xD).card) (N - D.card)) ↦
      W_sub (R₂ xD).card (SG y₁)
        (fun s ↦ y₂ (eS1.symm (Fin.cast hR₂2_card.symm s)).1) = k) c fun y₁ hy₁ ↦ ?_
  have hmpS := measurePreserving_splitRows_equiv_bernoulliDesignMeasure (N - D.card) R₂2 eS1 eS2 p
  let f : TestMatrix R₂2.card (N - D.card) → ℕ :=
    fun z₁ ↦ W_sub (R₂ xD).card (SG y₁) (fun s ↦ z₁ (Fin.cast hR₂2_card.symm s))
  have hpreS : {y₂ : TestMatrix (T - (Rgt xD).card) (N - D.card) |
      W_sub (R₂ xD).card (SG y₁)
        (fun s ↦ y₂ (eS1.symm (Fin.cast hR₂2_card.symm s)).1) = k} =
      (fun y₂ ↦ ((fun s ↦ y₂ (eS1.symm s).1), (fun s ↦ y₂ (eS2.symm s).1))) ⁻¹'
        ((f ⁻¹' {k}) ×ˢ Set.univ) := by ext y₂; simp [f]
  rw [hpreS, measureReal_def, hmpS.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
    Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
  have hm_eq := hcard xD hxD; subst hm_eq
  let finCast : Fin R₂2.card ≃ Fin (R₂ xD).card :=
    ⟨Fin.cast hR₂2_card, Fin.cast hR₂2_card.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e_cast : TestMatrix R₂2.card (N - D.card) ≃ TestMatrix (R₂ xD).card (N - D.card) :=
    ⟨fun z₁ s ↦ z₁ (Fin.cast hR₂2_card.symm s), fun z s ↦ z (Fin.cast hR₂2_card s),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmp_cast : MeasurePreserving e_cast (bernoulliDesignMeasure R₂2.card (N - D.card) p)
      (bernoulliDesignMeasure (R₂ xD).card (N - D.card) p) := by
    refine ⟨Measurable.of_discrete, Measure.ext_of_singleton fun z ↦ ?_⟩
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, ← measureReal_def,
      map_measureReal_apply Measurable.of_discrete (measurableSet_singleton z)]
    have hpre : e_cast ⁻¹' {z} = {e_cast.symm z} := by
      ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact e_cast.eq_symm_apply.symm
    rw [hpre, bernoulliDesignMeasure_real_singleton, bernoulliDesignMeasure_real_singleton]
    exact Fintype.prod_equiv finCast _ _ fun _ ↦ rfl
  have hpre_cast : f ⁻¹' {k} = e_cast ⁻¹' {z | W_sub (R₂ xD).card (SG y₁) z = k} := rfl
  rw [hpre_cast, measureReal_def,
    hmp_cast.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet, ← measureReal_def]
  exact hc (SG y₁) hy₁

/-! ### Conditional distribution of `L_{r,s}` -/

/-- Joint probability identity for `(M_{r,s} = m, G_r = g, L_{r,s} = k)`. -/
theorem bernoulliDesignMeasure_real_ddWitnessCount_and_soleDefective_and_intruding {T N d : ℕ}
    [NeZero d] (u₀ : Fin N → DefectivityLevel d) (p : unitInterval) {i : Fin N} {r : Fin d}
    (hir : u₀ i = (r : DefectivityLevel d)) (m g k : ℕ) :
    (bernoulliDesignMeasure T N p).real
        ({x | soleDefectiveTestCount x u₀ i = m ∧
            intrudingNondefCount x u₀ (r : DefectivityLevel d) = g} ∩
          (fun x ↦ ddWitnessCount x u₀ i) ⁻¹' {k}) =
      Bin(m, (unitInterval.symm p) ^ g).real {k} *
        (bernoulliDesignMeasure T N p).real
          {x | soleDefectiveTestCount x u₀ i = m ∧
            intrudingNondefCount x u₀ (r : DefectivityLevel d) = g} := by
  classical
  let D := Finset.univ.filter fun j : Fin N ↦ u₀ j < ⊤
  let eD := Fintype.equivFinOfCardEq (Fintype.card_coe D)
  let eN := Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl] :
    Fintype.card {j : Fin N // j ∉ D} = N - D.card)
  let uD : Fin D.card → DefectivityLevel d := fun j ↦ u₀ (eD.symm j).1
  let iD : Fin D.card :=
    eD ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hir ▸ WithTop.coe_lt_top r⟩⟩
  let Rsole : TestMatrix T D.card → Finset (Fin T) := fun xD ↦
    Finset.univ.filter fun t : Fin T ↦ xD t iD = true ∧ ∀ j, j ≠ iD → uD j ≤ uD iD → xD t j = false
  let W_sub (m' : ℕ) (S : Finset (Fin (N - D.card))) (z : TestMatrix m' (N - D.card)) : ℕ :=
    (Finset.univ.filter fun s : Fin m' ↦ ∀ q ∈ S, z s q = false).card
  refine split_subblock_cond p r rfl eD eN (fun xD ↦ (Rsole xD).card = m) Rsole
    (fun x ↦ ddWitnessCount x u₀ i) W_sub m g k _ ?_ (fun _ h ↦ h) ?_ ?_ ?_
    (fun x ↦ soleDefectiveTestCount x u₀ i = m) ?_
  · intro xD; rw [Finset.disjoint_left]; intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rsole] at ht1 ht2
    have huD : uD iD = (r : DefectivityLevel d) := by simpa [uD, iD] using hir
    rw [testOutcome_eq_of_soleDefective ht2.1 ht2.2, huD] at ht1; exact lt_irrefl _ ht1
  · intro x; dsimp only [W_sub]; rw [ddWitnessCount_def]
    let xD := fun t j ↦ x t (eD.symm j).1
    let xN := fun t j ↦ x t (eN.symm j).1
    let S := Finset.univ.filter fun q ↦
      ∀ t, (r : DefectivityLevel d) < testOutcome xD uD t → xN t q = false
    let eR := Fintype.equivFinOfCardEq (Fintype.card_coe (Rsole xD))
    refine Finset.card_bij
      (fun t ht ↦ eR ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, by
        have hsole := (isDDWitnessTest_iff_itemMaxOutcome_le (hir ▸ WithTop.coe_lt_top r)).mp
          (Finset.mem_filter.mp ht).2
        exact (split_soleDefective_iff rfl eD x (hir ▸ WithTop.coe_lt_top r) t).mp
          ⟨hsole.1, hsole.2.1⟩⟩⟩)
      (fun t ht ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rw [isDDWitnessTest_iff_itemMaxOutcome_le (hir ▸ WithTop.coe_lt_top r)] at ht
        intro q hq
        have hjD : (eN.symm q).1 ∉ D := (eN.symm q).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, top_le_iff, D] at hjD
        have hmax_le : itemMaxOutcome x u₀ (eN.symm q).1 ≤ u₀ i := by
          rw [hir, itemMaxOutcome_le_iff]; intro s hs
          by_contra hnot
          have hlt : (r : DefectivityLevel d) < testOutcome xD uD s := by
            rw [← split_testOutcome_eq rfl eD x s]; exact lt_of_not_ge hnot
          exact absurd hs (by simp [hq s hlt])
        simpa [xN, eR] using ht.2.2 (eN.symm q).1 ⟨hjD, hmax_le⟩)
      (fun _ _ _ _ h ↦ by simpa using congrArg Subtype.val (eR.injective h))
      (fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine ⟨(eR.symm s).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (isDDWitnessTest_iff_itemMaxOutcome_le (hir ▸ WithTop.coe_lt_top r)).mpr ?_⟩, by simp⟩
        have ht_sole := (eR.symm s).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rsole] at ht_sole
        have h1 := (split_soleDefective_iff rfl eD x (hir ▸ WithTop.coe_lt_top r)
          (eR.symm s).1).mpr ht_sole
        refine ⟨h1.1, h1.2, fun j ⟨huj, hmax⟩ ↦ ?_⟩
        have hj_not : j ∉ D := by simpa [D, not_lt, top_le_iff] using huj
        let q := eN ⟨j, hj_not⟩
        have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ q, fun t ht ↦ by
          rw [← split_testOutcome_eq rfl eD x t, ← hir] at ht
          by_contra hnot
          have hxtj : x t j = true := by simpa [xN, q] using Bool.eq_true_of_not_eq_false hnot
          exact absurd ((testOutcome_le_itemMaxOutcome hxtj).trans hmax) (not_le_of_gt ht)⟩
        have hs_q := hs q
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs_q hqS
        simpa [xN, q] using hs_q hqS)
  · intro m' pσ S z; dsimp only [W_sub]
    exact Finset.card_bij (fun s _ ↦ pσ s) (fun _ hs ↦ by simpa using hs)
      (fun _ _ _ _ h ↦ pσ.injective h) (fun s hs ↦ ⟨pσ.symm s, by simpa using hs, by simp⟩)
  · intro S hS
    have hq : (bernoulliRowMeasure (N - D.card) p).real
        {v : Fin (N - D.card) → Bool | ∀ q ∈ S, v q = false} = ((unitInterval.symm p) ^ g : ℝ) := by
      rw [bernoulliRowMeasure_real_forall_false S p, hS, unitInterval.coe_symm_eq]
    have hlaw := hasLaw_card_filter_rows (T := m) p _ ((unitInterval.symm p) ^ g) hq
    rw [show {z : TestMatrix m (N - D.card) | W_sub m S z = k} =
        (fun z ↦ W_sub m S z) ⁻¹' {k} from rfl,
      ← map_measureReal_apply Measurable.of_discrete (measurableSet_singleton k), hlaw.map_eq]
  · intro x; rw [soleDefectiveTestCount_def]
    have hsub : (Finset.univ.filter fun t : Fin T ↦
        x t i = true ∧ ∀ j, j ≠ i → u₀ j ≤ u₀ i → x t j = false) =
        Rsole (fun t j ↦ x t (eD.symm j).1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rsole]
      exact split_soleDefective_iff rfl eD x (hir ▸ WithTop.coe_lt_top r) t
    rw [hsub]

/-- Joint zero-witness probability `P(M_{r,s} = m ∧ G_r = g ∧ L_{r,s} = 0)`. -/
theorem bernoulliDesignMeasure_real_ddWitnessCount_eq_zero_and_soleDefective_and_intruding
    {T N d : ℕ} [NeZero d] (u₀ : Fin N → DefectivityLevel d) (p : unitInterval)
    {i : Fin N} {r : Fin d} (hir : u₀ i = (r : DefectivityLevel d)) (m g : ℕ) :
    (bernoulliDesignMeasure T N p).real
        {x | soleDefectiveTestCount x u₀ i = m ∧
          intrudingNondefCount x u₀ (r : DefectivityLevel d) = g ∧
          ddWitnessCount x u₀ i = 0} =
      (1 - (1 - (p : ℝ)) ^ g) ^ m *
        (bernoulliDesignMeasure T N p).real
          {x | soleDefectiveTestCount x u₀ i = m ∧
            intrudingNondefCount x u₀ (r : DefectivityLevel d) = g} := by
  have h := bernoulliDesignMeasure_real_ddWitnessCount_and_soleDefective_and_intruding
    (T := T) u₀ p hir m g 0
  rw [binomial_real_zero, Set.Icc.coe_pow, unitInterval.coe_symm_eq] at h
  rw [show {x : TestMatrix T N | soleDefectiveTestCount x u₀ i = m ∧
      intrudingNondefCount x u₀ (r : DefectivityLevel d) = g ∧ ddWitnessCount x u₀ i = 0} =
      {x | soleDefectiveTestCount x u₀ i = m ∧
        intrudingNondefCount x u₀ (r : DefectivityLevel d) = g} ∩
      (fun x ↦ ddWitnessCount x u₀ i) ⁻¹' {0} from by ext; simp [and_assoc]]
  exact h

/-- Conditional Binomial distribution of `L_{r,s}` given `(M_{r,s} = m, G_r = g)`. -/
theorem hasLaw_ddWitnessCount_cond_soleDefective_and_intruding {T N d : ℕ} [NeZero d]
    (u₀ : Fin N → DefectivityLevel d) (p : unitInterval) {i : Fin N} {r : Fin d}
    (hir : u₀ i = (r : DefectivityLevel d)) (m g : ℕ) (hpos : bernoulliDesignMeasure T N p
      {x | soleDefectiveTestCount x u₀ i = m ∧
        intrudingNondefCount x u₀ (r : DefectivityLevel d) = g} ≠ 0) :
    HasLaw (fun x : TestMatrix T N ↦ ddWitnessCount x u₀ i) Bin(m, (unitInterval.symm p) ^ g)
      (bernoulliDesignMeasure T N p)[| {x | soleDefectiveTestCount x u₀ i = m ∧
        intrudingNondefCount x u₀ (r : DefectivityLevel d) = g}] :=
  hasLaw_cond_of_real_inter_eq _ MeasurableSet.of_discrete hpos Measurable.of_discrete _
    fun k ↦ bernoulliDesignMeasure_real_ddWitnessCount_and_soleDefective_and_intruding
      u₀ p hir m g k

/-! ### Conditional distribution of `H_\ell` -/

/-- Joint probability identity for `(M_\ell = m, G_\ell = g, H_\ell = h)`. -/
theorem bernoulliDesignMeasure_real_testedNondef_and_levelTest_and_intruding {T N d : ℕ}
    [NeZero d] (u₀ : Fin N → DefectivityLevel d) (p : unitInterval) (l : Fin d) (m g h : ℕ) :
    (bernoulliDesignMeasure T N p).real
        ({x | levelTestCount x u₀ l = m ∧
            intrudingNondefCount x u₀ (l : DefectivityLevel d) = g} ∩
          (fun x ↦ testedNondefCount x u₀ (l : DefectivityLevel d)) ⁻¹' {h}) =
      Bin(g, unitInterval.symm ((unitInterval.symm p) ^ m)).real {h} *
        (bernoulliDesignMeasure T N p).real
          {x | levelTestCount x u₀ l = m ∧
            intrudingNondefCount x u₀ (l : DefectivityLevel d) = g} := by
  classical
  let D := Finset.univ.filter fun j : Fin N ↦ u₀ j < ⊤
  let eD := Fintype.equivFinOfCardEq (Fintype.card_coe D)
  let eN := Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl] :
    Fintype.card {j : Fin N // j ∉ D} = N - D.card)
  let uD : Fin D.card → DefectivityLevel d := fun j ↦ u₀ (eD.symm j).1
  let Req : TestMatrix T D.card → Finset (Fin T) := fun xD ↦
    Finset.univ.filter fun t : Fin T ↦ testOutcome xD uD t = (l : DefectivityLevel d)
  let W_sub (m' : ℕ) (S : Finset (Fin (N - D.card))) (z : TestMatrix m' (N - D.card)) : ℕ :=
    (S.filter fun q ↦ ∃ s : Fin m', z s q = true).card
  refine split_subblock_cond p l rfl eD eN (fun xD ↦ (Req xD).card = m) Req
    (fun x ↦ testedNondefCount x u₀ (l : DefectivityLevel d)) W_sub m g h _ ?_ (fun _ h ↦ h)
    ?_ ?_ ?_ (fun x ↦ levelTestCount x u₀ l = m) ?_
  · intro xD; rw [Finset.disjoint_left]; intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Req] at ht1 ht2
    exact absurd (ht2 ▸ ht1) (lt_irrefl _)
  · intro x; dsimp only [W_sub]; rw [split_testedNondefCount l rfl eN x]
    let xD := fun t j ↦ x t (eD.symm j).1
    let xN := fun t j ↦ x t (eN.symm j).1
    let S := Finset.univ.filter fun q ↦
      ∀ t, (l : DefectivityLevel d) < testOutcome xD uD t → xN t q = false
    let eR := Fintype.equivFinOfCardEq (Fintype.card_coe (Req xD))
    congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, split_testOutcome_eq rfl eD x]
    refine and_congr_right fun _ ↦ ⟨fun ⟨t, ht, hxt⟩ ↦ ⟨eR ⟨t, Finset.mem_filter.mpr
        ⟨Finset.mem_univ t, ht⟩⟩,
        by dsimp only [eR]; simpa only [Equiv.symm_apply_apply] using hxt⟩,
      fun ⟨s, hxs⟩ ↦ ⟨(eR.symm s).1, (Finset.mem_filter.mp (eR.symm s).2).2, hxs⟩⟩
  · intro m' pσ S z; dsimp only [W_sub]; congr 1; ext q
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦ ⟨fun ⟨s, hs⟩ ↦ ⟨pσ s, hs⟩,
      fun ⟨s, hs⟩ ↦ ⟨pσ.symm s, by simpa using hs⟩⟩
  · intro S hS
    let eC1 := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let eC2 := Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl] :
      Fintype.card {q : Fin (N - D.card) // q ∉ S} = (N - D.card) - S.card)
    have hmpC := measurePreserving_splitCols_equiv_bernoulliDesignMeasure m S eC1 eC2 p
    let fC : TestMatrix m S.card → ℕ := fun w ↦
      (Finset.univ.filter fun q : Fin S.card ↦ ∃ s : Fin m, w s q = true).card
    have hpreC : {z : TestMatrix m (N - D.card) | W_sub m S z = h} =
        (fun z ↦ ((fun s q ↦ z s (eC1.symm q).1), (fun s q ↦ z s (eC2.symm q).1))) ⁻¹'
          ((fC ⁻¹' {h}) ×ˢ Set.univ) := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_univ, and_true, W_sub, fC]
      have hcard : (S.filter fun q ↦ ∃ s, z s q = true).card =
          (Finset.univ.filter fun q : Fin S.card ↦ ∃ s : Fin m, z s (eC1.symm q).1 = true).card :=
        Finset.card_bij (fun q hq ↦ eC1 ⟨q, (Finset.mem_filter.mp hq).1⟩)
          (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa only [Equiv.symm_apply_apply] using (Finset.mem_filter.mp hq).2⟩)
          (fun _ _ _ _ h' ↦ by simpa using congrArg Subtype.val (eC1.injective h'))
          (fun q hq ↦ ⟨(eC1.symm q).1, Finset.mem_filter.mpr ⟨(eC1.symm q).2,
            (Finset.mem_filter.mp hq).2⟩, by simp⟩)
      rw [hcard]
    rw [hpreC, measureReal_def, hmpC.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
      Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
      ← map_measureReal_apply Measurable.of_discrete (measurableSet_singleton h),
      (hasLaw_card_filter_exists_true_cols (T := m) (N := S.card) p).map_eq, hS]
  · intro x; rw [levelTestCount_def]
    have hsub : (Finset.univ.filter fun t : Fin T ↦
        testOutcome x u₀ t = (l : DefectivityLevel d)) =
        Req (fun t j ↦ x t (eD.symm j).1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Req,
        split_testOutcome_eq rfl eD x t]; rfl
    rw [hsub]

/-- Joint probability `P(M_\ell = m ∧ G_\ell = g ∧ H_\ell = 0)`. -/
theorem bernoulliDesignMeasure_real_testedNondef_eq_zero_and_levelTest_and_intruding {T N d : ℕ}
    [NeZero d] (u₀ : Fin N → DefectivityLevel d) (p : unitInterval) (l : Fin d) (m g : ℕ) :
    (bernoulliDesignMeasure T N p).real
        {x | levelTestCount x u₀ l = m ∧
          intrudingNondefCount x u₀ (l : DefectivityLevel d) = g ∧
          testedNondefCount x u₀ (l : DefectivityLevel d) = 0} =
      (1 - (p : ℝ)) ^ (m * g) *
        (bernoulliDesignMeasure T N p).real
          {x | levelTestCount x u₀ l = m ∧
            intrudingNondefCount x u₀ (l : DefectivityLevel d) = g} := by
  have h := bernoulliDesignMeasure_real_testedNondef_and_levelTest_and_intruding
    (T := T) u₀ p l m g 0
  rw [binomial_real_zero, unitInterval.coe_symm_eq, Set.Icc.coe_pow, unitInterval.coe_symm_eq,
    sub_sub_cancel, ← pow_mul] at h
  rw [show {x : TestMatrix T N | levelTestCount x u₀ l = m ∧
      intrudingNondefCount x u₀ (l : DefectivityLevel d) = g ∧
      testedNondefCount x u₀ (l : DefectivityLevel d) = 0} =
      {x | levelTestCount x u₀ l = m ∧ intrudingNondefCount x u₀ (l : DefectivityLevel d) = g} ∩
      (fun x ↦ testedNondefCount x u₀ (l : DefectivityLevel d)) ⁻¹' {0} from by
    ext; simp [and_assoc]]
  exact h

/-- Conditional Binomial distribution of `H_\ell` given `(M_\ell = m, G_\ell = g)`. -/
theorem hasLaw_testedNondefCount_cond_levelTest_and_intruding {T N d : ℕ} [NeZero d]
    (u₀ : Fin N → DefectivityLevel d) (p : unitInterval) (l : Fin d) (m g : ℕ)
    (hpos : bernoulliDesignMeasure T N p
      {x | levelTestCount x u₀ l = m ∧
        intrudingNondefCount x u₀ (l : DefectivityLevel d) = g} ≠ 0) :
    HasLaw (fun x : TestMatrix T N ↦ testedNondefCount x u₀ (l : DefectivityLevel d))
      Bin(g, unitInterval.symm ((unitInterval.symm p) ^ m))
      (bernoulliDesignMeasure T N p)[| {x | levelTestCount x u₀ l = m ∧
        intrudingNondefCount x u₀ (l : DefectivityLevel d) = g}] :=
  hasLaw_cond_of_real_inter_eq _ MeasurableSet.of_discrete hpos Measurable.of_discrete _
    fun h ↦ bernoulliDesignMeasure_real_testedNondef_and_levelTest_and_intruding u₀ p l m g h

/-! ### Joint non-vacuity benchmark witness -/

/-- Concrete benchmark witness on `d = 2, N = 5, K = ![1, 2], T = 4, p = 1 / 3`. -/
theorem distributions_benchmark_witness :
    let u₀ : Fin 5 → DefectivityLevel 2 :=
      ![(0 : DefectivityLevel 2), (1 : DefectivityLevel 2), (1 : DefectivityLevel 2), ⊤, ⊤]
    let x₀ : TestMatrix 4 5 :=
      ![![true, false, false, true, false], ![false, true, false, false, false],
        ![false, false, true, false, true], ![false, false, false, true, false]]
    let K : Fin 2 → ℕ := ![1, 2]
    let p : unitInterval := ⟨1 / 3, by norm_num⟩
    u₀ ∈ defectiveVectors 2 5 K ∧
      ddWitnessCount x₀ u₀ 0 = 1 ∧ ddWitnessCount x₀ u₀ 1 = 1 ∧
      ddWitnessCount x₀ u₀ 2 = 0 ∧ soleDefectiveTestCount x₀ u₀ 0 = 1 ∧
      soleDefectiveTestCount x₀ u₀ 1 = 1 ∧ soleDefectiveTestCount x₀ u₀ 2 = 1 ∧
      levelTestCount x₀ u₀ 0 = 1 ∧ levelTestCount x₀ u₀ 1 = 2 ∧
      negTestCount x₀ u₀ = 1 ∧ aboveLevelTestCount x₀ u₀ 0 = 3 ∧
      aboveCountSum u₀ 0 (mVectorCounts u₀ x₀) = 3 ∧
      intrudingNondefCount x₀ u₀ 0 = 0 ∧ intrudingNondefCount x₀ u₀ 1 = 1 ∧
      testedNondefCount x₀ u₀ 1 = 1 ∧
      0 < (bernoulliDesignMeasure 4 5 p).real
        {x | mVectorCounts u₀ x = mVectorCounts u₀ x₀} := by
  intro u₀ x₀ K p
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hpos : 0 < (bernoulliDesignMeasure 4 5 p).real {x₀} := by
    rw [bernoulliDesignMeasure_real_singleton]
    norm_num [Fin.prod_univ_four, Fin.prod_univ_five, x₀, p]
  exact hpos.trans_le (measureReal_mono fun _ hx ↦ by simp_all)

end

end Papers.arxiv_2309_07264
