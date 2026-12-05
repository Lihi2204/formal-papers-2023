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

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2309_07264.Algorithms

/-!
# Tropical DD Witness Counts (`arXiv:2309.07264v2`, Section 6.1)

Formalization of the DD witness tests and counts (`L_{r,s}`), exact DD success/failure
equivalences, union bound `\eqref{eq:DDPerrbd2}`, and same-level identical distribution from
Section 6.1 of *Small Error Algorithms for Tropical Group Testing* by Paligadu, Johnson, and
Aldridge (`arXiv:2309.07264v2`, `revised.tex`, lines 715–736).

## Main declarations

- **DD witness tests**: `IsDDWitnessTest`,
  `instDecidableIsDDWitnessTest`, `isDDWitnessTest_def`, `isDDWitnessTest_iff`,
  `testOutcome_eq_of_soleDefective`, `isDDWitnessTest_iff_itemMaxOutcome_le`, `ddWitnessCount`,
  `ddWitnessCount_def`, `isDDWitnessTest_permCols`, `ddWitnessCount_permCols`,
  `ddEstimate_eq_iff_forall_one_le_ddWitnessCount`,
  `ddEstimate_ne_iff_exists_ddWitnessCount_eq_zero`, `decoderErrorProb_ddEstimate_le`,
  `identDistrib_ddWitnessCount`, `identDistrib_ddWitnessCount_prod_intrudingNondefCount`,
  `bernoulliDesignMeasure_real_ddWitnessCount_intrudingNondefCount_eq`.

## Source correspondence

- `revised.tex` lines 716–729: `IsDDWitnessTest`,
  `ddWitnessCount`, `ddEstimate_eq_iff_forall_one_le_ddWitnessCount`,
  `decoderErrorProb_ddEstimate_le`, `identDistrib_ddWitnessCount`.

## Formalization Notes

- **`revised.tex` lines 717–720**: An individual witness
  `IsDDWitnessTest x u i t` omits higher-level defectives `j` (`u j > u i`), so `1 ≤ L_{r,s}` for
  one item in isolation does not force `ddEstimate x (testOutcome x u) i = u i`; the global
  equivalence holds universally (`∀ i, u i < ⊤ → 1 ≤ ddWitnessCount x u i`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2309_07264

@[expose] public section

/-! ### Computable DD witness tests and counts -/

/-- A test `t` is a DD witness for item `i` under `u` if `i` appears in `t`, no other item
`j ≠ i` with `u j ≤ u i` appears in `t`, and no non-defective in `PD(u i)` appears in `t`. -/
def IsDDWitnessTest {T N d : ℕ} [NeZero d] (x : TestMatrix T N) (u : Fin N → DefectivityLevel d)
    (i : Fin N) (t : Fin T) : Prop :=
  x t i = true ∧ (∀ j : Fin N, j ≠ i → u j ≤ u i → x t j = false) ∧
    ∀ j : Fin N, u j = ⊤ → IsPossiblyDefectiveAt x u (u i) j → x t j = false

/-- Decidability of `IsDDWitnessTest`. -/
instance instDecidableIsDDWitnessTest {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) (i : Fin N) (t : Fin T) :
    Decidable (IsDDWitnessTest x u i t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Number of DD witness tests `L_{r,s}` for item `i` under `(x, u)`. -/
def ddWitnessCount {T N d : ℕ} [NeZero d] (x : TestMatrix T N) (u : Fin N → DefectivityLevel d)
    (i : Fin N) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ IsDDWitnessTest x u i t).card

/-! ### Unfolding, permutation, and DD witness characterizations -/

/-- Definitional unfolding of `IsDDWitnessTest`. -/
theorem isDDWitnessTest_def {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) (i : Fin N) (t : Fin T) :
    IsDDWitnessTest x u i t = (x t i = true ∧ (∀ j : Fin N, j ≠ i → u j ≤ u i → x t j = false) ∧
      ∀ j : Fin N, u j = ⊤ → IsPossiblyDefectiveAt x u (u i) j → x t j = false) := rfl

@[simp, grind =] theorem isDDWitnessTest_iff {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) (i : Fin N) (t : Fin T) :
    IsDDWitnessTest x u i t ↔ x t i = true ∧ (∀ j : Fin N, j ≠ i → u j ≤ u i → x t j = false) ∧
      ∀ j : Fin N, u j = ⊤ → IsPossiblyDefectiveAt x u (u i) j → x t j = false := Iff.rfl

/-- If `i ∈ t` and no other `j ≠ i` with `u j ≤ u i` appears in `t`, then `Y_t = u i`. -/
theorem testOutcome_eq_of_soleDefective {T N d : ℕ} [NeZero d] {x : TestMatrix T N}
    {u : Fin N → DefectivityLevel d} {i : Fin N} {t : Fin T}
    (hti : x t i = true) (hsole : ∀ j : Fin N, j ≠ i → u j ≤ u i → x t j = false) :
    testOutcome x u t = u i := by
  refine le_antisymm (testOutcome_le hti) (le_testOutcome_iff.mpr fun j htj ↦ ?_)
  by_cases hji : j = i
  · exact hji ▸ le_rfl
  · by_contra hnot; exact absurd htj (by simp [hsole j hji (lt_of_not_ge hnot).le])

/-- Characterization of `IsDDWitnessTest` in terms of `itemMaxOutcome`. -/
theorem isDDWitnessTest_iff_itemMaxOutcome_le {T N d : ℕ} [NeZero d] {x : TestMatrix T N}
    {u : Fin N → DefectivityLevel d} {i : Fin N} (hui : u i < ⊤) {t : Fin T} :
    IsDDWitnessTest x u i t ↔
      x t i = true ∧ (∀ j : Fin N, j ≠ i → u j ≤ u i → x t j = false) ∧
        (∀ j : Fin N, (u j = ⊤ ∧ itemMaxOutcome x u j ≤ u i) → x t j = false) := by
  rw [isDDWitnessTest_iff]
  refine and_congr_right fun hti ↦ and_congr_right fun hsole ↦ ?_
  have hout : testOutcome x u t = u i := testOutcome_eq_of_soleDefective hti hsole
  refine ⟨fun hpd j ⟨huj, hle⟩ ↦ by_contra fun hnot ↦ ?_, fun hle j huj hpd ↦ hle j ⟨huj, hpd.2.le⟩⟩
  exact absurd hnot (by simp [hpd j huj ⟨hui.ne, le_antisymm hle
    (hout ▸ testOutcome_le_itemMaxOutcome (Bool.eq_true_of_not_eq_false hnot))⟩])

/-- Definitional unfolding of `ddWitnessCount`. -/
theorem ddWitnessCount_def {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) (i : Fin N) :
    ddWitnessCount x u i = (Finset.univ.filter fun t : Fin T ↦ IsDDWitnessTest x u i t).card := rfl

/-- Permutation invariance of `IsDDWitnessTest`. -/
theorem isDDWitnessTest_permCols {T N d : ℕ} [NeZero d] (pσ : Equiv.Perm (Fin N))
    (x : TestMatrix T N) (u : Fin N → DefectivityLevel d) (i : Fin N) (t : Fin T) :
    IsDDWitnessTest (fun s j ↦ x s (pσ j)) (u ∘ pσ) i t ↔ IsDDWitnessTest x u (pσ i) t := by
  simp only [isDDWitnessTest_iff, Function.comp_apply]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine ⟨fun h j hj hle ↦ ?_, fun h j hj hle ↦ h (pσ j) (pσ.injective.ne hj) hle⟩
    simpa using h (pσ.symm j) (fun h' ↦ hj (by simpa using congrArg pσ h')) (by simpa using hle)
  · refine ⟨fun h j huj ⟨hne, hmax⟩ ↦ ?_,
      fun h j huj ⟨hne, hmax⟩ ↦ h (pσ j) huj ⟨hne, by simpa [itemMaxOutcome_permCols] using hmax⟩⟩
    simpa using h (pσ.symm j) (by simpa using huj)
      ⟨hne, by simpa [itemMaxOutcome_permCols] using hmax⟩

@[simp] theorem ddWitnessCount_permCols {T N d : ℕ} [NeZero d] (pσ : Equiv.Perm (Fin N))
    (x : TestMatrix T N) (u : Fin N → DefectivityLevel d) (i : Fin N) :
    ddWitnessCount (fun t j ↦ x t (pσ j)) (u ∘ pσ) i = ddWitnessCount x u (pσ i) := by
  simp only [ddWitnessCount_def, isDDWitnessTest_permCols]

/-- Equivalence between exact Tropical DD recovery and every defective item having at least one
DD witness test. -/
theorem ddEstimate_eq_iff_forall_one_le_ddWitnessCount {T N d : ℕ} [NeZero d]
    (x : TestMatrix T N) (u : Fin N → DefectivityLevel d) :
    ddEstimate x (testOutcome x u) = u ↔ ∀ i : Fin N, u i < ⊤ → 1 ≤ ddWitnessCount x u i := by
  constructor
  · intro heq i hui; rw [ddWitnessCount_def, Finset.one_le_card]
    have hdd_i : ddEstimate x (testOutcome x u) i = u i := congrFun heq i
    have hex : ∃ t : Fin T, IsSolePDInTest x (testOutcome x u) t i := by
      by_contra hnot
      rw [ddEstimate_def] at hdd_i; split_ifs at hdd_i; exact hui.ne hdd_i.symm
    obtain ⟨t, htlt, hti, himax, huniq⟩ := hex
    rw [outcomeMaxBound_testOutcome_eq] at himax
    have hex_i : ∃ t, IsSolePDInTest x (testOutcome x u) t i :=
      ⟨t, htlt, hti, by rwa [outcomeMaxBound_testOutcome_eq], huniq⟩
    have hmu : itemMaxOutcome x u i = u i := by
      rw [ddEstimate_def] at hdd_i; split_ifs at hdd_i
      rwa [outcomeMaxBound_testOutcome_eq] at hdd_i
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hti,
      fun j hji hle ↦ by_contra fun hnot ↦ ?_,
      fun j huj ⟨_, hmaxj⟩ ↦ by_contra fun hnot ↦ ?_⟩⟩
    · have htj : x t j = true := Bool.eq_true_of_not_eq_false hnot
      have hmuj : itemMaxOutcome x u j = u j := by
        have hdd_j := congrFun heq j
        have hjlt : u j < ⊤ := hle.trans_lt hui
        by_cases hexj : ∃ s, IsSolePDInTest x (testOutcome x u) s j
        · rw [ddEstimate_def] at hdd_j; split_ifs at hdd_j
          rwa [outcomeMaxBound_testOutcome_eq] at hdd_j
        · rw [ddEstimate_def] at hdd_j; split_ifs at hdd_j; exact absurd hdd_j.symm hjlt.ne
      have hj_eq : outcomeMaxBound x (testOutcome x u) j = testOutcome x u t := by
        rw [outcomeMaxBound_testOutcome_eq]
        exact le_antisymm (hmuj ▸ hle.trans (hmu ▸ himax.le)) (testOutcome_le_itemMaxOutcome htj)
      exact hji (huniq j htj hj_eq)
    · have htj : x t j = true := Bool.eq_true_of_not_eq_false hnot
      have hj_eq : outcomeMaxBound x (testOutcome x u) j = testOutcome x u t := by
        rw [outcomeMaxBound_testOutcome_eq]; exact hmaxj.trans (hmu.symm.trans himax)
      have hji := huniq j htj hj_eq; subst hji; exact hui.ne huj
  · intro hall
    have hmu : ∀ i : Fin N, u i < ⊤ → itemMaxOutcome x u i = u i := fun i hui ↦ by
      obtain ⟨t, ht⟩ := Finset.one_le_card.mp (hall i hui)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isDDWitnessTest_iff] at ht
      exact le_antisymm (itemMaxOutcome_le x u i)
        ((testOutcome_eq_of_soleDefective ht.1 ht.2.1).symm ▸ testOutcome_le_itemMaxOutcome ht.1)
    funext i
    rcases eq_or_ne (u i) ⊤ with hui | hui
    · rcases ddEstimate_eq_or_eq_top x u i with h | ⟨hlt, _⟩
      · exact h
      · exact absurd (hui ▸ hlt) (lt_irrefl ⊤)
    · have hui_lt : u i < ⊤ := lt_top_iff_ne_top.mpr hui
      obtain ⟨t, ht⟩ := Finset.one_le_card.mp (hall i hui_lt)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isDDWitnessTest_iff] at ht
      have hout : testOutcome x u t = u i := testOutcome_eq_of_soleDefective ht.1 ht.2.1
      have hsole : IsSolePDInTest x (testOutcome x u) t i := by
        refine ⟨hout ▸ hui_lt, ht.1, by rw [outcomeMaxBound_testOutcome_eq, hmu i hui_lt, hout],
          fun j htj hjmax ↦ ?_⟩
        rw [outcomeMaxBound_testOutcome_eq, hout] at hjmax
        rcases eq_or_ne (u j) ⊤ with huj | hjdef
        · exact absurd htj (by simp [ht.2.2 j huj ⟨hui, hjmax⟩])
        · by_contra hji
          have hj_le : u j ≤ u i := (hmu j (lt_top_iff_ne_top.mpr hjdef)).symm.trans_le hjmax.le
          exact absurd htj (by simp [ht.2.1 j hji hj_le])
      rw [ddEstimate_def]; split_ifs with h
      · rw [outcomeMaxBound_testOutcome_eq, hmu i hui_lt]
      · exact absurd ⟨t, hsole⟩ h

/-- Exact Tropical DD failure equivalence via existence of a zero witness count. -/
theorem ddEstimate_ne_iff_exists_ddWitnessCount_eq_zero {T N d : ℕ} [NeZero d]
    (x : TestMatrix T N) (u : Fin N → DefectivityLevel d) :
    ddEstimate x (testOutcome x u) ≠ u ↔
      ∃ r : Fin d, ∃ i : Fin N, u i = (r : DefectivityLevel d) ∧ ddWitnessCount x u i = 0 := by
  rw [ne_eq, ddEstimate_eq_iff_forall_one_le_ddWitnessCount]; push Not
  refine ⟨fun ⟨i, hui, hlt⟩ ↦ ?_,
    fun ⟨r, i, hir, hz⟩ ↦ ⟨i, hir ▸ WithTop.coe_lt_top r, by omega⟩⟩
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hui.ne; exact ⟨r, i, hr.symm, by omega⟩

/-- Union bound on Tropical DD error probability over defectivity levels. -/
theorem decoderErrorProb_ddEstimate_le {d T N : ℕ} [NeZero d] {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) {u₀ : Fin N → DefectivityLevel d}
    (hu₀ : u₀ ∈ defectiveVectors d N K) :
    decoderErrorProb (T := T) hK p ddEstimate ≤ ∑ r : Fin d, (bernoulliDesignMeasure T N p).real
      {x | ∃ i : Fin N, u₀ i = (r : DefectivityLevel d) ∧ ddWitnessCount x u₀ i = 0} := by
  rw [decoderErrorProb_eq_bernoulliDesignMeasure_of_perm hK p ddEstimate
    (fun σ x y ↦ funext fun i ↦ ddEstimate_permCols σ x y i) hu₀]
  have hsub : {x : TestMatrix T N | ddEstimate x (testOutcome x u₀) ≠ u₀} =
      ⋃ r : Fin d, {x : TestMatrix T N |
        ∃ i : Fin N, u₀ i = (r : DefectivityLevel d) ∧ ddWitnessCount x u₀ i = 0} := by
    ext x; simp [ddEstimate_ne_iff_exists_ddWitnessCount_eq_zero]
  rw [hsub]; exact measureReal_iUnion_fintype_le _

/-- Identical distribution of `(ddWitnessCount x u₀ i, intrudingNondefCount x u₀ r)` across items
sharing the same defectivity level in `u₀`. -/
theorem identDistrib_ddWitnessCount_prod_intrudingNondefCount {T N d : ℕ} [NeZero d]
    (p : unitInterval) {u₀ : Fin N → DefectivityLevel d} {i₁ i₂ : Fin N} (heq : u₀ i₁ = u₀ i₂)
    (r : DefectivityLevel d) :
    IdentDistrib (fun x : TestMatrix T N ↦ (ddWitnessCount x u₀ i₁, intrudingNondefCount x u₀ r))
      (fun x : TestMatrix T N ↦ (ddWitnessCount x u₀ i₂, intrudingNondefCount x u₀ r))
      (bernoulliDesignMeasure T N p) (bernoulliDesignMeasure T N p) := by
  let pσ := Equiv.swap i₁ i₂
  have huσ : u₀ ∘ pσ = u₀ := funext fun j ↦ by
    dsimp [pσ]; by_cases hj1 : j = i₁
    · subst hj1; simp [heq]
    · by_cases hj2 : j = i₂
      · subst hj2; simp [heq]
      · simp [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
  have hmp := measurePreserving_permCols_bernoulliDesignMeasure T p pσ
  refine ⟨Measurable.of_discrete.aemeasurable, Measurable.of_discrete.aemeasurable, ?_⟩
  conv_rhs => rw [← hmp.map_eq, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1; funext x
  have hd : ddWitnessCount (fun t j ↦ x t (pσ j)) u₀ i₂ = ddWitnessCount x u₀ i₁ := by
    have h := ddWitnessCount_permCols pσ x u₀ i₂; rw [huσ] at h; simpa [pσ] using h
  have hg : intrudingNondefCount (fun t j ↦ x t (pσ j)) u₀ r = intrudingNondefCount x u₀ r := by
    have h := intrudingNondefCount_permCols pσ x u₀ r; rwa [huσ] at h
  exact Prod.ext hd.symm hg.symm

/-- Identical distribution of `ddWitnessCount` across items sharing the same defectivity level. -/
theorem identDistrib_ddWitnessCount {T N d : ℕ} [NeZero d] (p : unitInterval)
    {u₀ : Fin N → DefectivityLevel d} {i₁ i₂ : Fin N} (heq : u₀ i₁ = u₀ i₂) :
    IdentDistrib (fun x : TestMatrix T N ↦ ddWitnessCount x u₀ i₁)
      (fun x : TestMatrix T N ↦ ddWitnessCount x u₀ i₂)
      (bernoulliDesignMeasure T N p) (bernoulliDesignMeasure T N p) :=
  (identDistrib_ddWitnessCount_prod_intrudingNondefCount p heq ⊤).comp measurable_fst

/-- Joint `(ddWitnessCount, intrudingNondefCount)` equality for same-level items. -/
theorem bernoulliDesignMeasure_real_ddWitnessCount_intrudingNondefCount_eq {T N d : ℕ} [NeZero d]
    (p : unitInterval) {u₀ : Fin N → DefectivityLevel d} {i₁ i₂ : Fin N} (heq : u₀ i₁ = u₀ i₂)
    (r : DefectivityLevel d) (S : Set (ℕ × ℕ)) :
    (bernoulliDesignMeasure T N p).real
        {x | (ddWitnessCount x u₀ i₁, intrudingNondefCount x u₀ r) ∈ S} =
      (bernoulliDesignMeasure T N p).real
        {x | (ddWitnessCount x u₀ i₂, intrudingNondefCount x u₀ r) ∈ S} := by
  simp only [measureReal_def]
  exact congrArg ENNReal.toReal ((identDistrib_ddWitnessCount_prod_intrudingNondefCount
    (T := T) p heq r).measure_mem_eq MeasurableSet.of_discrete)

end

end Papers.arxiv_2309_07264
