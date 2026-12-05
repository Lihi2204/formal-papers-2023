module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Q. M. Danish Lohani, Ashutosh Tiwari, Mohd
   Shoaib Khan, "Spatial Metric Space for Pattern Recognition Problems", arXiv:2312.12020,
   https://arxiv.org/abs/2312.12020. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_12020/README.md.
-/

public import Papers.arxiv_2312_12020.Similarity

/-!
# Axiomatic AIFS Classification of Spatial Distances and Similarities (`arXiv:2312.12020`)

This module formalizes the exact `k = 1` vs `k ≥ 2` classification of the spatial distances and
similarity measures from Section 3.2 of Q. M. Danish Lohani, Ashutosh Tiwari, and Mohd Shoaib Khan,
*Spatial Metric Space for Pattern Recognition Problems* (`arXiv:2312.12020`, CC0 1.0) against the
canonical predicates `IntuitionisticFuzzy.IsAIFSDistance`, `IntuitionisticFuzzy.IsAIFSSimilarity`,
and `IntuitionisticFuzzy.IsBoundedMetric`:

1. **`k = 1` axiomatic satisfaction**: all three branches (`spatialDist1`–`3`, `spatialSimMD`/`NMD`/
   `ED`) and the rescaled branches (`normSpatialDist1`–`2`, `normSpatialSimMD`/`NMD`) satisfy
   `IsAIFSDistance` / `IsAIFSSimilarity` on `AIFS (Fin 1)`.
2. **Bounded-metric classification**: `spatialDist3` and the `[0, 1]`-rescaled
   `normSpatialDist1`–`2` satisfy `IsBoundedMetric` for every `k : ℕ`, whereas `spatialDist1` and
   `spatialDist2` satisfy `IsBoundedMetric` at `k = 1` and fail `[0, 1]`-boundedness for every
   `k ≥ 2`.
3. **`k ≥ 2` inclusion-monotonicity counterexamples**: for every `k ≥ 2`, `spatialDist1`–`3`,
   `spatialSimMD`/`NMD`/`ED`, `normSpatialDist1`–`2`, and `normSpatialSimMD`/`NMD` all fail the
   Atanassov inclusion monotonicity/antitonicity axioms (`IsAIFSDistance` / `IsAIFSSimilarity`) on
   explicit chains in `AIFS (Fin k)`.

## Main declarations

All declarations live in `Papers.arxiv_2312_12020`:
- `isAIFSSimilarity_spatialSimMD_of_k_eq_one` / `NMD` / `ED`,
  `isAIFSDistance_spatialDist1_of_k_eq_one` / `2` / `3`,
  `isAIFSDistance_normSpatialDist1_of_k_eq_one` / `2`,
  `isAIFSSimilarity_normSpatialSimMD_of_k_eq_one` / `NMD`.
- `isBoundedMetric_spatialDist3`, `isBoundedMetric_normSpatialDist1`,
  `isBoundedMetric_normSpatialDist2`, `isBoundedMetric_spatialDist1_of_k_eq_one`,
  `isBoundedMetric_spatialDist2_of_k_eq_one`, `not_isBoundedMetric_spatialDist1_of_two_le`,
  `not_isBoundedMetric_spatialDist2_of_two_le`.
- `not_isAIFSSimilarity_spatialSimMD_of_two_le` / `NMD` / `ED`,
  `not_isAIFSSimilarity_normSpatialSimMD_of_two_le` / `NMD`,
  `not_isAIFSDistance_spatialDist1_of_two_le` / `2` / `3`,
  `not_isAIFSDistance_normSpatialDist1_of_two_le` / `2`.

## Source correspondence

All citations refer to Section 3.2 of `main.tex`
(`arXiv:2312.12020`), under `Papers.arxiv_2312_12020`:
- Theorem 3.3 item 4 (`\label{3.3}`, lines 608–613, 675–676) and SSM axioms (lines 1004–1040):
  exact separation between `IsBoundedMetric` (valid for `D₃` and `normSpatialDist1`–`2` across all
  `k : ℕ`, and for `D₁, D₂` at `k = 1`) and `IsAIFSDistance` / `IsAIFSSimilarity` (valid at
  `k = 1`, false for every `k ≥ 2`).

## Formalization Notes

1. **Theorem 3.3 item 4 (`\label{3.3}`, lines 608–613, 675–676) and SSM (lines 1004–1040)**:
   Theorem 3.3 states the Dengfeng–Chuntian inclusion monotonicity axiom
   `A ≤ B ≤ C → D(A, B) ≤ D(A, C)` while proving the triangle inequality instead. At `k = 1`, all
   three branches and their rescaled variants satisfy both `IsBoundedMetric` and `IsAIFSDistance` /
   `IsAIFSSimilarity`. For every `k ≥ 2`, `D₃` and `[0, 1]`-rescaled `normSpatialDist1`–`2` remain
   `IsBoundedMetric`, whereas `D₁, D₂` exceed `1` (`not_isBoundedMetric_spatialDist1_of_two_le`,
   `not_isBoundedMetric_spatialDist2_of_two_le`) and inclusion monotonicity/antitonicity fails for
   all branches (including `normSpatialSimMD`/`NMD`).
-/

@[expose] public section

namespace Papers.arxiv_2312_12020

private lemma abs_sub_le_of_chain {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    |a - b| ≤ |a - c| ∧ |b - c| ≤ |a - c| :=
  ⟨by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith,
   by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith⟩

private lemma ofAIFSFin_eq_iff {k : ℕ} {A B : IntuitionisticFuzzy.AIFS (Fin k)} :
    AIFSFinSeq.ofAIFSFin A = AIFSFinSeq.ofAIFSFin B ↔ A = B :=
  ⟨fun h ↦ by simpa using congr_arg AIFSFinSeq.toAIFSFin h, fun h ↦ congr_arg _ h⟩

/-! ### 1. Exact `k = 1` Satisfaction of AIFS Axioms -/

section BaseCaseOne

/-- At `k = 1`, `spatialSimMD 1` satisfies the Hung–Yang axioms `IsAIFSSimilarity` on
`AIFS (Fin 1)`. -/
theorem isAIFSSimilarity_spatialSimMD_of_k_eq_one :
    IntuitionisticFuzzy.IsAIFSSimilarity
      (fun A B : IntuitionisticFuzzy.AIFS (Fin 1) ↦
        spatialSimMD 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := by
  rw [IntuitionisticFuzzy.isAIFSSimilarity_iff]
  refine ⟨fun A B ↦ ⟨spatialSimMD_nonneg_of_k_eq_one _ _, spatialSimMD_le_one 1 _ _⟩,
    fun A B ↦ (spatialSimMD_aifs_eq_one_iff _ _).trans ofAIFSFin_eq_iff,
    fun A B ↦ spatialSimMD_symm 1 _ _, fun A B C hAB hBC ↦ ?_⟩
  simp only [spatialSimMD_def, spatialDist1_of_pos Nat.one_pos, Finset.range_one,
    Finset.sum_singleton, novelDivDiff_zero_idx, AIFSFinSeq.ofAIFSFin_apply_of_lt _ Nat.one_pos,
    sub_zero]
  have hm1 : A.mem 0 ≤ B.mem 0 := (hAB 0).1
  have hm2 : B.mem 0 ≤ C.mem 0 := (hBC 0).1
  have hn1 : B.nonMem 0 ≤ A.nonMem 0 := (hAB 0).2
  have hn2 : C.nonMem 0 ≤ B.nonMem 0 := (hBC 0).2
  obtain ⟨h1, h2⟩ := abs_sub_le_of_chain hm1 hm2
  obtain ⟨h3, h4⟩ := abs_sub_le_of_chain
    (a := A.mem 0 - A.nonMem 0) (b := B.mem 0 - B.nonMem 0) (c := C.mem 0 - C.nonMem 0)
    (by linarith) (by linarith)
  norm_num; constructor <;> linarith

/-- At `k = 1`, `spatialSimNMD 1` satisfies the Hung–Yang axioms `IsAIFSSimilarity` on
`AIFS (Fin 1)`. -/
theorem isAIFSSimilarity_spatialSimNMD_of_k_eq_one :
    IntuitionisticFuzzy.IsAIFSSimilarity
      (fun A B : IntuitionisticFuzzy.AIFS (Fin 1) ↦
        spatialSimNMD 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := by
  rw [IntuitionisticFuzzy.isAIFSSimilarity_iff]
  refine ⟨fun A B ↦ ⟨spatialSimNMD_nonneg_of_k_eq_one _ _, spatialSimNMD_le_one 1 _ _⟩,
    fun A B ↦ (spatialSimNMD_aifs_eq_one_iff _ _).trans ofAIFSFin_eq_iff,
    fun A B ↦ spatialSimNMD_symm 1 _ _, fun A B C hAB hBC ↦ ?_⟩
  simp only [spatialSimNMD_def, spatialDist2_of_pos Nat.one_pos, Finset.range_one,
    Finset.sum_singleton, novelDivDiff_zero_idx, AIFSFinSeq.ofAIFSFin_apply_of_lt _ Nat.one_pos,
    zero_sub]
  have hm1 : A.mem 0 ≤ B.mem 0 := (hAB 0).1
  have hm2 : B.mem 0 ≤ C.mem 0 := (hBC 0).1
  have hn1 : B.nonMem 0 ≤ A.nonMem 0 := (hAB 0).2
  have hn2 : C.nonMem 0 ≤ B.nonMem 0 := (hBC 0).2
  obtain ⟨h1, h2⟩ := abs_sub_le_of_chain (a := -A.nonMem 0) (b := -B.nonMem 0) (c := -C.nonMem 0)
    (by linarith) (by linarith)
  obtain ⟨h3, h4⟩ := abs_sub_le_of_chain
    (a := A.mem 0 - A.nonMem 0) (b := B.mem 0 - B.nonMem 0) (c := C.mem 0 - C.nonMem 0)
    (by linarith) (by linarith)
  simp only [sub_neg_eq_add] at h1 h2
  norm_num; constructor <;> linarith

/-- At `k = 1`, `spatialSimED 1` satisfies the Hung–Yang axioms `IsAIFSSimilarity` on
`AIFS (Fin 1)`. -/
theorem isAIFSSimilarity_spatialSimED_of_k_eq_one :
    IntuitionisticFuzzy.IsAIFSSimilarity
      (fun A B : IntuitionisticFuzzy.AIFS (Fin 1) ↦
        spatialSimED 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := by
  rw [IntuitionisticFuzzy.isAIFSSimilarity_iff]
  refine ⟨fun A B ↦ ⟨spatialSimED_nonneg 1 _ _, spatialSimED_le_one 1 _ _⟩,
    fun A B ↦ (spatialSimED_aifs_eq_one_iff _ _).trans ofAIFSFin_eq_iff,
    fun A B ↦ spatialSimED_symm 1 _ _, fun A B C hAB hBC ↦ ?_⟩
  simp only [spatialSimED_def, spatialDist3_of_pos Nat.one_pos, Finset.range_one,
    Finset.sum_singleton, novelDivDiff_zero_idx, AIFSFinSeq.ofAIFSFin_apply_of_lt _ Nat.one_pos,
    sub_zero, zero_sub]
  have hm1 : A.mem 0 ≤ B.mem 0 := (hAB 0).1
  have hm2 : B.mem 0 ≤ C.mem 0 := (hBC 0).1
  have hn1 : B.nonMem 0 ≤ A.nonMem 0 := (hAB 0).2
  have hn2 : C.nonMem 0 ≤ B.nonMem 0 := (hBC 0).2
  obtain ⟨h1, h2⟩ := abs_sub_le_of_chain hm1 hm2
  obtain ⟨h3, h4⟩ := abs_sub_le_of_chain (a := -A.nonMem 0) (b := -B.nonMem 0) (c := -C.nonMem 0)
    (by linarith) (by linarith)
  simp only [sub_neg_eq_add] at h3 h4
  norm_num; constructor <;> linarith

/-- At `k = 1`, `spatialDist1 1` satisfies the Dengfeng–Chuntian axioms `IsAIFSDistance` on
`AIFS (Fin 1)`. -/
theorem isAIFSDistance_spatialDist1_of_k_eq_one :
    IntuitionisticFuzzy.IsAIFSDistance
      (fun A B : IntuitionisticFuzzy.AIFS (Fin 1) ↦
        spatialDist1 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := by
  have h : (fun A B : IntuitionisticFuzzy.AIFS (Fin 1) ↦
        spatialDist1 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) =
      fun A B ↦ 1 - spatialSimMD 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B) := by
    funext A B; rw [spatialSimMD_def]; ring
  rw [h]; exact IntuitionisticFuzzy.isAIFSDistance_one_sub_iff.mpr
    isAIFSSimilarity_spatialSimMD_of_k_eq_one

/-- At `k = 1`, `spatialDist2 1` satisfies the Dengfeng–Chuntian axioms `IsAIFSDistance` on
`AIFS (Fin 1)`. -/
theorem isAIFSDistance_spatialDist2_of_k_eq_one :
    IntuitionisticFuzzy.IsAIFSDistance
      (fun A B : IntuitionisticFuzzy.AIFS (Fin 1) ↦
        spatialDist2 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := by
  have h : (fun A B : IntuitionisticFuzzy.AIFS (Fin 1) ↦
        spatialDist2 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) =
      fun A B ↦ 1 - spatialSimNMD 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B) := by
    funext A B; rw [spatialSimNMD_def]; ring
  rw [h]; exact IntuitionisticFuzzy.isAIFSDistance_one_sub_iff.mpr
    isAIFSSimilarity_spatialSimNMD_of_k_eq_one

/-- At `k = 1`, `spatialDist3 1` satisfies the Dengfeng–Chuntian axioms `IsAIFSDistance` on
`AIFS (Fin 1)`. -/
theorem isAIFSDistance_spatialDist3_of_k_eq_one :
    IntuitionisticFuzzy.IsAIFSDistance
      (fun A B : IntuitionisticFuzzy.AIFS (Fin 1) ↦
        spatialDist3 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := by
  have h : (fun A B : IntuitionisticFuzzy.AIFS (Fin 1) ↦
        spatialDist3 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) =
      fun A B ↦ 1 - spatialSimED 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B) := by
    funext A B; rw [spatialSimED_def]; ring
  rw [h]; exact IntuitionisticFuzzy.isAIFSDistance_one_sub_iff.mpr
    isAIFSSimilarity_spatialSimED_of_k_eq_one

/-- At `k = 1`, `normSpatialDist1 1` satisfies `IsAIFSDistance` on `AIFS (Fin 1)`. -/
theorem isAIFSDistance_normSpatialDist1_of_k_eq_one :
    IntuitionisticFuzzy.IsAIFSDistance
      (fun A B : IntuitionisticFuzzy.AIFS (Fin 1) ↦
        normSpatialDist1 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := by
  rw [IntuitionisticFuzzy.isAIFSDistance_iff]
  refine ⟨fun A B ↦ ⟨normSpatialDist1_nonneg 1 _ _, normSpatialDist1_le_one 1 _ _⟩,
    fun A B ↦ (normSpatialDist1_aifs_eq_zero_iff _ _).trans ofAIFSFin_eq_iff,
    fun A B ↦ normSpatialDist1_symm 1 _ _, fun A B C hAB hBC ↦ ?_⟩
  simp only [normSpatialDist1_def, Nat.one_ne_zero, ↓reduceIte]
  have h1 := isAIFSDistance_spatialDist1_of_k_eq_one.mono_left hAB hBC
  have h2 := isAIFSDistance_spatialDist1_of_k_eq_one.mono_right hAB hBC
  norm_num at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩

/-- At `k = 1`, `normSpatialDist2 1` satisfies `IsAIFSDistance` on `AIFS (Fin 1)`. -/
theorem isAIFSDistance_normSpatialDist2_of_k_eq_one :
    IntuitionisticFuzzy.IsAIFSDistance
      (fun A B : IntuitionisticFuzzy.AIFS (Fin 1) ↦
        normSpatialDist2 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := by
  rw [IntuitionisticFuzzy.isAIFSDistance_iff]
  refine ⟨fun A B ↦ ⟨normSpatialDist2_nonneg 1 _ _, normSpatialDist2_le_one 1 _ _⟩,
    fun A B ↦ (normSpatialDist2_aifs_eq_zero_iff _ _).trans ofAIFSFin_eq_iff,
    fun A B ↦ normSpatialDist2_symm 1 _ _, fun A B C hAB hBC ↦ ?_⟩
  simp only [normSpatialDist2_def, Nat.one_ne_zero, ↓reduceIte]
  have h1 := isAIFSDistance_spatialDist2_of_k_eq_one.mono_left hAB hBC
  have h2 := isAIFSDistance_spatialDist2_of_k_eq_one.mono_right hAB hBC
  norm_num at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩

/-- At `k = 1`, `normSpatialSimMD 1` satisfies `IsAIFSSimilarity` on `AIFS (Fin 1)`. -/
theorem isAIFSSimilarity_normSpatialSimMD_of_k_eq_one :
    IntuitionisticFuzzy.IsAIFSSimilarity
      (fun A B : IntuitionisticFuzzy.AIFS (Fin 1) ↦
        normSpatialSimMD 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := by
  simpa only [normSpatialSimMD_def] using
    IntuitionisticFuzzy.isAIFSSimilarity_one_sub_iff.mpr
      isAIFSDistance_normSpatialDist1_of_k_eq_one

/-- At `k = 1`, `normSpatialSimNMD 1` satisfies `IsAIFSSimilarity` on `AIFS (Fin 1)`. -/
theorem isAIFSSimilarity_normSpatialSimNMD_of_k_eq_one :
    IntuitionisticFuzzy.IsAIFSSimilarity
      (fun A B : IntuitionisticFuzzy.AIFS (Fin 1) ↦
        normSpatialSimNMD 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := by
  simpa only [normSpatialSimNMD_def] using
    IntuitionisticFuzzy.isAIFSSimilarity_one_sub_iff.mpr
      isAIFSDistance_normSpatialDist2_of_k_eq_one

end BaseCaseOne

/-! ### 2. Bounded-Metric Classification Across All `k` -/

section BoundedMetrics

/-- `spatialDist3 k` is a `[0, 1]`-bounded metric (`IsBoundedMetric`) on `AIFS (Fin k)` for every
`k : ℕ`. -/
theorem isBoundedMetric_spatialDist3 (k : ℕ) :
    IntuitionisticFuzzy.IsBoundedMetric
      (fun A B : IntuitionisticFuzzy.AIFS (Fin k) ↦
        spatialDist3 k (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) :=
  ⟨fun _ _ ↦ ⟨spatialDist3_nonneg k _ _, spatialDist3_le_one k _ _⟩,
   fun _ _ ↦ (spatialDist3_aifs_eq_zero_iff _ _).trans ofAIFSFin_eq_iff,
   fun _ _ ↦ spatialDist3_symm k _ _,
   fun _ _ _ ↦ spatialDist3_triangle k _ _ _⟩

/-- `[0, 1]`-rescaled `normSpatialDist1 k` is a `[0, 1]`-bounded metric on `AIFS (Fin k)` for
every `k : ℕ`. -/
theorem isBoundedMetric_normSpatialDist1 (k : ℕ) :
    IntuitionisticFuzzy.IsBoundedMetric
      (fun A B : IntuitionisticFuzzy.AIFS (Fin k) ↦
        normSpatialDist1 k (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) :=
  ⟨fun _ _ ↦ ⟨normSpatialDist1_nonneg k _ _, normSpatialDist1_le_one k _ _⟩,
   fun _ _ ↦ (normSpatialDist1_aifs_eq_zero_iff _ _).trans ofAIFSFin_eq_iff,
   fun _ _ ↦ normSpatialDist1_symm k _ _,
   fun _ _ _ ↦ normSpatialDist1_triangle k _ _ _⟩

/-- `[0, 1]`-rescaled `normSpatialDist2 k` is a `[0, 1]`-bounded metric on `AIFS (Fin k)` for
every `k : ℕ`. -/
theorem isBoundedMetric_normSpatialDist2 (k : ℕ) :
    IntuitionisticFuzzy.IsBoundedMetric
      (fun A B : IntuitionisticFuzzy.AIFS (Fin k) ↦
        normSpatialDist2 k (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) :=
  ⟨fun _ _ ↦ ⟨normSpatialDist2_nonneg k _ _, normSpatialDist2_le_one k _ _⟩,
   fun _ _ ↦ (normSpatialDist2_aifs_eq_zero_iff _ _).trans ofAIFSFin_eq_iff,
   fun _ _ ↦ normSpatialDist2_symm k _ _,
   fun _ _ _ ↦ normSpatialDist2_triangle k _ _ _⟩

/-- At `k = 1`, `spatialDist1 1` satisfies `IsBoundedMetric` on `AIFS (Fin 1)`. -/
theorem isBoundedMetric_spatialDist1_of_k_eq_one :
    IntuitionisticFuzzy.IsBoundedMetric
      (fun A B : IntuitionisticFuzzy.AIFS (Fin 1) ↦
        spatialDist1 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) :=
  ⟨fun _ _ ↦ ⟨spatialDist1_nonneg 1 _ _, spatialDist1_le_one_of_k_eq_one _ _⟩,
   fun _ _ ↦ (spatialDist1_aifs_eq_zero_iff _ _).trans ofAIFSFin_eq_iff,
   fun _ _ ↦ spatialDist1_symm 1 _ _,
   fun _ _ _ ↦ spatialDist1_triangle 1 _ _ _⟩

/-- At `k = 1`, `spatialDist2 1` satisfies `IsBoundedMetric` on `AIFS (Fin 1)`. -/
theorem isBoundedMetric_spatialDist2_of_k_eq_one :
    IntuitionisticFuzzy.IsBoundedMetric
      (fun A B : IntuitionisticFuzzy.AIFS (Fin 1) ↦
        spatialDist2 1 (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) :=
  ⟨fun _ _ ↦ ⟨spatialDist2_nonneg 1 _ _, spatialDist2_le_one_of_k_eq_one _ _⟩,
   fun _ _ ↦ (spatialDist2_aifs_eq_zero_iff _ _).trans ofAIFSFin_eq_iff,
   fun _ _ ↦ spatialDist2_symm 1 _ _,
   fun _ _ _ ↦ spatialDist2_triangle 1 _ _ _⟩

/-- For every `k ≥ 2`, `spatialDist1 k` fails `IsBoundedMetric` on `AIFS (Fin k)` because it exceeds
`1`. -/
theorem not_isBoundedMetric_spatialDist1_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ IntuitionisticFuzzy.IsBoundedMetric
      (fun A B : IntuitionisticFuzzy.AIFS (Fin k) ↦
        spatialDist1 k (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := fun h ↦ by
  obtain ⟨y, x, hlt⟩ := exists_spatialDist1_gt_one hk
  have h1 := h.le_one y.toAIFSFin x.toAIFSFin
  simp only [AIFSFinSeq.ofAIFSFin_toAIFSFin] at h1
  linarith

/-- For every `k ≥ 2`, `spatialDist2 k` fails `IsBoundedMetric` on `AIFS (Fin k)` because it exceeds
`1`. -/
theorem not_isBoundedMetric_spatialDist2_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ IntuitionisticFuzzy.IsBoundedMetric
      (fun A B : IntuitionisticFuzzy.AIFS (Fin k) ↦
        spatialDist2 k (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := fun h ↦ by
  obtain ⟨y, x, hlt⟩ := exists_spatialDist2_gt_one hk
  have h1 := h.le_one y.toAIFSFin x.toAIFSFin
  simp only [AIFSFinSeq.ofAIFSFin_toAIFSFin] at h1
  linarith

end BoundedMetrics

/-! ### 3. Failure of AIFS Inclusion Monotonicity for `k ≥ 2` -/

section CounterexamplesTwoLe

private def chainA (k : ℕ) : IntuitionisticFuzzy.AIFS (Fin k) where
  mem _ := 0
  nonMem _ := 0
  mem_nonneg _ := le_rfl
  nonMem_nonneg _ := le_rfl
  mem_add_nonMem_le_one _ := by norm_num

private def chainB (k : ℕ) : IntuitionisticFuzzy.AIFS (Fin k) where
  mem i := if i.1 = 0 then 1 else 0
  nonMem _ := 0
  mem_nonneg _ := by split_ifs <;> norm_num
  nonMem_nonneg _ := le_rfl
  mem_add_nonMem_le_one _ := by split_ifs <;> norm_num

private def chainC (k : ℕ) : IntuitionisticFuzzy.AIFS (Fin k) where
  mem _ := 1
  nonMem _ := 0
  mem_nonneg _ := zero_le_one
  nonMem_nonneg _ := le_rfl
  mem_add_nonMem_le_one _ := by norm_num

private lemma chainA_le_chainB (k : ℕ) : chainA k ≤ chainB k := fun _ ↦
  ⟨by dsimp only [chainA, chainB]; split_ifs <;> norm_num, le_rfl⟩

private lemma chainB_le_chainC (k : ℕ) : chainB k ≤ chainC k := fun _ ↦
  ⟨by dsimp only [chainB, chainC]; split_ifs <;> norm_num, le_rfl⟩

private lemma sum_diff_chainAB {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Finset.range k,
      |novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainA k) i).1, 0)) j -
        novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainB k) i).1, 0)) j| = 2 := by
  have hk_eq : k = (k - 2) + 2 := by omega
  rw [hk_eq, Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : ∑ x ∈ Finset.range (k - 2),
      |novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainA ((k - 2) + 2)) i).1, 0)) (x + 2) -
        novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainB ((k - 2) + 2)) i).1, 0)) (x + 2)| =
      0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [Finset.mem_range] at hx
      have hx2 : x + 2 < (k - 2) + 2 := by omega
      have hx1 : x + 1 < (k - 2) + 2 := by omega
      simp only [novelDivDiff_succ_idx, AIFSFinSeq.ofAIFSFin_apply_of_lt _ hx2,
        AIFSFinSeq.ofAIFSFin_apply_of_lt _ hx1, chainA, chainB]
      norm_num
  rw [hrest, zero_add]
  have h0 : 0 < (k - 2) + 2 := by omega
  have h1 : 1 < (k - 2) + 2 := by omega
  simp only [novelDivDiff_zero_idx, novelDivDiff_succ_idx,
    AIFSFinSeq.ofAIFSFin_apply_of_lt _ h0, AIFSFinSeq.ofAIFSFin_apply_of_lt _ h1, chainA, chainB]
  norm_num

private lemma sum_diff_chainAC {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Finset.range k,
      |novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainA k) i).1, 0)) j -
        novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainC k) i).1, 0)) j| = 1 := by
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [hk_eq, Finset.sum_range_succ']
  have hrest : ∑ x ∈ Finset.range (k - 1),
      |novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainA ((k - 1) + 1)) i).1, 0)) (x + 1) -
        novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainC ((k - 1) + 1)) i).1, 0)) (x + 1)| =
      0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [Finset.mem_range] at hx
      have hx1 : x + 1 < (k - 1) + 1 := by omega
      have hx0 : x < (k - 1) + 1 := by omega
      simp only [novelDivDiff_succ_idx, AIFSFinSeq.ofAIFSFin_apply_of_lt _ hx1,
        AIFSFinSeq.ofAIFSFin_apply_of_lt _ hx0, chainA, chainC]
      norm_num
  rw [hrest, zero_add]
  have h0 : 0 < (k - 1) + 1 := by omega
  simp only [novelDivDiff_zero_idx, AIFSFinSeq.ofAIFSFin_apply_of_lt _ h0, chainA, chainC]
  norm_num

private lemma ofAIFSFin_snd_zero {k : ℕ} (X : IntuitionisticFuzzy.AIFS (Fin k))
    (hX : ∀ i, X.nonMem i = 0) :
    (AIFSFinSeq.ofAIFSFin X : PairSeq) = fun i ↦ ((AIFSFinSeq.ofAIFSFin X i).1, 0) := by
  funext i
  by_cases hi : i < k
  · simp [hi, hX]
  · rw [AIFSFinSeq.ofAIFSFin_apply_of_le _ (not_lt.mp hi)]; rfl

private lemma ofAIFSFin_zero_snd_eq_zero {k : ℕ} (X : IntuitionisticFuzzy.AIFS (Fin k))
    (hX : ∀ i, X.nonMem i = 0) :
    (fun i ↦ ((0 : ℝ), (AIFSFinSeq.ofAIFSFin X i).2)) = 0 := by
  funext i
  by_cases hi : i < k
  · simp [hi, hX]
  · rw [AIFSFinSeq.ofAIFSFin_apply_of_le _ (not_lt.mp hi)]; rfl

private lemma spatialDist1_chain_lt {k : ℕ} (hk : 2 ≤ k) :
    spatialDist1 k (AIFSFinSeq.ofAIFSFin (chainA k)) (AIFSFinSeq.ofAIFSFin (chainC k)) <
      spatialDist1 k (AIFSFinSeq.ofAIFSFin (chainA k)) (AIFSFinSeq.ofAIFSFin (chainB k)) := by
  have hpos : 0 < k := by omega
  have h0A := ofAIFSFin_snd_zero (chainA k) (fun _ ↦ rfl)
  have h0B := ofAIFSFin_snd_zero (chainB k) (fun _ ↦ rfl)
  have h0C := ofAIFSFin_snd_zero (chainC k) (fun _ ↦ rfl)
  rw [spatialDist1_of_pos hpos, spatialDist1_of_pos hpos]
  have hL : ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainA k) i).1, 0)) j -
          novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainC k) i).1, 0)) j| +
        |novelDivDiff (AIFSFinSeq.ofAIFSFin (chainA k)) j -
          novelDivDiff (AIFSFinSeq.ofAIFSFin (chainC k)) j|) = 2 := by
    have hcongr : ∀ j ∈ Finset.range k,
        |novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainA k) i).1, 0)) j -
            novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainC k) i).1, 0)) j| +
          |novelDivDiff (AIFSFinSeq.ofAIFSFin (chainA k)) j -
            novelDivDiff (AIFSFinSeq.ofAIFSFin (chainC k)) j| =
        2 * |novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainA k) i).1, 0)) j -
            novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainC k) i).1, 0)) j| := fun j _ ↦ by
      rw [h0A, h0C]; ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sum_diff_chainAC hk]; norm_num
  have hR : ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainA k) i).1, 0)) j -
          novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainB k) i).1, 0)) j| +
        |novelDivDiff (AIFSFinSeq.ofAIFSFin (chainA k)) j -
          novelDivDiff (AIFSFinSeq.ofAIFSFin (chainB k)) j|) = 4 := by
    have hcongr : ∀ j ∈ Finset.range k,
        |novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainA k) i).1, 0)) j -
            novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainB k) i).1, 0)) j| +
          |novelDivDiff (AIFSFinSeq.ofAIFSFin (chainA k)) j -
            novelDivDiff (AIFSFinSeq.ofAIFSFin (chainB k)) j| =
        2 * |novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainA k) i).1, 0)) j -
            novelDivDiff (fun i ↦ ((AIFSFinSeq.ofAIFSFin (chainB k) i).1, 0)) j| := fun j _ ↦ by
      rw [h0A, h0B]; ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sum_diff_chainAB hk]; norm_num
  rw [hL, hR]
  have hk_pos : (0 : ℝ) < 4 * (k : ℝ) := by positivity
  exact mul_lt_mul_of_pos_left (by norm_num) (one_div_pos.mpr hk_pos)

private lemma spatialDist3_chain_lt {k : ℕ} (hk : 2 ≤ k) :
    spatialDist3 k (AIFSFinSeq.ofAIFSFin (chainA k)) (AIFSFinSeq.ofAIFSFin (chainC k)) <
      spatialDist3 k (AIFSFinSeq.ofAIFSFin (chainA k)) (AIFSFinSeq.ofAIFSFin (chainB k)) := by
  have hpos : 0 < k := by omega
  have hsndA := ofAIFSFin_zero_snd_eq_zero (chainA k) (fun _ ↦ rfl)
  have hsndB := ofAIFSFin_zero_snd_eq_zero (chainB k) (fun _ ↦ rfl)
  have hsndC := ofAIFSFin_zero_snd_eq_zero (chainC k) (fun _ ↦ rfl)
  rw [spatialDist3_of_pos hpos, spatialDist3_of_pos hpos, hsndA, hsndB, hsndC]
  simp only [sub_self, abs_zero, add_zero, sum_diff_chainAC hk, sum_diff_chainAB hk]
  have hk_pos : (0 : ℝ) < 4 * (k : ℝ) := by positivity
  exact mul_lt_mul_of_pos_left (by norm_num) (one_div_pos.mpr hk_pos)

/-- For every `k ≥ 2`, `spatialSimMD k` fails `IsAIFSSimilarity` on `AIFS (Fin k)`. -/
theorem not_isAIFSSimilarity_spatialSimMD_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ IntuitionisticFuzzy.IsAIFSSimilarity
      (fun A B : IntuitionisticFuzzy.AIFS (Fin k) ↦
        spatialSimMD k (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := fun h ↦ by
  have hanti := h.anti_right (chainA_le_chainB k) (chainB_le_chainC k)
  rw [spatialSimMD_def, spatialSimMD_def] at hanti
  linarith [spatialDist1_chain_lt hk]

/-- For every `k ≥ 2`, `spatialSimNMD k` fails `IsAIFSSimilarity` on `AIFS (Fin k)`. -/
theorem not_isAIFSSimilarity_spatialSimNMD_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ IntuitionisticFuzzy.IsAIFSSimilarity
      (fun A B : IntuitionisticFuzzy.AIFS (Fin k) ↦
        spatialSimNMD k (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := fun h ↦ by
  obtain ⟨y, x, hlt⟩ := exists_spatialSimNMD_lt_zero hk
  have h0 := h.nonneg y.toAIFSFin x.toAIFSFin
  simp only [AIFSFinSeq.ofAIFSFin_toAIFSFin] at h0
  linarith

/-- For every `k ≥ 2`, `spatialSimED k` fails `IsAIFSSimilarity` on `AIFS (Fin k)` because
inclusion antitonicity fails. -/
theorem not_isAIFSSimilarity_spatialSimED_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ IntuitionisticFuzzy.IsAIFSSimilarity
      (fun A B : IntuitionisticFuzzy.AIFS (Fin k) ↦
        spatialSimED k (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := fun h ↦ by
  have hanti := h.anti_right (chainA_le_chainB k) (chainB_le_chainC k)
  rw [spatialSimED_def, spatialSimED_def] at hanti
  linarith [spatialDist3_chain_lt hk]

/-- For every `k ≥ 2`, `normSpatialSimMD k` fails `IsAIFSSimilarity` on `AIFS (Fin k)` because
inclusion antitonicity fails despite `[0, 1]`-valuedness. -/
theorem not_isAIFSSimilarity_normSpatialSimMD_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ IntuitionisticFuzzy.IsAIFSSimilarity
      (fun A B : IntuitionisticFuzzy.AIFS (Fin k) ↦
        normSpatialSimMD k (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := fun h ↦ by
  have hanti := h.anti_right (chainA_le_chainB k) (chainB_le_chainC k)
  have hk_ne : k ≠ 0 := by omega
  have hfac : (0 : ℝ) < (4 * (k : ℝ)) / (6 * (k : ℝ) - 3) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact div_pos (by positivity) (by linarith)
  simp only [normSpatialSimMD_def, normSpatialDist1_def, hk_ne, ↓reduceIte] at hanti
  have hlt := mul_lt_mul_of_pos_left (spatialDist1_chain_lt hk) hfac
  linarith

/-- For every `k ≥ 2`, `normSpatialSimNMD k` fails `IsAIFSSimilarity` on `AIFS (Fin k)` because
inclusion antitonicity fails despite `[0, 1]`-valuedness. -/
theorem not_isAIFSSimilarity_normSpatialSimNMD_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ IntuitionisticFuzzy.IsAIFSSimilarity
      (fun A B : IntuitionisticFuzzy.AIFS (Fin k) ↦
        normSpatialSimNMD k (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := fun h ↦ by
  have hCB : (chainC k).compl ≤ (chainB k).compl := fun i ↦
    ⟨(chainB_le_chainC k i).2, (chainB_le_chainC k i).1⟩
  have hBA : (chainB k).compl ≤ (chainA k).compl := fun i ↦
    ⟨(chainA_le_chainB k i).2, (chainA_le_chainB k i).1⟩
  have hanti := h.anti_left hCB hBA
  have hswap : ∀ X : IntuitionisticFuzzy.AIFS (Fin k),
      (fun i ↦ (AIFSFinSeq.ofAIFSFin X.compl i).swap) = (AIFSFinSeq.ofAIFSFin X : PairSeq) := by
    intro X; funext i
    by_cases hi : i < k
    · simp only [AIFSFinSeq.ofAIFSFin_apply_of_lt _ hi, IntuitionisticFuzzy.AIFS.mem_compl,
        IntuitionisticFuzzy.AIFS.nonMem_compl, Prod.swap_prod_mk]
    · rw [AIFSFinSeq.ofAIFSFin_apply_of_le _ (not_lt.mp hi),
        AIFSFinSeq.ofAIFSFin_apply_of_le _ (not_lt.mp hi)]; rfl
  rw [normSpatialSimNMD_eq_normSpatialSimMD_swap, normSpatialSimNMD_eq_normSpatialSimMD_swap,
    hswap, hswap, hswap] at hanti
  have hk_ne : k ≠ 0 := by omega
  have hfac : (0 : ℝ) < (4 * (k : ℝ)) / (6 * (k : ℝ) - 3) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact div_pos (by positivity) (by linarith)
  simp only [normSpatialSimMD_def, normSpatialDist1_def, hk_ne, ↓reduceIte] at hanti
  rw [spatialDist1_symm k (AIFSFinSeq.ofAIFSFin (chainC k)),
    spatialDist1_symm k (AIFSFinSeq.ofAIFSFin (chainB k))] at hanti
  have hlt := mul_lt_mul_of_pos_left (spatialDist1_chain_lt hk) hfac
  linarith

/-- For every `k ≥ 2`, `spatialDist1 k` fails `IsAIFSDistance` on `AIFS (Fin k)`. -/
theorem not_isAIFSDistance_spatialDist1_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ IntuitionisticFuzzy.IsAIFSDistance
      (fun A B : IntuitionisticFuzzy.AIFS (Fin k) ↦
        spatialDist1 k (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := by
  rw [← IntuitionisticFuzzy.isAIFSSimilarity_one_sub_iff]
  exact not_isAIFSSimilarity_spatialSimMD_of_two_le hk

/-- For every `k ≥ 2`, `spatialDist2 k` fails `IsAIFSDistance` on `AIFS (Fin k)`. -/
theorem not_isAIFSDistance_spatialDist2_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ IntuitionisticFuzzy.IsAIFSDistance
      (fun A B : IntuitionisticFuzzy.AIFS (Fin k) ↦
        spatialDist2 k (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := by
  rw [← IntuitionisticFuzzy.isAIFSSimilarity_one_sub_iff]
  exact not_isAIFSSimilarity_spatialSimNMD_of_two_le hk

/-- For every `k ≥ 2`, `spatialDist3 k` fails `IsAIFSDistance` on `AIFS (Fin k)`. -/
theorem not_isAIFSDistance_spatialDist3_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ IntuitionisticFuzzy.IsAIFSDistance
      (fun A B : IntuitionisticFuzzy.AIFS (Fin k) ↦
        spatialDist3 k (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := by
  rw [← IntuitionisticFuzzy.isAIFSSimilarity_one_sub_iff]
  exact not_isAIFSSimilarity_spatialSimED_of_two_le hk

/-- For every `k ≥ 2`, `normSpatialDist1 k` fails `IsAIFSDistance` on `AIFS (Fin k)`. -/
theorem not_isAIFSDistance_normSpatialDist1_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ IntuitionisticFuzzy.IsAIFSDistance
      (fun A B : IntuitionisticFuzzy.AIFS (Fin k) ↦
        normSpatialDist1 k (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := by
  rw [← IntuitionisticFuzzy.isAIFSSimilarity_one_sub_iff]
  exact not_isAIFSSimilarity_normSpatialSimMD_of_two_le hk

/-- For every `k ≥ 2`, `normSpatialDist2 k` fails `IsAIFSDistance` on `AIFS (Fin k)`. -/
theorem not_isAIFSDistance_normSpatialDist2_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ IntuitionisticFuzzy.IsAIFSDistance
      (fun A B : IntuitionisticFuzzy.AIFS (Fin k) ↦
        normSpatialDist2 k (AIFSFinSeq.ofAIFSFin A) (AIFSFinSeq.ofAIFSFin B)) := by
  rw [← IntuitionisticFuzzy.isAIFSSimilarity_one_sub_iff]
  exact not_isAIFSSimilarity_normSpatialSimNMD_of_two_le hk

end CounterexamplesTwoLe

end Papers.arxiv_2312_12020
