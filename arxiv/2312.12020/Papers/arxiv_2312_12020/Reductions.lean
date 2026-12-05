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

public import Papers.arxiv_2312_12020.SpatialMetric

/-!
# Fuzzy-Set and Real-Sequence Reductions (`arXiv:2312.12020`, Corollaries 3.3.1–3.3.2)

This module formalizes Corollaries 3.3.1 and 3.3.2 from Section 3.2 of Q. M. Danish Lohani,
Ashutosh Tiwari, and Mohd Shoaib Khan, *Spatial Metric Space for Pattern Recognition Problems*
(`arXiv:2312.12020`, CC0 1.0):

1. **Fuzzy-set reduction (Corollary 3.3.1)**: predicate `IsFuzzyFinSeq` (bridged to
   `IntuitionisticFuzzy.AIFS.IsFuzzy`), reduced distance branches `fuzzyDist1'` (`D₁'`) and
   `fuzzyDist2'` (`D₂'`), proof that `spatialDist3 = fuzzyDist2'` whereas
   `spatialDist1 = spatialDist2 = 3 * fuzzyDist1'` (together with fuzzy counterexamples
   `exists_isFuzzyFinSeq_spatialDist1_ne_fuzzyDist1'` and
   `exists_isFuzzyFinSeq_spatialDist1_gt_one`), and `fuzzyDist2'_eq_realSeqDist` /
   `fuzzyDist1'_le_one` / `fuzzyDist2'_le_one`.
2. **Real-sequence reduction (Corollary 3.3.2)**: univalued distance `realSeqDist` (`D`), exact
   reductions along `j ↦ (y j, 0)` (`D₁ = D`, `D₂ = D₃ = (1/2)D`), along `j ↦ (0, y j)` (`D₂ = D`,
   `D₁ = D₃ = (1/2)D`), and along `j ↦ (y j, y j)` (`D₃ = D`), counterexample
   `exists_spatialDist2_embedFst_ne_realSeqDist`, metric axioms, and sharp bound
   `(2k - 1) / (2k) ≤ 1` on `[0, 1]`-valued sequences.

## Main declarations

All declarations live in `Papers.arxiv_2312_12020`:
- `IsFuzzyFinSeq`, `isFuzzyFinSeq_iff_isFuzzy_toAIFSFin`, `fuzzyDist1'`, `fuzzyDist2'`,
  `fuzzyDist2'_eq`, `novelDivDiff_zero_snd_sub_of_isFuzzy`, `novelDivDiff_sub_of_isFuzzy`,
  `spatialDist3_eq_fuzzyDist2'`, `spatialDist1_eq_three_mul_fuzzyDist1'`,
  `spatialDist2_eq_three_mul_fuzzyDist1'`, `spatialDist1_eq_spatialDist2_of_isFuzzy`,
  `fuzzyDist1'_le_one`, `fuzzyDist2'_le_one`, `exists_isFuzzyFinSeq_spatialDist1_ne_fuzzyDist1'`,
  `exists_isFuzzyFinSeq_spatialDist1_gt_one`.
- `realSeqDist`, `spatialDist1_embedFst_eq_realSeqDist`, `spatialDist2_embedSnd_eq_realSeqDist`,
  `spatialDist3_embedDiag_eq_realSeqDist`, `spatialDist2_embedFst_eq`,
  `spatialDist3_embedFst_eq`, `spatialDist1_embedSnd_eq`, `spatialDist3_embedSnd_eq`,
  `realSeqDist_nonneg`, `realSeqDist_self`, `realSeqDist_symm`, `realSeqDist_triangle`,
  `realSeqDist_eq_zero_iff`, `realSeqDist_le_sharp`, `realSeqDist_le_one`,
  `exists_spatialDist2_embedFst_ne_realSeqDist`.

## Source correspondence

All citations refer to Section 3.2 of `main.tex`
(`arXiv:2312.12020`), under `Papers.arxiv_2312_12020`:
- Corollary 3.3.1 (lines 734–765): `IsFuzzyFinSeq`, `fuzzyDist1'`, `fuzzyDist2'`,
  `spatialDist3_eq_fuzzyDist2'`, `spatialDist1_eq_three_mul_fuzzyDist1'`,
  `spatialDist2_eq_three_mul_fuzzyDist1'`, `spatialDist1_eq_spatialDist2_of_isFuzzy`,
  `exists_isFuzzyFinSeq_spatialDist1_ne_fuzzyDist1'`.
- Corollary 3.3.2 (lines 769–803): `realSeqDist`, `spatialDist1_embedFst_eq_realSeqDist`,
  `spatialDist2_embedSnd_eq_realSeqDist`, `spatialDist3_embedDiag_eq_realSeqDist`,
  `spatialDist2_embedFst_eq`, `spatialDist3_embedFst_eq`, `spatialDist1_embedSnd_eq`,
  `spatialDist3_embedSnd_eq`, `realSeqDist_le_one`, `realSeqDist_eq_zero_iff`,
  `exists_spatialDist2_embedFst_ne_realSeqDist`.

## Formalization Notes

1. **Corollary 3.3.1 (Eq. `\label{12}`, lines 758–759)**: On fuzzy sets (`ν_j = 1 - μ_j`), the full
   `Δ₁₁¹` difference is `2` times the membership difference rather than `0`, yielding `D₃ = D₂'`
   and `D₁ = D₂ = 3 D₁'` (`exists_isFuzzyFinSeq_spatialDist1_ne_fuzzyDist1'`).
2. **Corollary 3.3.2 (Eq. `\label{16}`, lines 799–803)**: Along `y ↦ (y, 0)` one has `D₁ = D` and
   `D₂ = D₃ = (1 / 2) D` (`exists_spatialDist2_embedFst_ne_realSeqDist`), along `y ↦ (0, y)` one
   has `D₂ = D` and `D₁ = D₃ = (1 / 2) D`, and along `y ↦ (y, y)` one has `D₃ = D`.
-/

@[expose] public section

namespace Papers.arxiv_2312_12020

/-! ### 1. Fuzzy-Set Reduction (Corollary 3.3.1) -/

section FuzzyReduction

/-- Predicate asserting that `y : AIFSFinSeq k` satisfies `(y j).1 + (y j).2 = 1` for all `j < k`.
-/
def IsFuzzyFinSeq (k : ℕ) (y : AIFSFinSeq k) : Prop := ∀ j < k, (y j).1 + (y j).2 = 1

@[simp, grind =] lemma isFuzzyFinSeq_iff {k : ℕ} {y : AIFSFinSeq k} :
    IsFuzzyFinSeq k y ↔ ∀ j < k, (y j).1 + (y j).2 = 1 := Iff.rfl

/-- `IsFuzzyFinSeq k y` holds iff `y.toAIFSFin` satisfies `AIFS.IsFuzzy` on `Fin k`. -/
theorem isFuzzyFinSeq_iff_isFuzzy_toAIFSFin {k : ℕ} (y : AIFSFinSeq k) :
    IsFuzzyFinSeq k y ↔ y.toAIFSFin.IsFuzzy := by
  rw [isFuzzyFinSeq_iff, IntuitionisticFuzzy.AIFS.isFuzzy_iff]
  exact ⟨fun h i ↦ h i.1 i.2, fun h j hj ↦ h ⟨j, hj⟩⟩

/-- First reduced fuzzy distance branch `D₁'` with normalization factor `1 / (4 * k)`. -/
noncomputable def fuzzyDist1' (k : ℕ) (y x : PairSeq) : ℝ :=
  if k = 0 then 0
  else (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
    |novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j|

lemma fuzzyDist1'_def (k : ℕ) (y x : PairSeq) :
    fuzzyDist1' k y x = if k = 0 then 0 else (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      |novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| := rfl

@[simp, grind =] lemma fuzzyDist1'_zero_left (y x : PairSeq) : fuzzyDist1' 0 y x = 0 := rfl

/-- Formula for `fuzzyDist1' k y x` when `0 < k`. -/
theorem fuzzyDist1'_of_pos {k : ℕ} (hk : 0 < k) (y x : PairSeq) :
    fuzzyDist1' k y x = (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      |novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| := by
  simp [fuzzyDist1'_def, hk.ne']

/-- Second reduced fuzzy distance branch `D₂' = 2 * D₁'`. -/
noncomputable def fuzzyDist2' (k : ℕ) (y x : PairSeq) : ℝ := 2 * fuzzyDist1' k y x

lemma fuzzyDist2'_def (k : ℕ) (y x : PairSeq) : fuzzyDist2' k y x = 2 * fuzzyDist1' k y x := rfl

/-- Explicit sum representation of `fuzzyDist2'` with normalization factor `1 / (2 * k)`. -/
theorem fuzzyDist2'_eq (k : ℕ) (y x : PairSeq) :
    fuzzyDist2' k y x = if k = 0 then 0 else (1 / (2 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      |novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| := by
  rw [fuzzyDist2'_def, fuzzyDist1'_def]; split_ifs <;> ring

/-- On fuzzy sequences `y, x : AIFSFinSeq k`, the non-membership difference at `j < k` equals the
membership difference at `j`. -/
theorem novelDivDiff_zero_snd_sub_of_isFuzzy {k : ℕ} {y x : AIFSFinSeq k}
    (hy : IsFuzzyFinSeq k y) (hx : IsFuzzyFinSeq k x) {j : ℕ} (hj : j < k) :
    novelDivDiff (fun i ↦ (0, (y i).2)) j - novelDivDiff (fun i ↦ (0, (x i).2)) j =
      novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j := by
  rcases j with _ | m
  · simp only [novelDivDiff_zero_idx]; linarith [hy 0 hj, hx 0 hj]
  · simp only [novelDivDiff_succ_idx]
    linarith [hy (m + 1) hj, hy m (Nat.lt_of_succ_lt hj), hx (m + 1) hj,
      hx m (Nat.lt_of_succ_lt hj)]

/-- On fuzzy sequences `y, x : AIFSFinSeq k`, the full `novelDivDiff` difference at `j < k` equals
twice the membership difference at `j`. -/
theorem novelDivDiff_sub_of_isFuzzy {k : ℕ} {y x : AIFSFinSeq k}
    (hy : IsFuzzyFinSeq k y) (hx : IsFuzzyFinSeq k x) {j : ℕ} (hj : j < k) :
    novelDivDiff y j - novelDivDiff x j =
      2 * (novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j) := by
  rw [novelDivDiff_eq_fst_zero_add_zero_snd y j, novelDivDiff_eq_fst_zero_add_zero_snd x j]
  linarith [novelDivDiff_zero_snd_sub_of_isFuzzy hy hx hj]

/-- On fuzzy sequences `y, x : AIFSFinSeq k`, `spatialDist3 k y x = fuzzyDist2' k y x`. -/
theorem spatialDist3_eq_fuzzyDist2' {k : ℕ} {y x : AIFSFinSeq k}
    (hy : IsFuzzyFinSeq k y) (hx : IsFuzzyFinSeq k x) :
    spatialDist3 k y x = fuzzyDist2' k y x := by
  simp only [spatialDist3_def, fuzzyDist2'_def, fuzzyDist1'_def]; split_ifs
  · ring
  · have hsum : ∑ j ∈ Finset.range k,
        (|novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| +
          |novelDivDiff (fun i ↦ (0, (y i).2)) j - novelDivDiff (fun i ↦ (0, (x i).2)) j|) =
        2 * ∑ j ∈ Finset.range k,
          |novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [novelDivDiff_zero_snd_sub_of_isFuzzy hy hx (Finset.mem_range.mp hj)]; ring
    rw [hsum]; ring

/-- On fuzzy sequences `y, x : AIFSFinSeq k`, `spatialDist1 k y x = 3 * fuzzyDist1' k y x`. -/
theorem spatialDist1_eq_three_mul_fuzzyDist1' {k : ℕ} {y x : AIFSFinSeq k}
    (hy : IsFuzzyFinSeq k y) (hx : IsFuzzyFinSeq k x) :
    spatialDist1 k y x = 3 * fuzzyDist1' k y x := by
  simp only [spatialDist1_def, fuzzyDist1'_def]; split_ifs
  · ring
  · have hsum : ∑ j ∈ Finset.range k,
        (|novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| +
          |novelDivDiff y j - novelDivDiff x j|) =
        3 * ∑ j ∈ Finset.range k,
          |novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [novelDivDiff_sub_of_isFuzzy hy hx (Finset.mem_range.mp hj), abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [hsum]; ring

/-- On fuzzy sequences `y, x : AIFSFinSeq k`, `spatialDist2 k y x = 3 * fuzzyDist1' k y x`. -/
theorem spatialDist2_eq_three_mul_fuzzyDist1' {k : ℕ} {y x : AIFSFinSeq k}
    (hy : IsFuzzyFinSeq k y) (hx : IsFuzzyFinSeq k x) :
    spatialDist2 k y x = 3 * fuzzyDist1' k y x := by
  simp only [spatialDist2_def, fuzzyDist1'_def]; split_ifs
  · ring
  · have hsum : ∑ j ∈ Finset.range k,
        (|novelDivDiff (fun i ↦ (0, (y i).2)) j - novelDivDiff (fun i ↦ (0, (x i).2)) j| +
          |novelDivDiff y j - novelDivDiff x j|) =
        3 * ∑ j ∈ Finset.range k,
          |novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      rw [novelDivDiff_zero_snd_sub_of_isFuzzy hy hx hj',
        novelDivDiff_sub_of_isFuzzy hy hx hj', abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [hsum]; ring

/-- On fuzzy sequences `y, x : AIFSFinSeq k`, `spatialDist1 k y x = spatialDist2 k y x`. -/
theorem spatialDist1_eq_spatialDist2_of_isFuzzy {k : ℕ} {y x : AIFSFinSeq k}
    (hy : IsFuzzyFinSeq k y) (hx : IsFuzzyFinSeq k x) :
    spatialDist1 k y x = spatialDist2 k y x := by
  rw [spatialDist1_eq_three_mul_fuzzyDist1' hy hx, spatialDist2_eq_three_mul_fuzzyDist1' hy hx]

private def altFuzzySeqA (k : ℕ) : AIFSFinSeq k where
  toFun j := if j < k then (if Even j then (1, 0) else (0, 1)) else 0
  fst_nonneg _ hj := by simp only [hj, ↓reduceIte]; split_ifs <;> norm_num
  snd_nonneg _ hj := by simp only [hj, ↓reduceIte]; split_ifs <;> norm_num
  fst_add_snd_le_one _ hj := by simp only [hj, ↓reduceIte]; split_ifs <;> norm_num
  support_zero _ hj := by simp [not_lt.mpr hj]

private lemma isFuzzy_altFuzzySeqA (k : ℕ) : IsFuzzyFinSeq k (altFuzzySeqA k) := fun j hj ↦ by
  change (if j < k then if Even j then ((1 : ℝ), (0 : ℝ)) else (0, 1) else 0).1 +
    (if j < k then if Even j then ((1 : ℝ), (0 : ℝ)) else (0, 1) else 0).2 = 1
  simp only [hj, ↓reduceIte]; split_ifs <;> norm_num

private lemma fuzzyDist1'_altFuzzySeq {k : ℕ} (hk : 0 < k) :
    fuzzyDist1' k (altFuzzySeqA k) (altFuzzySeqA k).compl =
      (2 * (k : ℝ) - 1) / (4 * (k : ℝ)) := by
  rw [fuzzyDist1'_of_pos hk, show Finset.range k = Finset.range ((k - 1) + 1) from
    congr_arg Finset.range (Nat.sub_add_cancel hk).symm, Finset.sum_range_succ']
  have h0 : |novelDivDiff (fun i ↦ ((altFuzzySeqA k i).1, 0)) 0 -
      novelDivDiff (fun i ↦ (((altFuzzySeqA k).compl i).1, 0)) 0| = 1 := by
    simp only [novelDivDiff_zero_idx, AIFSFinSeq.compl_apply, Prod.fst_swap, altFuzzySeqA,
      hk, ↓reduceIte, Even.zero]; norm_num
  have hsum : ∑ m ∈ Finset.range (k - 1),
      |novelDivDiff (fun i ↦ ((altFuzzySeqA k i).1, 0)) (m + 1) -
        novelDivDiff (fun i ↦ (((altFuzzySeqA k).compl i).1, 0)) (m + 1)| =
      ∑ _m ∈ Finset.range (k - 1), (2 : ℝ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hm1 : m + 1 < k := by omega
    have hm0 : m < k := by omega
    simp only [novelDivDiff_succ_idx, AIFSFinSeq.compl_apply, Prod.fst_swap, altFuzzySeqA, hm1, hm0]
    rcases Nat.even_or_odd m with hev | hodd
    · simp [hev, Nat.even_add_one.not.mpr (not_not.mpr hev)]; norm_num
    · have hnot : ¬ Even m := Nat.not_even_iff_odd.mpr hodd
      simp [hnot, Nat.even_add_one.mpr hnot]; norm_num
  rw [h0, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one]
  ring

/-- For every `0 < k`, there exist fuzzy sequences `y, x : AIFSFinSeq k` with
`spatialDist1 k y x ≠ fuzzyDist1' k y x`. -/
theorem exists_isFuzzyFinSeq_spatialDist1_ne_fuzzyDist1' {k : ℕ} (hk : 0 < k) :
    ∃ y x : AIFSFinSeq k, IsFuzzyFinSeq k y ∧ IsFuzzyFinSeq k x ∧
      spatialDist1 k y x ≠ fuzzyDist1' k y x := by
  let y := altFuzzySeqA k
  let x := y.compl
  have hy := isFuzzy_altFuzzySeqA k
  have hx : IsFuzzyFinSeq k x := fun j hj ↦ add_comm (y j).2 (y j).1 ▸ hy j hj
  refine ⟨y, x, hy, hx, fun h ↦ ?_⟩
  have hf : fuzzyDist1' k y x = (2 * (k : ℝ) - 1) / (4 * (k : ℝ)) := fuzzyDist1'_altFuzzySeq hk
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpos : 0 < fuzzyDist1' k y x := by rw [hf]; exact div_pos (by linarith) (by positivity)
  linarith [spatialDist1_eq_three_mul_fuzzyDist1' hy hx]

/-- Even restricted to fuzzy sequences (`IsFuzzyFinSeq`), `spatialDist1` exceeds `1` for every
`k ≥ 2` (attaining `(6k - 3) / (4k)`). -/
theorem exists_isFuzzyFinSeq_spatialDist1_gt_one {k : ℕ} (hk : 2 ≤ k) :
    ∃ y x : AIFSFinSeq k, IsFuzzyFinSeq k y ∧ IsFuzzyFinSeq k x ∧ 1 < spatialDist1 k y x := by
  let y := altFuzzySeqA k
  let x := y.compl
  have hy := isFuzzy_altFuzzySeqA k
  have hx : IsFuzzyFinSeq k x := fun j hj ↦ add_comm (y j).2 (y j).1 ▸ hy j hj
  refine ⟨y, x, hy, hx, ?_⟩
  rw [spatialDist1_eq_three_mul_fuzzyDist1' hy hx, fuzzyDist1'_altFuzzySeq (by omega : 0 < k)]
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [← mul_div_assoc, one_lt_div (by positivity)]; linarith

end FuzzyReduction

/-! ### 2. Real-Sequence Reduction (Corollary 3.3.2) -/

section RealSeqReduction

/-- Univalued distance measure `D` on real sequences `y, x : ℕ → ℝ` over `{0, …, k - 1}`. -/
noncomputable def realSeqDist (k : ℕ) (y x : ℕ → ℝ) : ℝ :=
  if k = 0 then 0
  else (1 / (2 * (k : ℝ))) * ∑ j ∈ Finset.range k,
    |novelDivDiff (fun i ↦ (y i, 0)) j - novelDivDiff (fun i ↦ (x i, 0)) j|

lemma realSeqDist_def (k : ℕ) (y x : ℕ → ℝ) :
    realSeqDist k y x = if k = 0 then 0 else (1 / (2 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      |novelDivDiff (fun i ↦ (y i, 0)) j - novelDivDiff (fun i ↦ (x i, 0)) j| := rfl

@[simp, grind =] lemma realSeqDist_zero_left (y x : ℕ → ℝ) : realSeqDist 0 y x = 0 := rfl

/-- Formula for `realSeqDist k y x` when `0 < k`. -/
theorem realSeqDist_of_pos {k : ℕ} (hk : 0 < k) (y x : ℕ → ℝ) :
    realSeqDist k y x = (1 / (2 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      |novelDivDiff (fun i ↦ (y i, 0)) j - novelDivDiff (fun i ↦ (x i, 0)) j| := by
  simp [realSeqDist_def, hk.ne']

/-- The second fuzzy branch `fuzzyDist2' k y x` coincides with `realSeqDist` on the membership
coordinates `i ↦ (y i).1` and `i ↦ (x i).1`. -/
theorem fuzzyDist2'_eq_realSeqDist (k : ℕ) (y x : PairSeq) :
    fuzzyDist2' k y x = realSeqDist k (fun i ↦ (y i).1) (fun i ↦ (x i).1) := by
  rw [fuzzyDist2'_eq, realSeqDist_def]

/-- The first fuzzy branch `fuzzyDist1' k y x` equals `(1 / 2) * realSeqDist` on membership
coordinates. -/
theorem fuzzyDist1'_eq_half_realSeqDist (k : ℕ) (y x : PairSeq) :
    fuzzyDist1' k y x = (1 / 2) * realSeqDist k (fun i ↦ (y i).1) (fun i ↦ (x i).1) := by
  rw [← fuzzyDist2'_eq_realSeqDist, fuzzyDist2'_def]; ring

private lemma abs_novelDivDiff_zero_snd_sub_eq (y x : ℕ → ℝ) (j : ℕ) :
    |novelDivDiff (fun i ↦ (0, y i)) j - novelDivDiff (fun i ↦ (0, x i)) j| =
      |novelDivDiff (fun i ↦ (y i, 0)) j - novelDivDiff (fun i ↦ (x i, 0)) j| := by
  rw [novelDivDiff_zero_snd (fun i ↦ (0, y i)) j, novelDivDiff_zero_snd (fun i ↦ (0, x i)) j,
    novelDivDiff_fst_zero (fun i ↦ (y i, 0)) j, novelDivDiff_fst_zero (fun i ↦ (x i, 0)) j]
  change |-diffOp y j - -diffOp x j| = |diffOp y j - diffOp x j|
  rw [← neg_sub, abs_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, abs_sub_comm]

private lemma spatial_eq_mul_realSeqDist {F G : PairSeq → ℕ → ℝ} {k : ℕ}
    {y' x' : PairSeq} {y x : ℕ → ℝ} {c : ℝ}
    (hterm : ∀ j, |F y' j - F x' j| + |G y' j - G x' j| =
      (2 * c) * |novelDivDiff (fun i ↦ (y i, 0)) j - novelDivDiff (fun i ↦ (x i, 0)) j|) :
    (if k = 0 then 0 else (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      (|F y' j - F x' j| + |G y' j - G x' j|)) = c * realSeqDist k y x := by
  simp only [realSeqDist_def]; split_ifs
  · ring
  · have hsum : ∑ j ∈ Finset.range k, (|F y' j - F x' j| + |G y' j - G x' j|) =
        (2 * c) * ∑ j ∈ Finset.range k,
          |novelDivDiff (fun i ↦ (y i, 0)) j - novelDivDiff (fun i ↦ (x i, 0)) j| := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hterm j
    rw [hsum]; ring

/-- Embedding real sequences via `j ↦ (y j, 0)` reduces `spatialDist1` to `realSeqDist`. -/
theorem spatialDist1_embedFst_eq_realSeqDist (k : ℕ) (y x : ℕ → ℝ) :
    spatialDist1 k (fun j ↦ (y j, 0)) (fun j ↦ (x j, 0)) = realSeqDist k y x :=
  (spatial_eq_mul_realSeqDist (F := fun z j ↦ novelDivDiff (fun i ↦ ((z i).1, 0)) j)
    (G := novelDivDiff) (y' := fun j ↦ (y j, 0)) (x' := fun j ↦ (x j, 0)) (c := 1)
    fun _ ↦ by dsimp only; ring).trans (one_mul _)
/-- Embedding real sequences via `j ↦ (0, y j)` reduces `spatialDist2` to `realSeqDist`. -/
theorem spatialDist2_embedSnd_eq_realSeqDist (k : ℕ) (y x : ℕ → ℝ) :
    spatialDist2 k (fun j ↦ (0, y j)) (fun j ↦ (0, x j)) = realSeqDist k y x := by
  rw [spatialDist2_eq_spatialDist1_swap]; exact spatialDist1_embedFst_eq_realSeqDist k y x
/-- Embedding real sequences along `j ↦ (y j, y j)` reduces `spatialDist3` to `realSeqDist`. -/
theorem spatialDist3_embedDiag_eq_realSeqDist (k : ℕ) (y x : ℕ → ℝ) :
    spatialDist3 k (fun j ↦ (y j, y j)) (fun j ↦ (x j, x j)) = realSeqDist k y x :=
  (spatial_eq_mul_realSeqDist (F := fun z j ↦ novelDivDiff (fun i ↦ ((z i).1, 0)) j)
    (G := fun z j ↦ novelDivDiff (fun i ↦ (0, (z i).2)) j)
    (y' := fun j ↦ (y j, y j)) (x' := fun j ↦ (x j, x j)) (c := 1)
    fun j ↦ by dsimp only; rw [abs_novelDivDiff_zero_snd_sub_eq]; ring).trans (one_mul _)

/-- Along `j ↦ (y j, 0)`, `spatialDist2` equals `(1 / 2) * realSeqDist`. -/
theorem spatialDist2_embedFst_eq (k : ℕ) (y x : ℕ → ℝ) :
    spatialDist2 k (fun j ↦ (y j, 0)) (fun j ↦ (x j, 0)) = (1 / 2) * realSeqDist k y x :=
  spatial_eq_mul_realSeqDist (F := fun z j ↦ novelDivDiff (fun i ↦ (0, (z i).2)) j)
    (G := novelDivDiff) (y' := fun j ↦ (y j, 0)) (x' := fun j ↦ (x j, 0)) (c := 1 / 2)
    fun _ ↦ by dsimp only; rw [sub_self, abs_zero, zero_add]; ring
/-- Along `j ↦ (y j, 0)`, `spatialDist3` equals `(1 / 2) * realSeqDist`. -/
theorem spatialDist3_embedFst_eq (k : ℕ) (y x : ℕ → ℝ) :
    spatialDist3 k (fun j ↦ (y j, 0)) (fun j ↦ (x j, 0)) = (1 / 2) * realSeqDist k y x :=
  spatial_eq_mul_realSeqDist (F := fun z j ↦ novelDivDiff (fun i ↦ ((z i).1, 0)) j)
    (G := fun z j ↦ novelDivDiff (fun i ↦ (0, (z i).2)) j)
    (y' := fun j ↦ (y j, 0)) (x' := fun j ↦ (x j, 0)) (c := 1 / 2)
    fun _ ↦ by dsimp only; rw [sub_self, abs_zero, add_zero]; ring
/-- Along `j ↦ (0, y j)`, `spatialDist1` equals `(1 / 2) * realSeqDist`. -/
theorem spatialDist1_embedSnd_eq (k : ℕ) (y x : ℕ → ℝ) :
    spatialDist1 k (fun j ↦ (0, y j)) (fun j ↦ (0, x j)) = (1 / 2) * realSeqDist k y x :=
  (spatialDist2_eq_spatialDist1_swap k (fun j ↦ (y j, 0)) (fun j ↦ (x j, 0))).symm.trans
    (spatialDist2_embedFst_eq k y x)
/-- Along `j ↦ (0, y j)`, `spatialDist3` equals `(1 / 2) * realSeqDist`. -/
theorem spatialDist3_embedSnd_eq (k : ℕ) (y x : ℕ → ℝ) :
    spatialDist3 k (fun j ↦ (0, y j)) (fun j ↦ (0, x j)) = (1 / 2) * realSeqDist k y x :=
  spatial_eq_mul_realSeqDist (F := fun z j ↦ novelDivDiff (fun i ↦ ((z i).1, 0)) j)
    (G := fun z j ↦ novelDivDiff (fun i ↦ (0, (z i).2)) j)
    (y' := fun j ↦ (0, y j)) (x' := fun j ↦ (0, x j)) (c := 1 / 2)
    fun j ↦ by dsimp only; rw [sub_self, abs_zero, zero_add, abs_novelDivDiff_zero_snd_sub_eq]; ring

/-- Nonnegativity of `realSeqDist`. -/
theorem realSeqDist_nonneg (k : ℕ) (y x : ℕ → ℝ) : 0 ≤ realSeqDist k y x := by
  rw [← spatialDist1_embedFst_eq_realSeqDist]; exact spatialDist1_nonneg k _ _
@[simp, grind =] theorem realSeqDist_self (k : ℕ) (y : ℕ → ℝ) : realSeqDist k y y = 0 := by
  rw [← spatialDist1_embedFst_eq_realSeqDist]; exact spatialDist1_self k _
/-- Symmetry of `realSeqDist`. -/
theorem realSeqDist_symm (k : ℕ) (y x : ℕ → ℝ) : realSeqDist k y x = realSeqDist k x y := by
  rw [← spatialDist1_embedFst_eq_realSeqDist, ← spatialDist1_embedFst_eq_realSeqDist]
  exact spatialDist1_symm k _ _
/-- Triangle inequality for `realSeqDist`. -/
theorem realSeqDist_triangle (k : ℕ) (y z x : ℕ → ℝ) :
    realSeqDist k y x ≤ realSeqDist k y z + realSeqDist k z x := by
  simp only [← spatialDist1_embedFst_eq_realSeqDist]; exact spatialDist1_triangle k _ _ _

/-- Identity of indiscernibles for `realSeqDist` on real sequences vanishing for `j ≥ k`. -/
theorem realSeqDist_eq_zero_iff {k : ℕ} {y x : ℕ → ℝ} (hyx : ∀ j ≥ k, y j = 0 ∧ x j = 0) :
    realSeqDist k y x = 0 ↔ y = x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hyx_eq : y = x := funext fun j ↦ by
      rw [(hyx j (Nat.zero_le j)).1, (hyx j (Nat.zero_le j)).2]
    simp [hyx_eq]
  · rw [← spatialDist1_embedFst_eq_realSeqDist, spatialDist1_eq_zero_iff_forall_lt hk]
    refine ⟨fun h ↦ funext fun j ↦ if hj : j < k then congr_arg Prod.fst (h j hj) else ?_,
      fun h _ _ ↦ by rw [h]⟩
    rw [(hyx j (not_lt.mp hj)).1, (hyx j (not_lt.mp hj)).2]

/-- Sharp upper bound `realSeqDist k y x ≤ (2 * k - 1) / (2 * k)` on `[0, 1]`-valued sequences
(`0 < k`). -/
theorem realSeqDist_le_sharp {k : ℕ} (hk : 0 < k) {y x : ℕ → ℝ}
    (hyx : ∀ j < k, y j ∈ Set.Icc (0 : ℝ) 1 ∧ x j ∈ Set.Icc (0 : ℝ) 1) :
    realSeqDist k y x ≤ (2 * (k : ℝ) - 1) / (2 * (k : ℝ)) := by
  rw [realSeqDist_of_pos hk, show Finset.range k = Finset.range ((k - 1) + 1) from
    congr_arg Finset.range (Nat.sub_add_cancel hk).symm, Finset.sum_range_succ']
  have h0 : |novelDivDiff (fun i ↦ (y i, 0)) 0 - novelDivDiff (fun i ↦ (x i, 0)) 0| ≤ 1 := by
    simp only [novelDivDiff_zero_idx, sub_zero]; rw [abs_le]
    obtain ⟨⟨hy0, hy1⟩, ⟨hx0, hx1⟩⟩ := hyx 0 hk; exact ⟨by linarith, by linarith⟩
  have hsum : ∑ m ∈ Finset.range (k - 1),
      |novelDivDiff (fun i ↦ (y i, 0)) (m + 1) - novelDivDiff (fun i ↦ (x i, 0)) (m + 1)| ≤
      ∑ _m ∈ Finset.range (k - 1), (2 : ℝ) :=
    Finset.sum_le_sum fun m hm ↦ by
      rw [Finset.mem_range] at hm
      simp only [novelDivDiff_succ_idx, add_zero, sub_zero]; rw [abs_le]
      obtain ⟨⟨hy1L, hy1U⟩, ⟨hx1L, hx1U⟩⟩ := hyx (m + 1) (by omega)
      obtain ⟨⟨hy0L, hy0U⟩, ⟨hx0L, hx0U⟩⟩ := hyx m (by omega)
      exact ⟨by linarith, by linarith⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one] at hsum
  exact (mul_le_mul_of_nonneg_left (add_le_add hsum h0) (by positivity)).trans_eq (by ring)

/-- `[0, 1]`-valued real sequences on `{0, …, k - 1}` satisfy `realSeqDist k y x ≤ 1`. -/
theorem realSeqDist_le_one (k : ℕ) {y x : ℕ → ℝ}
    (hyx : ∀ j < k, y j ∈ Set.Icc (0 : ℝ) 1 ∧ x j ∈ Set.Icc (0 : ℝ) 1) :
    realSeqDist k y x ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine (realSeqDist_le_sharp hk hyx).trans ?_
    rw [div_le_one (by positivity : (0 : ℝ) < 2 * (k : ℝ))]; linarith

/-- `fuzzyDist2' k y x ≤ 1` on `AIFSFinSeq k` for every `k : ℕ`. -/
theorem fuzzyDist2'_le_one (k : ℕ) (y x : AIFSFinSeq k) : fuzzyDist2' k y x ≤ 1 := by
  rw [fuzzyDist2'_eq_realSeqDist]
  exact realSeqDist_le_one k fun j _ ↦
    ⟨⟨y.fst_nonneg_all j, y.fst_le_one_all j⟩, ⟨x.fst_nonneg_all j, x.fst_le_one_all j⟩⟩

/-- `fuzzyDist1' k y x ≤ 1` on `AIFSFinSeq k` for every `k : ℕ`. -/
theorem fuzzyDist1'_le_one (k : ℕ) (y x : AIFSFinSeq k) : fuzzyDist1' k y x ≤ 1 := by
  rw [fuzzyDist1'_eq_half_realSeqDist]
  linarith [realSeqDist_le_one k (y := fun i ↦ (y i).1) (x := fun i ↦ (x i).1) fun j _ ↦
    ⟨⟨y.fst_nonneg_all j, y.fst_le_one_all j⟩, ⟨x.fst_nonneg_all j, x.fst_le_one_all j⟩⟩]

/-- For every `0 < k`, there exist `[0, 1]`-valued real sequences vanishing for `j ≥ k` such that
`spatialDist2 k (fun j ↦ (y j, 0)) (fun j ↦ (x j, 0)) ≠ realSeqDist k y x`. -/
theorem exists_spatialDist2_embedFst_ne_realSeqDist {k : ℕ} (hk : 0 < k) :
    ∃ y x : ℕ → ℝ,
      (∀ j < k, y j ∈ Set.Icc (0 : ℝ) 1 ∧ x j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j ≥ k, y j = 0 ∧ x j = 0) ∧
      spatialDist2 k (fun j ↦ (y j, 0)) (fun j ↦ (x j, 0)) ≠ realSeqDist k y x := by
  let y : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0
  let x : ℕ → ℝ := fun _ ↦ 0
  have hsupp : ∀ j ≥ k, y j = 0 ∧ x j = 0 := fun j hj ↦ by
    have hj0 : j ≠ 0 := by omega
    simp [y, x, hj0]
  refine ⟨y, x, fun _ _ ↦ ⟨by dsimp only [y]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩,
    ⟨le_refl 0, zero_le_one⟩⟩, hsupp, ?_⟩
  rw [spatialDist2_embedFst_eq]; intro h
  have hyx : y = x := (realSeqDist_eq_zero_iff hsupp).mp (by linarith)
  have h0 := congr_fun hyx 0
  simp only [y, x, ↓reduceIte] at h0; norm_num at h0

end RealSeqReduction

end Papers.arxiv_2312_12020
