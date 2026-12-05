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

import Mathlib.Tactic.FinCases

/-!
# Pattern Recognition and Medical Diagnosis Benchmarks (`arXiv:2312.12020`, Section 4.1)

This module formalizes all six experimental benchmark pattern recognition and medical diagnosis
problems from Section 4.1 of Q. M. Danish Lohani, Ashutosh Tiwari, and Mohd Shoaib Khan, *Spatial
Metric Space for Pattern Recognition Problems* (`arXiv:2312.12020`, CC0 1.0):

1. **Numeric Pattern Benchmarks (Examples 1–4)**: exact rational evaluation of every entry of
   Tables 2–5 on genuine `AIFSFinSeq k` carriers, proving non-strong classification in Example 1
   (`ED-S_bv` selects `B₁` while `MD-S_bv` and `NMD-S_bv` select `B₃`) and strong classification
   in Examples 2–4.
2. **Medical and Cancer Diagnosis Benchmarks (Examples 5–6)**: exact rational verification of
   diagnoses across all four patients (`Al`, `Bob`, `Joe`, `Ted`) in Example 5 and both the
   printed (`y₄ = (0.5, 0.5)`) and corrected-data (`y₄ = (0.5, 0.1)`) analyses in Example 6.

## Main declarations

All declarations live in `Papers.arxiv_2312_12020`:
- `ex1Patterns`, `ex1A`, `ex1_spatialSimilarity_B1`–`B3`, `ex1_isRecognizedBy_MD` / `NMD` / `ED`,
  `ex1_not_isStrongClassification`.
- `ex2Patterns`, `ex2A`, `ex2_spatialSimilarity_B1`–`B3`, `ex2_isStrongClassification`.
- `ex3Patterns`, `ex3A`, `ex3_spatialSimilarity_B1`–`B3`, `ex3_isStrongClassification`.
- `ex4Patterns`, `ex4A`, `ex4_spatialSimilarity_B1`–`B3`, `ex4_isStrongClassification`.
- `ex5Diseases`, `ex5A1`–`ex5A4`, `ex5_A1_spatialSimilarity`–`ex5_A4_spatialSimilarity`,
  `ex5_A1_isStrongClassification`–`ex5_A4_isStrongClassification`.
- `ex6States`, `ex6A`, `ex6AAlt`, `ex6_spatialSimilarity`, `ex6Alt_spatialSimilarity`,
  `ex6_isStrongClassification`, `ex6Alt_isStrongClassification`, `ex6_printed_ne_table`.

## Source correspondence

All citations refer to Section 4.1 of `main.tex`
(`arXiv:2312.12020`), under `Papers.arxiv_2312_12020`:
- Example 1 (Table `\label{Example1}`, lines 1078–1171): `ex1Patterns`, `ex1A`,
  `ex1_spatialSimilarity_B1`–`B3`, `ex1_isRecognizedBy_MD` / `NMD` / `ED`,
  `ex1_not_isStrongClassification`.
- Example 2 (Table `\label{Example2}`, lines 1175–1277): `ex2Patterns`, `ex2A`,
  `ex2_spatialSimilarity_B1`–`B3`, `ex2_isStrongClassification`.
- Example 3 (Table `\label{Example3}`, lines 1337–1433): `ex3Patterns`, `ex3A`,
  `ex3_spatialSimilarity_B1`–`B3`, `ex3_isStrongClassification`.
- Example 4 (Table `\label{Example4}`, lines 1491–1580): `ex4Patterns`, `ex4A`,
  `ex4_spatialSimilarity_B1`–`B3`, `ex4_isStrongClassification`.
- Example 5 (Table `\label{Example5}`, lines 1642–1777): `ex5Diseases`, `ex5A1`–`ex5A4`,
  `ex5_A1_isStrongClassification`–`ex5_A4_isStrongClassification`.
- Example 6 (Table `\label{Example6}`, lines 1786–1887): `ex6States`, `ex6A`, `ex6AAlt`,
  `ex6_isStrongClassification`, `ex6Alt_isStrongClassification`, `ex6_printed_ne_table`.

## Formalization Notes

1. **Example 6 data entry (line 1808 vs Table `\label{Example6}`, lines 1874–1878)**: With the
   printed fourth coordinate `(y₄, 0.5, 0.5)` of patient `A`, the exact similarities against
   `B₁`–`B₄` are `MD = (0.89, 0.82, 0.82, 0.81)`, `NMD = (0.885, 0.835, 0.725, 0.805)`, and
   `ED = (0.925, 0.885, 0.835, 0.865)` (`ex6_printed_ne_table`), still yielding strong
   classification to `B₁` (`ex6_isStrongClassification`). Replacing `(y₄, 0.5, 0.5)` by
   `(y₄, 0.5, 0.1)` (`ex6AAlt`, matching the source benchmark dataset) reproduces all 12 entries of
   Table `\label{Example6}` exactly (`ex6Alt_spatialSimilarity`,
   `ex6Alt_isStrongClassification`).
-/

@[expose] public section

namespace Papers.arxiv_2312_12020

section BenchmarkHelpers

private lemma eval_spatialSimilarity_of_pos {k : ℕ} (hk : 0 < k) (y x : PairSeq) :
    spatialSimilarity k y x =
      (1 - (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
        (|novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| +
          |novelDivDiff y j - novelDivDiff x j|),
       1 - (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
        (|novelDivDiff (fun i ↦ (0, (y i).2)) j - novelDivDiff (fun i ↦ (0, (x i).2)) j| +
          |novelDivDiff y j - novelDivDiff x j|),
       1 - (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
        (|novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| +
          |novelDivDiff (fun i ↦ (0, (y i).2)) j - novelDivDiff (fun i ↦ (0, (x i).2)) j|)) := by
  simp only [spatialSimilarity_def, spatialSimMD_def, spatialSimNMD_def, spatialSimED_def,
    spatialDist1_of_pos hk, spatialDist2_of_pos hk, spatialDist3_of_pos hk]

private lemma isStrongClassification_of_tuples {k m : ℕ} {B : Fin m → AIFSFinSeq k}
    {A : AIFSFinSeq k} {i : Fin m} {v : Fin m → ℝ × ℝ × ℝ}
    (hval : ∀ j : Fin m, spatialSimilarity k (B j) A = v j)
    (hED : ∀ j : Fin m, j ≠ i → (v j).2.2 < (v i).2.2)
    (hMD : ∀ j : Fin m, j ≠ i → (v j).1 < (v i).1)
    (hNMD : ∀ j : Fin m, j ≠ i → (v j).2.1 < (v i).2.1) :
    IsStrongClassification B A i := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · simpa only [← spatialSimilarity_snd_snd, hval] using hED j hj
  · simpa only [← spatialSimilarity_fst, hval] using hMD j hj
  · simpa only [← spatialSimilarity_snd_fst, hval] using hNMD j hj

private lemma eval_sim_list (k : ℕ) (hk : 0 < k) {y x : PairSeq} {v : ℝ × ℝ × ℝ}
    (h : (1 - (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
        (|novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| +
          |novelDivDiff y j - novelDivDiff x j|),
       1 - (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
        (|novelDivDiff (fun i ↦ (0, (y i).2)) j - novelDivDiff (fun i ↦ (0, (x i).2)) j| +
          |novelDivDiff y j - novelDivDiff x j|),
       1 - (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
        (|novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| +
          |novelDivDiff (fun i ↦ (0, (y i).2)) j - novelDivDiff (fun i ↦ (0, (x i).2)) j|)) =
      v) : spatialSimilarity k y x = v :=
  (eval_spatialSimilarity_of_pos hk y x).trans h

end BenchmarkHelpers

section Example1

/-- Known pattern `B₁` of Example 1 (`k = 4`). -/
def ex1B1 : AIFSFinSeq 4 :=
  AIFSFinSeq.ofList [(0.5, 0.3), (0.7, 0.0), (0.4, 0.5), (0.7, 0.3)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num)

/-- Known pattern `B₂` of Example 1 (`k = 4`). -/
def ex1B2 : AIFSFinSeq 4 :=
  AIFSFinSeq.ofList [(0.5, 0.2), (0.6, 0.1), (0.2, 0.7), (0.7, 0.3)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num)

/-- Known pattern `B₃` of Example 1 (`k = 4`). -/
def ex1B3 : AIFSFinSeq 4 :=
  AIFSFinSeq.ofList [(0.5, 0.4), (0.7, 0.1), (0.4, 0.6), (0.7, 0.2)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num)

/-- Unknown pattern `A` of Example 1 (`k = 4`). -/
def ex1A : AIFSFinSeq 4 :=
  AIFSFinSeq.ofList [(0.4, 0.3), (0.7, 0.1), (0.3, 0.6), (0.7, 0.3)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num)

/-- Family `B₁, B₂, B₃` of known patterns in Example 1. -/
def ex1Patterns : Fin 3 → AIFSFinSeq 4
  | 0 => ex1B1
  | 1 => ex1B2
  | 2 => ex1B3

@[simp, grind =] lemma ex1Patterns_zero : ex1Patterns 0 = ex1B1 := rfl
@[simp, grind =] lemma ex1Patterns_one : ex1Patterns 1 = ex1B2 := rfl
@[simp, grind =] lemma ex1Patterns_two : ex1Patterns 2 = ex1B3 := rfl

/-- Exact SSM values `(MD, NMD, ED) = (19/20, 77/80, 77/80)` between `B₁` and `A` in Example 1. -/
theorem ex1_spatialSimilarity_B1 :
    spatialSimilarity 4 ex1B1 ex1A = (19 / 20, 77 / 80, 77 / 80) :=
  eval_sim_list 4 (by decide) (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex1B1, ex1A]; norm_num)

/-- Exact SSM values `(MD, NMD, ED) = (37/40, 37/40, 19/20)` between `B₂` and `A` in Example 1. -/
theorem ex1_spatialSimilarity_B2 :
    spatialSimilarity 4 ex1B2 ex1A = (37 / 40, 37 / 40, 19 / 20) :=
  eval_sim_list 4 (by decide) (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex1B2, ex1A]; norm_num)

/-- Exact SSM values `(MD, NMD, ED) = (31/32, 39/40, 153/160)` between `B₃` and `A` in Example 1.
-/
theorem ex1_spatialSimilarity_B3 :
    spatialSimilarity 4 ex1B3 ex1A = (31 / 32, 39 / 40, 153 / 160) :=
  eval_sim_list 4 (by decide) (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex1B3, ex1A]; norm_num)

/-- In Example 1, `MD-S_bv` recognizes `A` as `B₃` (`2 : Fin 3`). -/
theorem ex1_isRecognizedBy_MD : IsRecognizedBy (spatialSimMD 4) ex1Patterns ex1A 2 := by
  intro j hj; simp only [← spatialSimilarity_fst]
  fin_cases j
  · simp [ex1_spatialSimilarity_B1, ex1_spatialSimilarity_B3]; norm_num
  · simp [ex1_spatialSimilarity_B2, ex1_spatialSimilarity_B3]; norm_num
  · exact absurd rfl hj

/-- In Example 1, `NMD-S_bv` recognizes `A` as `B₃` (`2 : Fin 3`). -/
theorem ex1_isRecognizedBy_NMD : IsRecognizedBy (spatialSimNMD 4) ex1Patterns ex1A 2 := by
  intro j hj; simp only [← spatialSimilarity_snd_fst]
  fin_cases j
  · simp [ex1_spatialSimilarity_B1, ex1_spatialSimilarity_B3]; norm_num
  · simp [ex1_spatialSimilarity_B2, ex1_spatialSimilarity_B3]; norm_num
  · exact absurd rfl hj

/-- In Example 1, `ED-S_bv` recognizes `A` as `B₁` (`0 : Fin 3`). -/
theorem ex1_isRecognizedBy_ED : IsRecognizedBy (spatialSimED 4) ex1Patterns ex1A 0 := by
  intro j hj; simp only [← spatialSimilarity_snd_snd]
  fin_cases j
  · exact absurd rfl hj
  · simp [ex1_spatialSimilarity_B2, ex1_spatialSimilarity_B1]; norm_num
  · simp [ex1_spatialSimilarity_B3, ex1_spatialSimilarity_B1]; norm_num

/-- In Example 1, no class is strongly classified because `ED-S_bv` selects `B₁` while `MD-S_bv`
and `NMD-S_bv` select `B₃`. -/
theorem ex1_not_isStrongClassification (i : Fin 3) :
    ¬ IsStrongClassification ex1Patterns ex1A i := fun h ↦ by
  have h0 : i = 0 := h.1.unique ex1_isRecognizedBy_ED
  have h2 : i = 2 := h.2.1.unique ex1_isRecognizedBy_MD
  exact absurd (h0.symm.trans h2) (by decide)

end Example1

section Example2

/-- Known pattern `B₁` of Example 2 (`k = 3`). -/
def ex2B1 : AIFSFinSeq 3 :=
  AIFSFinSeq.ofList [(0.34, 0.34), (0.19, 0.48), (0.02, 0.12)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num)

/-- Known pattern `B₂` of Example 2 (`k = 3`). -/
def ex2B2 : AIFSFinSeq 3 :=
  AIFSFinSeq.ofList [(0.35, 0.33), (0.20, 0.47), (0.00, 0.14)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num)

/-- Known pattern `B₃` of Example 2 (`k = 3`). -/
def ex2B3 : AIFSFinSeq 3 :=
  AIFSFinSeq.ofList [(0.33, 0.35), (0.21, 0.46), (0.01, 0.13)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num)

/-- Unknown pattern `A` of Example 2 (`k = 3`). -/
def ex2A : AIFSFinSeq 3 :=
  AIFSFinSeq.ofList [(0.37, 0.31), (0.23, 0.44), (0.04, 0.10)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num)

/-- Family `B₁, B₂, B₃` of known patterns in Example 2. -/
def ex2Patterns : Fin 3 → AIFSFinSeq 3
  | 0 => ex2B1
  | 1 => ex2B2
  | 2 => ex2B3

@[simp, grind =] lemma ex2Patterns_zero : ex2Patterns 0 = ex2B1 := rfl
@[simp, grind =] lemma ex2Patterns_one : ex2Patterns 1 = ex2B2 := rfl
@[simp, grind =] lemma ex2Patterns_two : ex2Patterns 2 = ex2B3 := rfl

/-- Exact SSM values `(197/200, 197/200, 99/100)` between `B₁` and `A` in Example 2. -/
theorem ex2_spatialSimilarity_B1 :
    spatialSimilarity 3 ex2B1 ex2A = (197 / 200, 197 / 200, 99 / 100) :=
  eval_sim_list 3 (by decide) (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex2B1, ex2A]; norm_num)

/-- Exact SSM values `(99/100, 99/100, 149/150)` between `B₂` and `A` in Example 2. -/
theorem ex2_spatialSimilarity_B2 :
    spatialSimilarity 3 ex2B2 ex2A = (99 / 100, 99 / 100, 149 / 150) :=
  eval_sim_list 3 (by decide) (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex2B2, ex2A]; norm_num)

/-- Exact SSM values `(393/400, 393/400, 593/600)` between `B₃` and `A` in Example 2. -/
theorem ex2_spatialSimilarity_B3 :
    spatialSimilarity 3 ex2B3 ex2A = (393 / 400, 393 / 400, 593 / 600) :=
  eval_sim_list 3 (by decide) (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex2B3, ex2A]; norm_num)

/-- In Example 2, `A` is strongly classified into `B₂` (`1 : Fin 3`). -/
theorem ex2_isStrongClassification : IsStrongClassification ex2Patterns ex2A 1 := by
  let v : Fin 3 → ℝ × ℝ × ℝ
    | 0 => (197 / 200, 197 / 200, 99 / 100)
    | 1 => (99 / 100, 99 / 100, 149 / 150)
    | 2 => (393 / 400, 393 / 400, 593 / 600)
  refine isStrongClassification_of_tuples (v := v) (fun j ↦ ?_) (fun j hj ↦ ?_)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · fin_cases j
    · exact ex2_spatialSimilarity_B1
    · exact ex2_spatialSimilarity_B2
    · exact ex2_spatialSimilarity_B3
  all_goals fin_cases j <;> first | exact absurd rfl hj | norm_num [v]

end Example2

section Example3

/-- Known pattern `B₁` of Example 3 (`k = 3`). -/
def ex3B1 : AIFSFinSeq 3 :=
  AIFSFinSeq.ofList [(1.0, 0.0), (0.8, 0.0), (0.7, 0.1)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num)

/-- Known pattern `B₂` of Example 3 (`k = 3`). -/
def ex3B2 : AIFSFinSeq 3 :=
  AIFSFinSeq.ofList [(0.8, 0.1), (1.0, 0.0), (0.9, 0.0)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num)

/-- Known pattern `B₃` of Example 3 (`k = 3`). -/
def ex3B3 : AIFSFinSeq 3 :=
  AIFSFinSeq.ofList [(0.6, 0.2), (0.8, 0.0), (1.0, 0.0)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num)

/-- Unknown pattern `A` of Example 3 (`k = 3`). -/
def ex3A : AIFSFinSeq 3 :=
  AIFSFinSeq.ofList [(0.5, 0.3), (0.6, 0.2), (0.8, 0.1)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num)

/-- Family `B₁, B₂, B₃` of known patterns in Example 3. -/
def ex3Patterns : Fin 3 → AIFSFinSeq 3
  | 0 => ex3B1
  | 1 => ex3B2
  | 2 => ex3B3

@[simp, grind =] lemma ex3Patterns_zero : ex3Patterns 0 = ex3B1 := rfl
@[simp, grind =] lemma ex3Patterns_one : ex3Patterns 1 = ex3B2 := rfl
@[simp, grind =] lemma ex3Patterns_two : ex3Patterns 2 = ex3B3 := rfl

/-- Exact SSM values `(23/30, 97/120, 103/120)` between `B₁` and `A` in Example 3. -/
theorem ex3_spatialSimilarity_B1 :
    spatialSimilarity 3 ex3B1 ex3A = (23 / 30, 97 / 120, 103 / 120) :=
  eval_sim_list 3 (by decide) (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex3B1, ex3A]; norm_num)

/-- Exact SSM values `(103/120, 107/120, 11/12)` between `B₂` and `A` in Example 3. -/
theorem ex3_spatialSimilarity_B2 :
    spatialSimilarity 3 ex3B2 ex3A = (103 / 120, 107 / 120, 11 / 12) :=
  eval_sim_list 3 (by decide) (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex3B2, ex3A]; norm_num)

/-- Exact SSM values `(113/120, 14/15, 23/24)` between `B₃` and `A` in Example 3. -/
theorem ex3_spatialSimilarity_B3 :
    spatialSimilarity 3 ex3B3 ex3A = (113 / 120, 14 / 15, 23 / 24) :=
  eval_sim_list 3 (by decide) (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex3B3, ex3A]; norm_num)

/-- In Example 3, `A` is strongly classified into `B₃` (`2 : Fin 3`). -/
theorem ex3_isStrongClassification : IsStrongClassification ex3Patterns ex3A 2 := by
  let v : Fin 3 → ℝ × ℝ × ℝ
    | 0 => (23 / 30, 97 / 120, 103 / 120)
    | 1 => (103 / 120, 107 / 120, 11 / 12)
    | 2 => (113 / 120, 14 / 15, 23 / 24)
  refine isStrongClassification_of_tuples (v := v) (fun j ↦ ?_) (fun j hj ↦ ?_)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · fin_cases j
    · exact ex3_spatialSimilarity_B1
    · exact ex3_spatialSimilarity_B2
    · exact ex3_spatialSimilarity_B3
  all_goals fin_cases j <;> first | exact absurd rfl hj | norm_num [v]

end Example3

section Example4

/-- Known pattern `B₁` of Example 4 (`k = 6`). -/
def ex4B1 : AIFSFinSeq 6 :=
  AIFSFinSeq.ofList
    [(0.94, 0.00), (0.88, 0.00), (0.82, 0.00), (0.78, 0.02), (0.75, 0.05), (0.72, 0.08)] (by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- Known pattern `B₂` of Example 4 (`k = 6`). -/
def ex4B2 : AIFSFinSeq 6 :=
  AIFSFinSeq.ofList
    [(0.86, 0.07), (0.92, 0.04), (0.98, 0.01), (0.98, 0.00), (0.95, 0.00), (0.92, 0.00)] (by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- Known pattern `B₃` of Example 4 (`k = 6`). -/
def ex4B3 : AIFSFinSeq 6 :=
  AIFSFinSeq.ofList
    [(0.66, 0.14), (0.72, 0.08), (0.78, 0.02), (0.84, 0.00), (0.90, 0.00), (0.96, 0.00)] (by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- Unknown pattern `A` of Example 4 (`k = 6`). -/
def ex4A : AIFSFinSeq 6 :=
  AIFSFinSeq.ofList
    [(0.53, 0.27), (0.56, 0.24), (0.59, 0.21), (0.64, 0.18), (0.70, 0.15), (0.76, 0.12)] (by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- Family `B₁, B₂, B₃` of known patterns in Example 4. -/
def ex4Patterns : Fin 3 → AIFSFinSeq 6
  | 0 => ex4B1
  | 1 => ex4B2
  | 2 => ex4B3

@[simp, grind =] lemma ex4Patterns_zero : ex4Patterns 0 = ex4B1 := rfl
@[simp, grind =] lemma ex4Patterns_one : ex4Patterns 1 = ex4B2 := rfl
@[simp, grind =] lemma ex4Patterns_two : ex4Patterns 2 = ex4B3 := rfl

/-- Exact SSM values `(363/400, 369/400, 283/300)` between `B₁` and `A` in Example 4. -/
theorem ex4_spatialSimilarity_B1 :
    spatialSimilarity 6 ex4B1 ex4A = (363 / 400, 369 / 400, 283 / 300) :=
  eval_sim_list 6 (by decide) (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex4B1, ex4A]; norm_num)

/-- Exact SSM values `(281/300, 1141/1200, 77/80)` between `B₂` and `A` in Example 4. -/
theorem ex4_spatialSimilarity_B2 :
    spatialSimilarity 6 ex4B2 ex4A = (281 / 300, 1141 / 1200, 77 / 80) :=
  eval_sim_list 6 (by decide) (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex4B2, ex4A]; norm_num)

/-- Exact SSM values `(73/75, 233/240, 1177/1200)` between `B₃` and `A` in Example 4. -/
theorem ex4_spatialSimilarity_B3 :
    spatialSimilarity 6 ex4B3 ex4A = (73 / 75, 233 / 240, 1177 / 1200) :=
  eval_sim_list 6 (by decide) (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex4B3, ex4A]; norm_num)

/-- In Example 4, `A` is strongly classified into `B₃` (`2 : Fin 3`). -/
theorem ex4_isStrongClassification : IsStrongClassification ex4Patterns ex4A 2 := by
  let v : Fin 3 → ℝ × ℝ × ℝ
    | 0 => (363 / 400, 369 / 400, 283 / 300)
    | 1 => (281 / 300, 1141 / 1200, 77 / 80)
    | 2 => (73 / 75, 233 / 240, 1177 / 1200)
  refine isStrongClassification_of_tuples (v := v) (fun j ↦ ?_) (fun j hj ↦ ?_)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · fin_cases j
    · exact ex4_spatialSimilarity_B1
    · exact ex4_spatialSimilarity_B2
    · exact ex4_spatialSimilarity_B3
  all_goals fin_cases j <;> first | exact absurd rfl hj | norm_num [v]

end Example4

/-! ### 4. Medical Diagnosis Benchmark (Example 5) -/

section Example5

/-- Disease `B₁` (Viral Fever) in Example 5 (`k = 5`). -/
def ex5B1 : AIFSFinSeq 5 :=
  AIFSFinSeq.ofList [(0.4, 0.0), (0.3, 0.5), (0.1, 0.7), (0.4, 0.3), (0.1, 0.7)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- Disease `B₂` (Malaria) in Example 5 (`k = 5`). -/
def ex5B2 : AIFSFinSeq 5 :=
  AIFSFinSeq.ofList [(0.7, 0.0), (0.2, 0.6), (0.0, 0.9), (0.7, 0.0), (0.1, 0.8)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- Disease `B₃` (Typhoid) in Example 5 (`k = 5`). -/
def ex5B3 : AIFSFinSeq 5 :=
  AIFSFinSeq.ofList [(0.3, 0.3), (0.6, 0.1), (0.2, 0.7), (0.2, 0.6), (0.1, 0.9)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- Disease `B₄` (Stomach Problem) in Example 5 (`k = 5`). -/
def ex5B4 : AIFSFinSeq 5 :=
  AIFSFinSeq.ofList [(0.1, 0.7), (0.2, 0.4), (0.8, 0.0), (0.2, 0.7), (0.2, 0.7)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- Disease `B₅` (Heart Problem) in Example 5 (`k = 5`). -/
def ex5B5 : AIFSFinSeq 5 :=
  AIFSFinSeq.ofList [(0.1, 0.8), (0.0, 0.8), (0.2, 0.8), (0.2, 0.8), (0.8, 0.1)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- Family `B₁, …, B₅` of known diseases in Example 5. -/
def ex5Diseases : Fin 5 → AIFSFinSeq 5
  | 0 => ex5B1
  | 1 => ex5B2
  | 2 => ex5B3
  | 3 => ex5B4
  | 4 => ex5B5

@[simp, grind =] lemma ex5Diseases_zero : ex5Diseases 0 = ex5B1 := rfl
@[simp, grind =] lemma ex5Diseases_one : ex5Diseases 1 = ex5B2 := rfl
@[simp, grind =] lemma ex5Diseases_two : ex5Diseases 2 = ex5B3 := rfl
@[simp, grind =] lemma ex5Diseases_three : ex5Diseases 3 = ex5B4 := rfl
@[simp, grind =] lemma ex5Diseases_four : ex5Diseases 4 = ex5B5 := rfl

/-- Patient `A₁` (Al) in Example 5 (`k = 5`). -/
def ex5A1 : AIFSFinSeq 5 :=
  AIFSFinSeq.ofList [(0.8, 0.1), (0.6, 0.1), (0.2, 0.8), (0.6, 0.1), (0.1, 0.6)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- Patient `A₂` (Bob) in Example 5 (`k = 5`). -/
def ex5A2 : AIFSFinSeq 5 :=
  AIFSFinSeq.ofList [(0.0, 0.8), (0.4, 0.4), (0.6, 0.1), (0.1, 0.7), (0.1, 0.8)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- Patient `A₃` (Joe) in Example 5 (`k = 5`). -/
def ex5A3 : AIFSFinSeq 5 :=
  AIFSFinSeq.ofList [(0.8, 0.1), (0.8, 0.1), (0.0, 0.6), (0.2, 0.7), (0.0, 0.5)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- Patient `A₄` (Ted) in Example 5 (`k = 5`). -/
def ex5A4 : AIFSFinSeq 5 :=
  AIFSFinSeq.ofList [(0.6, 0.1), (0.5, 0.4), (0.3, 0.4), (0.7, 0.2), (0.3, 0.4)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- Exact SSM table for patient `A₁` (Al) across all five diseases in Example 5. -/
theorem ex5_A1_spatialSimilarity :
    spatialSimilarity 5 ex5B1 ex5A1 = (169 / 200, 41 / 50, 7 / 8) ∧
    spatialSimilarity 5 ex5B2 ex5A1 = (83 / 100, 4 / 5, 87 / 100) ∧
    spatialSimilarity 5 ex5B3 ex5A1 = (151 / 200, 39 / 50, 169 / 200) ∧
    spatialSimilarity 5 ex5B4 ex5A1 = (91 / 200, 87 / 200, 63 / 100) ∧
    spatialSimilarity 5 ex5B5 ex5A1 = (109 / 200, 21 / 40, 69 / 100) := by
  refine ⟨eval_sim_list 5 (by decide) ?_, eval_sim_list 5 (by decide) ?_,
    eval_sim_list 5 (by decide) ?_, eval_sim_list 5 (by decide) ?_,
    eval_sim_list 5 (by decide) ?_⟩ <;>
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex5B1, ex5B2, ex5B3, ex5B4, ex5B5, ex5A1]
    norm_num

/-- Exact SSM table for patient `A₂` (Bob) across all five diseases in Example 5. -/
theorem ex5_A2_spatialSimilarity :
    spatialSimilarity 5 ex5B1 ex5A2 = (117 / 200, 53 / 100, 141 / 200) ∧
    spatialSimilarity 5 ex5B2 ex5A2 = (39 / 100, 7 / 20, 29 / 50) ∧
    spatialSimilarity 5 ex5B3 ex5A2 = (143 / 200, 67 / 100, 159 / 200) ∧
    spatialSimilarity 5 ex5B4 ex5A2 = (177 / 200, 181 / 200, 93 / 100) ∧
    spatialSimilarity 5 ex5B5 ex5A2 = (29 / 40, 141 / 200, 81 / 100) := by
  refine ⟨eval_sim_list 5 (by decide) ?_, eval_sim_list 5 (by decide) ?_,
    eval_sim_list 5 (by decide) ?_, eval_sim_list 5 (by decide) ?_,
    eval_sim_list 5 (by decide) ?_⟩ <;>
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex5B1, ex5B2, ex5B3, ex5B4, ex5B5, ex5A2]
    norm_num

/-- Exact SSM table for patient `A₃` (Joe) across all five diseases in Example 5. -/
theorem ex5_A3_spatialSimilarity :
    spatialSimilarity 5 ex5B1 ex5A3 = (39 / 50, 149 / 200, 167 / 200) ∧
    spatialSimilarity 5 ex5B2 ex5A3 = (131 / 200, 123 / 200, 3 / 4) ∧
    spatialSimilarity 5 ex5B3 ex5A3 = (83 / 100, 169 / 200, 173 / 200) ∧
    spatialSimilarity 5 ex5B4 ex5A3 = (57 / 100, 3 / 5, 71 / 100) ∧
    spatialSimilarity 5 ex5B5 ex5A3 = (16 / 25, 69 / 100, 77 / 100) := by
  refine ⟨eval_sim_list 5 (by decide) ?_, eval_sim_list 5 (by decide) ?_,
    eval_sim_list 5 (by decide) ?_, eval_sim_list 5 (by decide) ?_,
    eval_sim_list 5 (by decide) ?_⟩ <;>
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex5B1, ex5B2, ex5B3, ex5B4, ex5B5, ex5A3]
    norm_num

/-- Exact SSM table for patient `A₄` (Ted) across all five diseases in Example 5. -/
theorem ex5_A4_spatialSimilarity :
    spatialSimilarity 5 ex5B1 ex5A4 = (189 / 200, 23 / 25, 187 / 200) ∧
    spatialSimilarity 5 ex5B2 ex5A4 = (4 / 5, 3 / 4, 17 / 20) ∧
    spatialSimilarity 5 ex5B3 ex5A4 = (31 / 40, 39 / 50, 169 / 200) ∧
    spatialSimilarity 5 ex5B4 ex5A4 = (23 / 40, 117 / 200, 18 / 25) ∧
    spatialSimilarity 5 ex5B5 ex5A4 = (133 / 200, 27 / 40, 39 / 50) := by
  refine ⟨eval_sim_list 5 (by decide) ?_, eval_sim_list 5 (by decide) ?_,
    eval_sim_list 5 (by decide) ?_, eval_sim_list 5 (by decide) ?_,
    eval_sim_list 5 (by decide) ?_⟩ <;>
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex5B1, ex5B2, ex5B3, ex5B4, ex5B5, ex5A4]
    norm_num

/-- In Example 5, patient `A₁` (Al) is strongly classified as `B₁` (Viral Fever, `0 : Fin 5`). -/
theorem ex5_A1_isStrongClassification : IsStrongClassification ex5Diseases ex5A1 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ex5_A1_spatialSimilarity
  let v : Fin 5 → ℝ × ℝ × ℝ
    | 0 => (169 / 200, 41 / 50, 7 / 8)
    | 1 => (83 / 100, 4 / 5, 87 / 100)
    | 2 => (151 / 200, 39 / 50, 169 / 200)
    | 3 => (91 / 200, 87 / 200, 63 / 100)
    | 4 => (109 / 200, 21 / 40, 69 / 100)
  refine isStrongClassification_of_tuples (v := v) (fun j ↦ ?_) (fun j hj ↦ ?_)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · fin_cases j <;> assumption
  all_goals fin_cases j <;> first | exact absurd rfl hj | norm_num [v]

/-- In Example 5, patient `A₂` (Bob) is strongly classified as `B₄` (Stomach Problem, `3 : Fin 5`).
-/
theorem ex5_A2_isStrongClassification : IsStrongClassification ex5Diseases ex5A2 3 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ex5_A2_spatialSimilarity
  let v : Fin 5 → ℝ × ℝ × ℝ
    | 0 => (117 / 200, 53 / 100, 141 / 200)
    | 1 => (39 / 100, 7 / 20, 29 / 50)
    | 2 => (143 / 200, 67 / 100, 159 / 200)
    | 3 => (177 / 200, 181 / 200, 93 / 100)
    | 4 => (29 / 40, 141 / 200, 81 / 100)
  refine isStrongClassification_of_tuples (v := v) (fun j ↦ ?_) (fun j hj ↦ ?_)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · fin_cases j <;> assumption
  all_goals fin_cases j <;> first | exact absurd rfl hj | norm_num [v]

/-- In Example 5, patient `A₃` (Joe) is strongly classified as `B₃` (Typhoid, `2 : Fin 5`). -/
theorem ex5_A3_isStrongClassification : IsStrongClassification ex5Diseases ex5A3 2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ex5_A3_spatialSimilarity
  let v : Fin 5 → ℝ × ℝ × ℝ
    | 0 => (39 / 50, 149 / 200, 167 / 200)
    | 1 => (131 / 200, 123 / 200, 3 / 4)
    | 2 => (83 / 100, 169 / 200, 173 / 200)
    | 3 => (57 / 100, 3 / 5, 71 / 100)
    | 4 => (16 / 25, 69 / 100, 77 / 100)
  refine isStrongClassification_of_tuples (v := v) (fun j ↦ ?_) (fun j hj ↦ ?_)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · fin_cases j <;> assumption
  all_goals fin_cases j <;> first | exact absurd rfl hj | norm_num [v]

/-- In Example 5, patient `A₄` (Ted) is strongly classified as `B₁` (Viral Fever, `0 : Fin 5`). -/
theorem ex5_A4_isStrongClassification : IsStrongClassification ex5Diseases ex5A4 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ex5_A4_spatialSimilarity
  let v : Fin 5 → ℝ × ℝ × ℝ
    | 0 => (189 / 200, 23 / 25, 187 / 200)
    | 1 => (4 / 5, 3 / 4, 17 / 20)
    | 2 => (31 / 40, 39 / 50, 169 / 200)
    | 3 => (23 / 40, 117 / 200, 18 / 25)
    | 4 => (133 / 200, 27 / 40, 39 / 50)
  refine isStrongClassification_of_tuples (v := v) (fun j ↦ ?_) (fun j hj ↦ ?_)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · fin_cases j <;> assumption
  all_goals fin_cases j <;> first | exact absurd rfl hj | norm_num [v]

end Example5

/-! ### 5. Cancer Diagnosis Benchmark (Example 6) -/

section Example6

/-- State `B₁` (Metastasis) in Example 6 (`k = 5`). -/
def ex6B1 : AIFSFinSeq 5 :=
  AIFSFinSeq.ofList [(0.4, 0.4), (0.3, 0.3), (0.5, 0.1), (0.5, 0.2), (0.6, 0.2)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- State `B₂` (Recurrence) in Example 6 (`k = 5`). -/
def ex6B2 : AIFSFinSeq 5 :=
  AIFSFinSeq.ofList [(0.2, 0.6), (0.3, 0.5), (0.2, 0.3), (0.7, 0.1), (0.8, 0.0)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- State `B₃` (Bad) in Example 6 (`k = 5`). -/
def ex6B3 : AIFSFinSeq 5 :=
  AIFSFinSeq.ofList [(0.1, 0.9), (0.0, 0.1), (0.2, 0.7), (0.1, 0.8), (0.2, 0.8)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- State `B₄` (Well) in Example 6 (`k = 5`). -/
def ex6B4 : AIFSFinSeq 5 :=
  AIFSFinSeq.ofList [(0.8, 0.2), (0.9, 0.0), (1.0, 0.0), (0.7, 0.2), (0.6, 0.4)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- Family `B₁, B₂, B₃, B₄` of known cancer states in Example 6. -/
def ex6States : Fin 4 → AIFSFinSeq 5
  | 0 => ex6B1
  | 1 => ex6B2
  | 2 => ex6B3
  | 3 => ex6B4

@[simp, grind =] lemma ex6States_zero : ex6States 0 = ex6B1 := rfl
@[simp, grind =] lemma ex6States_one : ex6States 1 = ex6B2 := rfl
@[simp, grind =] lemma ex6States_two : ex6States 2 = ex6B3 := rfl
@[simp, grind =] lemma ex6States_three : ex6States 3 = ex6B4 := rfl

/-- Printed patient pattern `A` of Example 6 (`k = 5`) with `y₄ = (0.5, 0.5)`. -/
def ex6A : AIFSFinSeq 5 :=
  AIFSFinSeq.ofList [(0.3, 0.5), (0.4, 0.4), (0.6, 0.2), (0.5, 0.5), (0.9, 0.0)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- Corrected-data patient pattern `A'` of Example 6 (`k = 5`) with `y₄ = (0.5, 0.1)`, matching all
12 entries of Table `\label{Example6}`. -/
def ex6AAlt : AIFSFinSeq 5 :=
  AIFSFinSeq.ofList [(0.3, 0.5), (0.4, 0.4), (0.6, 0.2), (0.5, 0.1), (0.9, 0.0)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-- Exact SSM values for printed `ex6A` across all four states `B₁, …, B₄` in Example 6. -/
theorem ex6_spatialSimilarity :
    spatialSimilarity 5 ex6B1 ex6A = (89 / 100, 177 / 200, 37 / 40) ∧
    spatialSimilarity 5 ex6B2 ex6A = (41 / 50, 167 / 200, 177 / 200) ∧
    spatialSimilarity 5 ex6B3 ex6A = (41 / 50, 29 / 40, 167 / 200) ∧
    spatialSimilarity 5 ex6B4 ex6A = (81 / 100, 161 / 200, 173 / 200) := by
  refine ⟨eval_sim_list 5 (by decide) ?_, eval_sim_list 5 (by decide) ?_,
    eval_sim_list 5 (by decide) ?_, eval_sim_list 5 (by decide) ?_⟩ <;>
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex6B1, ex6B2, ex6B3, ex6B4, ex6A]
    norm_num

/-- Printed patient `ex6A` is still strongly classified into state `B₁` (Metastasis, `0 : Fin 4`).
-/
theorem ex6_isStrongClassification : IsStrongClassification ex6States ex6A 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := ex6_spatialSimilarity
  let v : Fin 4 → ℝ × ℝ × ℝ
    | 0 => (89 / 100, 177 / 200, 37 / 40)
    | 1 => (41 / 50, 167 / 200, 177 / 200)
    | 2 => (41 / 50, 29 / 40, 167 / 200)
    | 3 => (81 / 100, 161 / 200, 173 / 200)
  refine isStrongClassification_of_tuples (v := v) (fun j ↦ ?_) (fun j hj ↦ ?_)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · fin_cases j <;> assumption
  all_goals fin_cases j <;> first | exact absurd rfl hj | norm_num [v]

/-- Exact SSM values for `ex6AAlt` (`y₄ = (0.5, 0.1)`) matching all 12 entries of Table
`\label{Example6}` (`0.92, 0.86, 0.84, 0.81`; `0.935, 0.915, 0.765, 0.815`;
`0.945, 0.925, 0.855, 0.875`). -/
theorem ex6Alt_spatialSimilarity :
    spatialSimilarity 5 ex6B1 ex6AAlt = (23 / 25, 187 / 200, 189 / 200) ∧
    spatialSimilarity 5 ex6B2 ex6AAlt = (43 / 50, 183 / 200, 37 / 40) ∧
    spatialSimilarity 5 ex6B3 ex6AAlt = (21 / 25, 153 / 200, 171 / 200) ∧
    spatialSimilarity 5 ex6B4 ex6AAlt = (81 / 100, 163 / 200, 7 / 8) := by
  refine ⟨eval_sim_list 5 (by decide) ?_, eval_sim_list 5 (by decide) ?_,
    eval_sim_list 5 (by decide) ?_, eval_sim_list 5 (by decide) ?_⟩ <;>
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      novelDivDiff_zero_idx, novelDivDiff_succ_idx, ex6B1, ex6B2, ex6B3, ex6B4, ex6AAlt]
    norm_num

/-- Corrected-data patient `ex6AAlt` is strongly classified into state `B₁` (Metastasis,
`0 : Fin 4`). -/
theorem ex6Alt_isStrongClassification : IsStrongClassification ex6States ex6AAlt 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := ex6Alt_spatialSimilarity
  let v : Fin 4 → ℝ × ℝ × ℝ
    | 0 => (23 / 25, 187 / 200, 189 / 200)
    | 1 => (43 / 50, 183 / 200, 37 / 40)
    | 2 => (21 / 25, 153 / 200, 171 / 200)
    | 3 => (81 / 100, 163 / 200, 7 / 8)
  refine isStrongClassification_of_tuples (v := v) (fun j ↦ ?_) (fun j hj ↦ ?_)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · fin_cases j <;> assumption
  all_goals fin_cases j <;> first | exact absurd rfl hj | norm_num [v]

/-- Discrepancy witness for Example 6: for the printed patient `ex6A` with `y₄ = (0.5, 0.5)`,
`spatialSimMD 5 ex6B1 ex6A = 89 / 100 ≠ 92 / 100`, whereas
`spatialSimMD 5 ex6B1 ex6AAlt = 92 / 100`. -/
theorem ex6_printed_ne_table :
    spatialSimMD 5 ex6B1 ex6A ≠ 92 / 100 ∧ spatialSimMD 5 ex6B1 ex6AAlt = 92 / 100 := by
  have h1 : spatialSimMD 5 ex6B1 ex6A = 89 / 100 := by
    simpa only [spatialSimilarity_fst] using congr_arg Prod.fst ex6_spatialSimilarity.1
  have h2 : spatialSimMD 5 ex6B1 ex6AAlt = 23 / 25 := by
    simpa only [spatialSimilarity_fst] using congr_arg Prod.fst ex6Alt_spatialSimilarity.1
  rw [h1, h2]; constructor <;> norm_num

end Example6

end Papers.arxiv_2312_12020
