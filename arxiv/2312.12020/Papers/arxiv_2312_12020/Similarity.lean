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

public import Papers.arxiv_2312_12020.Completeness

/-!
# Spatial Similarity Measure, Completeness, and Strong Classification

This module formalizes the Spatial Similarity Measure (SSM), SSM completeness, and Strong
Classification from Sections 3.2 and 4 of Q. M. Danish Lohani, Ashutosh Tiwari, and Mohd Shoaib
Khan, *Spatial Metric Space for Pattern Recognition Problems* (`arXiv:2312.12020`, CC0 1.0):

1. **Spatial Similarity Measure (`SSM`)**: the three complementary branches `spatialSimMD`
   (`MD-S_bv = 1 - D₁`), `spatialSimNMD` (`NMD-S_bv = 1 - D₂`), and `spatialSimED`
   (`ED-S_bv = 1 - D₃`), bundled as `spatialSimilarity`, with symmetry, identity-on-diagonal,
   sharp lower bounds `(3 - 2k) / (4k)` on `MD`/`NMD` and `1 / (2k)` on `ED`, `[0, 1]`-valued
   `normSpatialSimMD`/`NMD`, and completeness of `(AIFSFinSeq k, SSM)` (for the `k = 1` vs `k ≥ 2`
   `IsAIFSSimilarity`/`IsAIFSDistance`/`IsBoundedMetric` classification, see `SimilarityAxioms`).
2. **Strong Classification**: strict-maximizer pattern recognition (`IsRecognizedBy`) and
   three-branch unanimous verification (`IsStrongClassification`), with uniqueness and invariance
   under the `[0, 1]`-rescaling of `MD`/`NMD`.

## Main declarations

All declarations live in `Papers.arxiv_2312_12020`:
- `spatialSimMD`, `spatialSimNMD`, `spatialSimED`, `spatialSimilarity`, `spatialSimMD_ge_sharp`,
  `spatialSimNMD_ge_sharp`, `spatialSimED_ge_sharp`, `spatialSimED_nonneg`,
  `spatialSimMD_nonneg_of_k_eq_one`, `spatialSimNMD_nonneg_of_k_eq_one`,
  `exists_spatialSimMD_lt_zero`, `exists_spatialSimNMD_lt_zero`.
- `normSpatialSimMD`, `normSpatialSimNMD`, `normSpatialSimMD_nonneg`, `normSpatialSimNMD_nonneg`.
- `spatialSimMD_tendsto_one_iff` / `NMD` / `ED`, `spatialSimilarity_tendsto_one_iff`,
  `complete_spatialSimMD` / `NMD` / `ED`, `complete_spatialSimilarity`.
- `IsRecognizedBy`, `IsRecognizedBy.unique`, `IsStrongClassification`,
  `IsStrongClassification.unique`, `isRecognizedBy_normSpatialSimMD_iff` / `NMD`.

## Source correspondence

All citations refer to `main.tex` (`arXiv:2312.12020`), under
`Papers.arxiv_2312_12020`:
- Spatial Similarity Measure and completeness (lines 1004–1046): `spatialSimMD`,
  `spatialSimNMD`, `spatialSimED`, `spatialSimilarity`, `normSpatialSimMD`, `normSpatialSimNMD`,
  `complete_spatialSimMD` / `NMD` / `ED`, `complete_spatialSimilarity`.
- Strong Classification definition (Section 4, lines 1061–1063):
  `IsRecognizedBy`, `IsStrongClassification`.

## Formalization Notes

1. **Spatial Similarity Measure bounds (lines 1004–1046)**: Because `D₁, D₂` attain
   `(6k - 3) / (4k) > 1` on `AIFSFinSeq k` for `k ≥ 2`, `MD-S_bv` and `NMD-S_bv` have exact
   attained minimum `(3 - 2k) / (4k) < 0` for `k ≥ 2` (`exists_spatialSimMD_lt_zero`,
   `exists_spatialSimNMD_lt_zero`), while `ED-S_bv` always stays in `[1 / (2k), 1]`, and the
   rescaled measures `normSpatialSimMD`/`normSpatialSimNMD` preserve all `IsRecognizedBy` rankings
   for `0 < k` (`isRecognizedBy_normSpatialSimMD_iff` / `NMD`).
-/

@[expose] public section

namespace Papers.arxiv_2312_12020

/-! ### 1. Spatial Similarity Measure (`SSM`) -/

section SpatialSimilarity

/-- Membership dominant spatial similarity measure `MD-S_bv = 1 - D₁`. -/
noncomputable def spatialSimMD (k : ℕ) (y x : PairSeq) : ℝ := 1 - spatialDist1 k y x

/-- Non-membership dominant spatial similarity measure `NMD-S_bv = 1 - D₂`. -/
noncomputable def spatialSimNMD (k : ℕ) (y x : PairSeq) : ℝ := 1 - spatialDist2 k y x

/-- Equidominant spatial similarity measure `ED-S_bv = 1 - D₃`. -/
noncomputable def spatialSimED (k : ℕ) (y x : PairSeq) : ℝ := 1 - spatialDist3 k y x

/-- The three-branched Spatial Similarity Measure `SSM = (MD-S_bv, NMD-S_bv, ED-S_bv)`. -/
noncomputable def spatialSimilarity (k : ℕ) (y x : PairSeq) : ℝ × ℝ × ℝ :=
  (spatialSimMD k y x, spatialSimNMD k y x, spatialSimED k y x)

lemma spatialSimMD_def (k : ℕ) (y x : PairSeq) :
    spatialSimMD k y x = 1 - spatialDist1 k y x := rfl
lemma spatialSimNMD_def (k : ℕ) (y x : PairSeq) :
    spatialSimNMD k y x = 1 - spatialDist2 k y x := rfl
lemma spatialSimED_def (k : ℕ) (y x : PairSeq) :
    spatialSimED k y x = 1 - spatialDist3 k y x := rfl
lemma spatialSimilarity_def (k : ℕ) (y x : PairSeq) :
    spatialSimilarity k y x = (spatialSimMD k y x, spatialSimNMD k y x, spatialSimED k y x) := rfl

@[simp, grind =] lemma spatialSimilarity_fst (k : ℕ) (y x : PairSeq) :
    (spatialSimilarity k y x).1 = spatialSimMD k y x := rfl
@[simp, grind =] lemma spatialSimilarity_snd_fst (k : ℕ) (y x : PairSeq) :
    (spatialSimilarity k y x).2.1 = spatialSimNMD k y x := rfl
@[simp, grind =] lemma spatialSimilarity_snd_snd (k : ℕ) (y x : PairSeq) :
    (spatialSimilarity k y x).2.2 = spatialSimED k y x := rfl

@[simp, grind =] lemma spatialSimMD_zero_left (y x : PairSeq) : spatialSimMD 0 y x = 1 := by
  simp [spatialSimMD_def]
@[simp, grind =] lemma spatialSimNMD_zero_left (y x : PairSeq) : spatialSimNMD 0 y x = 1 := by
  simp [spatialSimNMD_def]
@[simp, grind =] lemma spatialSimED_zero_left (y x : PairSeq) : spatialSimED 0 y x = 1 := by
  simp [spatialSimED_def]
@[simp, grind =] lemma spatialSimilarity_zero_left (y x : PairSeq) :
    spatialSimilarity 0 y x = (1, 1, 1) := by
  simp [spatialSimilarity_def]

@[simp, grind =] theorem spatialSimMD_self (k : ℕ) (y : PairSeq) : spatialSimMD k y y = 1 := by
  simp [spatialSimMD_def]
@[simp, grind =] theorem spatialSimNMD_self (k : ℕ) (y : PairSeq) : spatialSimNMD k y y = 1 := by
  simp [spatialSimNMD_def]
@[simp, grind =] theorem spatialSimED_self (k : ℕ) (y : PairSeq) : spatialSimED k y y = 1 := by
  simp [spatialSimED_def]
@[simp, grind =] theorem spatialSimilarity_self (k : ℕ) (y : PairSeq) :
    spatialSimilarity k y y = (1, 1, 1) := by
  simp [spatialSimilarity_def]

/-- Symmetry of `spatialSimMD`. -/
theorem spatialSimMD_symm (k : ℕ) (y x : PairSeq) : spatialSimMD k y x = spatialSimMD k x y := by
  rw [spatialSimMD_def, spatialSimMD_def, spatialDist1_symm]
/-- Symmetry of `spatialSimNMD`. -/
theorem spatialSimNMD_symm (k : ℕ) (y x : PairSeq) : spatialSimNMD k y x = spatialSimNMD k x y := by
  rw [spatialSimNMD_def, spatialSimNMD_def, spatialDist2_symm]
/-- Symmetry of `spatialSimED`. -/
theorem spatialSimED_symm (k : ℕ) (y x : PairSeq) : spatialSimED k y x = spatialSimED k x y := by
  rw [spatialSimED_def, spatialSimED_def, spatialDist3_symm]
/-- Symmetry of the three-branched `spatialSimilarity`. -/
theorem spatialSimilarity_symm (k : ℕ) (y x : PairSeq) :
    spatialSimilarity k y x = spatialSimilarity k x y := by
  rw [spatialSimilarity_def, spatialSimilarity_def, spatialSimMD_symm, spatialSimNMD_symm,
    spatialSimED_symm]

/-- Coordinate-swap duality `spatialSimNMD k y x = spatialSimMD k (swap ∘ y) (swap ∘ x)`. -/
theorem spatialSimNMD_eq_spatialSimMD_swap (k : ℕ) (y x : PairSeq) :
    spatialSimNMD k y x = spatialSimMD k (fun i ↦ (y i).swap) (fun i ↦ (x i).swap) := by
  rw [spatialSimNMD_def, spatialSimMD_def, spatialDist2_eq_spatialDist1_swap]

/-- Upper bound `spatialSimMD k y x ≤ 1`. -/
theorem spatialSimMD_le_one (k : ℕ) (y x : PairSeq) : spatialSimMD k y x ≤ 1 := by
  rw [spatialSimMD_def]; linarith [spatialDist1_nonneg k y x]
/-- Upper bound `spatialSimNMD k y x ≤ 1`. -/
theorem spatialSimNMD_le_one (k : ℕ) (y x : PairSeq) : spatialSimNMD k y x ≤ 1 := by
  rw [spatialSimNMD_def]; linarith [spatialDist2_nonneg k y x]
/-- Upper bound `spatialSimED k y x ≤ 1`. -/
theorem spatialSimED_le_one (k : ℕ) (y x : PairSeq) : spatialSimED k y x ≤ 1 := by
  rw [spatialSimED_def]; linarith [spatialDist3_nonneg k y x]

/-- `spatialSimMD k y x = 1` on `FinSupportPairSeq k` iff `y = x`. -/
theorem spatialSimMD_eq_one_iff {k : ℕ} (y x : FinSupportPairSeq k) :
    spatialSimMD k y x = 1 ↔ y = x := by
  rw [spatialSimMD_def, sub_eq_self, spatialDist1_eq_zero_iff]
/-- `spatialSimNMD k y x = 1` on `FinSupportPairSeq k` iff `y = x`. -/
theorem spatialSimNMD_eq_one_iff {k : ℕ} (y x : FinSupportPairSeq k) :
    spatialSimNMD k y x = 1 ↔ y = x := by
  rw [spatialSimNMD_def, sub_eq_self, spatialDist2_eq_zero_iff]
/-- `spatialSimED k y x = 1` on `FinSupportPairSeq k` iff `y = x`. -/
theorem spatialSimED_eq_one_iff {k : ℕ} (y x : FinSupportPairSeq k) :
    spatialSimED k y x = 1 ↔ y = x := by
  rw [spatialSimED_def, sub_eq_self, spatialDist3_eq_zero_iff]

/-- `spatialSimMD k y x = 1` on `AIFSFinSeq k` iff `y = x`. -/
theorem spatialSimMD_aifs_eq_one_iff {k : ℕ} (y x : AIFSFinSeq k) :
    spatialSimMD k y x = 1 ↔ y = x := by
  rw [spatialSimMD_def, sub_eq_self, spatialDist1_aifs_eq_zero_iff]
/-- `spatialSimNMD k y x = 1` on `AIFSFinSeq k` iff `y = x`. -/
theorem spatialSimNMD_aifs_eq_one_iff {k : ℕ} (y x : AIFSFinSeq k) :
    spatialSimNMD k y x = 1 ↔ y = x := by
  rw [spatialSimNMD_def, sub_eq_self, spatialDist2_aifs_eq_zero_iff]
/-- `spatialSimED k y x = 1` on `AIFSFinSeq k` iff `y = x`. -/
theorem spatialSimED_aifs_eq_one_iff {k : ℕ} (y x : AIFSFinSeq k) :
    spatialSimED k y x = 1 ↔ y = x := by
  rw [spatialSimED_def, sub_eq_self, spatialDist3_aifs_eq_zero_iff]

/-- Sharp lower bound `(3 - 2 * k) / (4 * k) ≤ spatialSimMD k y x` on `AIFSFinSeq k` (`0 < k`). -/
theorem spatialSimMD_ge_sharp {k : ℕ} (hk : 0 < k) (y x : AIFSFinSeq k) :
    (3 - 2 * (k : ℝ)) / (4 * (k : ℝ)) ≤ spatialSimMD k y x := by
  rw [spatialSimMD_def]
  have h := spatialDist1_le_sharp hk y x
  have h4k : (4 : ℝ) * (k : ℝ) ≠ 0 := by positivity
  have heq : 1 - (6 * (k : ℝ) - 3) / (4 * (k : ℝ)) = (3 - 2 * (k : ℝ)) / (4 * (k : ℝ)) := by
    field_simp; ring
  linarith

/-- Sharp lower bound `(3 - 2 * k) / (4 * k) ≤ spatialSimNMD k y x` on `AIFSFinSeq k` (`0 < k`). -/
theorem spatialSimNMD_ge_sharp {k : ℕ} (hk : 0 < k) (y x : AIFSFinSeq k) :
    (3 - 2 * (k : ℝ)) / (4 * (k : ℝ)) ≤ spatialSimNMD k y x := by
  rw [spatialSimNMD_eq_spatialSimMD_swap]; exact spatialSimMD_ge_sharp hk y.compl x.compl

/-- Sharp lower bound `1 / (2 * k) ≤ spatialSimED k y x` on `AIFSFinSeq k` (`0 < k`). -/
theorem spatialSimED_ge_sharp {k : ℕ} (hk : 0 < k) (y x : AIFSFinSeq k) :
    1 / (2 * (k : ℝ)) ≤ spatialSimED k y x := by
  rw [spatialSimED_def]
  have h := spatialDist3_le_sharp hk y x
  have h4k : (4 : ℝ) * (k : ℝ) ≠ 0 := by positivity
  have heq : 1 - (4 * (k : ℝ) - 2) / (4 * (k : ℝ)) = 1 / (2 * (k : ℝ)) := by
    field_simp; ring
  linarith

/-- Attainment of the sharp lower bound `(3 - 2 * k) / (4 * k)` for `spatialSimMD` (`0 < k`). -/
theorem exists_spatialSimMD_eq_sharp {k : ℕ} (hk : 0 < k) :
    ∃ y x : AIFSFinSeq k, spatialSimMD k y x = (3 - 2 * (k : ℝ)) / (4 * (k : ℝ)) := by
  obtain ⟨y, x, hyx⟩ := exists_spatialDist1_eq_sharp hk
  refine ⟨y, x, ?_⟩
  rw [spatialSimMD_def, hyx]
  have h4k : (4 : ℝ) * (k : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Attainment of the sharp lower bound `(3 - 2 * k) / (4 * k)` for `spatialSimNMD` (`0 < k`). -/
theorem exists_spatialSimNMD_eq_sharp {k : ℕ} (hk : 0 < k) :
    ∃ y x : AIFSFinSeq k, spatialSimNMD k y x = (3 - 2 * (k : ℝ)) / (4 * (k : ℝ)) := by
  obtain ⟨y, x, hyx⟩ := exists_spatialDist2_eq_sharp hk
  refine ⟨y, x, ?_⟩
  rw [spatialSimNMD_def, hyx]
  have h4k : (4 : ℝ) * (k : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Attainment of the sharp lower bound `1 / (2 * k)` for `spatialSimED` (`0 < k`). -/
theorem exists_spatialSimED_eq_sharp {k : ℕ} (hk : 0 < k) :
    ∃ y x : AIFSFinSeq k, spatialSimED k y x = 1 / (2 * (k : ℝ)) := by
  obtain ⟨y, x, hyx⟩ := exists_spatialDist3_eq_sharp hk
  refine ⟨y, x, ?_⟩
  rw [spatialSimED_def, hyx]
  have h4k : (4 : ℝ) * (k : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Nonnegativity of `spatialSimED` on `AIFSFinSeq k` for every `k : ℕ`. -/
theorem spatialSimED_nonneg (k : ℕ) (y x : AIFSFinSeq k) : 0 ≤ spatialSimED k y x := by
  rw [spatialSimED_def]; linarith [spatialDist3_le_one k y x]

/-- At `k = 1`, `spatialSimMD 1 y x` is nonnegative on `AIFSFinSeq 1`. -/
theorem spatialSimMD_nonneg_of_k_eq_one (y x : AIFSFinSeq 1) : 0 ≤ spatialSimMD 1 y x := by
  rw [spatialSimMD_def]; linarith [spatialDist1_le_one_of_k_eq_one y x]

/-- At `k = 1`, `spatialSimNMD 1 y x` is nonnegative on `AIFSFinSeq 1`. -/
theorem spatialSimNMD_nonneg_of_k_eq_one (y x : AIFSFinSeq 1) : 0 ≤ spatialSimNMD 1 y x := by
  rw [spatialSimNMD_def]; linarith [spatialDist2_le_one_of_k_eq_one y x]

/-- For every `k ≥ 2`, there exist `y, x : AIFSFinSeq k` with `spatialSimMD k y x < 0`. -/
theorem exists_spatialSimMD_lt_zero {k : ℕ} (hk : 2 ≤ k) :
    ∃ y x : AIFSFinSeq k, spatialSimMD k y x < 0 := by
  obtain ⟨y, x, h⟩ := exists_spatialDist1_gt_one hk
  exact ⟨y, x, by rw [spatialSimMD_def]; linarith⟩

/-- For every `k ≥ 2`, there exist `y, x : AIFSFinSeq k` with `spatialSimNMD k y x < 0`. -/
theorem exists_spatialSimNMD_lt_zero {k : ℕ} (hk : 2 ≤ k) :
    ∃ y x : AIFSFinSeq k, spatialSimNMD k y x < 0 := by
  obtain ⟨y, x, h⟩ := exists_spatialDist2_gt_one hk
  exact ⟨y, x, by rw [spatialSimNMD_def]; linarith⟩

/-- Normalized `[0, 1]`-valued membership dominant similarity `1 - normSpatialDist1`. -/
noncomputable def normSpatialSimMD (k : ℕ) (y x : PairSeq) : ℝ := 1 - normSpatialDist1 k y x

/-- Normalized `[0, 1]`-valued non-membership dominant similarity `1 - normSpatialDist2`. -/
noncomputable def normSpatialSimNMD (k : ℕ) (y x : PairSeq) : ℝ := 1 - normSpatialDist2 k y x

lemma normSpatialSimMD_def (k : ℕ) (y x : PairSeq) :
    normSpatialSimMD k y x = 1 - normSpatialDist1 k y x := rfl
lemma normSpatialSimNMD_def (k : ℕ) (y x : PairSeq) :
    normSpatialSimNMD k y x = 1 - normSpatialDist2 k y x := rfl

@[simp, grind =] lemma normSpatialSimMD_zero_left (y x : PairSeq) :
    normSpatialSimMD 0 y x = 1 := by simp [normSpatialSimMD_def]
@[simp, grind =] lemma normSpatialSimNMD_zero_left (y x : PairSeq) :
    normSpatialSimNMD 0 y x = 1 := by simp [normSpatialSimNMD_def]
@[simp, grind =] theorem normSpatialSimMD_self (k : ℕ) (y : PairSeq) :
    normSpatialSimMD k y y = 1 := by simp [normSpatialSimMD_def]
@[simp, grind =] theorem normSpatialSimNMD_self (k : ℕ) (y : PairSeq) :
    normSpatialSimNMD k y y = 1 := by simp [normSpatialSimNMD_def]

/-- Symmetry of `normSpatialSimMD`. -/
theorem normSpatialSimMD_symm (k : ℕ) (y x : PairSeq) :
    normSpatialSimMD k y x = normSpatialSimMD k x y := by
  rw [normSpatialSimMD_def, normSpatialSimMD_def, normSpatialDist1_symm]
/-- Symmetry of `normSpatialSimNMD`. -/
theorem normSpatialSimNMD_symm (k : ℕ) (y x : PairSeq) :
    normSpatialSimNMD k y x = normSpatialSimNMD k x y := by
  rw [normSpatialSimNMD_def, normSpatialSimNMD_def, normSpatialDist2_symm]

/-- Coordinate-swap duality for `normSpatialSimNMD`. -/
theorem normSpatialSimNMD_eq_normSpatialSimMD_swap (k : ℕ) (y x : PairSeq) :
    normSpatialSimNMD k y x = normSpatialSimMD k (fun i ↦ (y i).swap) (fun i ↦ (x i).swap) := by
  rw [normSpatialSimNMD_def, normSpatialSimMD_def, normSpatialDist2_eq_normSpatialDist1_swap]

/-- Upper bound `normSpatialSimMD k y x ≤ 1`. -/
theorem normSpatialSimMD_le_one (k : ℕ) (y x : PairSeq) : normSpatialSimMD k y x ≤ 1 := by
  rw [normSpatialSimMD_def]; linarith [normSpatialDist1_nonneg k y x]
/-- Upper bound `normSpatialSimNMD k y x ≤ 1`. -/
theorem normSpatialSimNMD_le_one (k : ℕ) (y x : PairSeq) : normSpatialSimNMD k y x ≤ 1 := by
  rw [normSpatialSimNMD_def]; linarith [normSpatialDist2_nonneg k y x]
/-- Nonnegativity of `normSpatialSimMD` on `AIFSFinSeq k`. -/
theorem normSpatialSimMD_nonneg (k : ℕ) (y x : AIFSFinSeq k) : 0 ≤ normSpatialSimMD k y x := by
  rw [normSpatialSimMD_def]; linarith [normSpatialDist1_le_one k y x]
/-- Nonnegativity of `normSpatialSimNMD` on `AIFSFinSeq k`. -/
theorem normSpatialSimNMD_nonneg (k : ℕ) (y x : AIFSFinSeq k) : 0 ≤ normSpatialSimNMD k y x := by
  rw [normSpatialSimNMD_def]; linarith [normSpatialDist2_le_one k y x]

/-- `normSpatialSimMD k y x = 1` on `FinSupportPairSeq k` iff `y = x`. -/
theorem normSpatialSimMD_eq_one_iff {k : ℕ} (y x : FinSupportPairSeq k) :
    normSpatialSimMD k y x = 1 ↔ y = x := by
  rw [normSpatialSimMD_def, sub_eq_self, normSpatialDist1_eq_zero_iff]
/-- `normSpatialSimNMD k y x = 1` on `FinSupportPairSeq k` iff `y = x`. -/
theorem normSpatialSimNMD_eq_one_iff {k : ℕ} (y x : FinSupportPairSeq k) :
    normSpatialSimNMD k y x = 1 ↔ y = x := by
  rw [normSpatialSimNMD_def, sub_eq_self, normSpatialDist2_eq_zero_iff]
/-- `normSpatialSimMD k y x = 1` on `AIFSFinSeq k` iff `y = x`. -/
theorem normSpatialSimMD_aifs_eq_one_iff {k : ℕ} (y x : AIFSFinSeq k) :
    normSpatialSimMD k y x = 1 ↔ y = x := by
  rw [normSpatialSimMD_def, sub_eq_self, normSpatialDist1_aifs_eq_zero_iff]
/-- `normSpatialSimNMD k y x = 1` on `AIFSFinSeq k` iff `y = x`. -/
theorem normSpatialSimNMD_aifs_eq_one_iff {k : ℕ} (y x : AIFSFinSeq k) :
    normSpatialSimNMD k y x = 1 ↔ y = x := by
  rw [normSpatialSimNMD_def, sub_eq_self, normSpatialDist2_aifs_eq_zero_iff]

/-! ### 2. Completeness of `(AIFSFinSeq k, SSM)` -/

private lemma sim_tendsto_one_iff_of_metric {k : ℕ} {d : PairSeq → PairSeq → ℝ}
    (m : MetricSpace (AIFSFinSeq k))
    (hd : ∀ y x : AIFSFinSeq k, @dist _ m.toDist y x = d y x)
    (u : ℕ → AIFSFinSeq k) (L : AIFSFinSeq k) :
    Filter.Tendsto (fun n ↦ 1 - d (u n) L) Filter.atTop (nhds 1) ↔
      @Filter.Tendsto ℕ (AIFSFinSeq k) u Filter.atTop
        (@nhds _ m.toUniformSpace.toTopologicalSpace L) := by
  let _ : MetricSpace (AIFSFinSeq k) := m
  simp only [Metric.tendsto_atTop, Real.dist_eq]
  refine forall₂_congr fun ε _ ↦ exists_congr fun N ↦ forall₂_congr fun n _ ↦ ?_
  have h0 : 0 ≤ d (u n) L := hd (u n) L ▸ dist_nonneg
  rw [show 1 - d (u n) L - 1 = -d (u n) L by ring, abs_neg, abs_of_nonneg h0, ← hd (u n) L]

/-- Convergence `spatialSimMD k (u n) L → 1` is equivalent to convergence `u n → L` in
`aifsMetricSpace1 k`. -/
theorem spatialSimMD_tendsto_one_iff {k : ℕ} (u : ℕ → AIFSFinSeq k) (L : AIFSFinSeq k) :
    Filter.Tendsto (fun n ↦ spatialSimMD k (u n) L) Filter.atTop (nhds 1) ↔
      @Filter.Tendsto ℕ (AIFSFinSeq k) u Filter.atTop
        (@nhds _ (aifsMetricSpace1 k).toUniformSpace.toTopologicalSpace L) :=
  sim_tendsto_one_iff_of_metric (aifsMetricSpace1 k) (fun _ _ ↦ rfl) u L

/-- Convergence `spatialSimNMD k (u n) L → 1` is equivalent to convergence `u n → L` in
`aifsMetricSpace2 k`. -/
theorem spatialSimNMD_tendsto_one_iff {k : ℕ} (u : ℕ → AIFSFinSeq k) (L : AIFSFinSeq k) :
    Filter.Tendsto (fun n ↦ spatialSimNMD k (u n) L) Filter.atTop (nhds 1) ↔
      @Filter.Tendsto ℕ (AIFSFinSeq k) u Filter.atTop
        (@nhds _ (aifsMetricSpace2 k).toUniformSpace.toTopologicalSpace L) :=
  sim_tendsto_one_iff_of_metric (aifsMetricSpace2 k) (fun _ _ ↦ rfl) u L

/-- Convergence `spatialSimED k (u n) L → 1` is equivalent to convergence `u n → L` in
`aifsMetricSpace3 k`. -/
theorem spatialSimED_tendsto_one_iff {k : ℕ} (u : ℕ → AIFSFinSeq k) (L : AIFSFinSeq k) :
    Filter.Tendsto (fun n ↦ spatialSimED k (u n) L) Filter.atTop (nhds 1) ↔
      @Filter.Tendsto ℕ (AIFSFinSeq k) u Filter.atTop
        (@nhds _ (aifsMetricSpace3 k).toUniformSpace.toTopologicalSpace L) :=
  sim_tendsto_one_iff_of_metric (aifsMetricSpace3 k) (fun _ _ ↦ rfl) u L

private lemma dist_tendsto_zero_of_le_two_mul {k : ℕ} {d₁ d₂ : PairSeq → PairSeq → ℝ}
    (h1 : ∀ y x : AIFSFinSeq k, 0 ≤ d₁ y x)
    (h2 : ∀ y x : AIFSFinSeq k, 0 ≤ d₂ y x)
    (hle : ∀ y x : AIFSFinSeq k, d₂ y x ≤ 2 * d₁ y x)
    {u : ℕ → AIFSFinSeq k} {L : AIFSFinSeq k}
    (ht : Filter.Tendsto (fun n ↦ 1 - d₁ (u n) L) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n ↦ 1 - d₂ (u n) L) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ht (ε / 2) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, show 1 - d₁ (u n) L - 1 = -d₁ (u n) L by ring, abs_neg,
    abs_of_nonneg (h1 (u n) L)] at hlt
  rw [Real.dist_eq, show 1 - d₂ (u n) L - 1 = -d₂ (u n) L by ring, abs_neg,
    abs_of_nonneg (h2 (u n) L)]
  linarith [hle (u n) L]

/-- Joint `spatialSimilarity` convergence `SSM(u n, L) → (1, 1, 1)` is equivalent to convergence
in the membership dominant branch `spatialSimMD`. -/
theorem spatialSimilarity_tendsto_one_iff {k : ℕ} (u : ℕ → AIFSFinSeq k) (L : AIFSFinSeq k) :
    Filter.Tendsto (fun n ↦ spatialSimilarity k (u n) L) Filter.atTop (nhds (1, 1, 1)) ↔
      Filter.Tendsto (fun n ↦ spatialSimMD k (u n) L) Filter.atTop (nhds 1) := by
  simp only [spatialSimilarity_def, Prod.tendsto_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_, ?_⟩⟩
  · exact dist_tendsto_zero_of_le_two_mul (spatialDist1_nonneg k · ·) (spatialDist2_nonneg k · ·)
      (fun y x ↦ by
        rw [spatialDist2_eq_spatialNorm2_sub, spatialDist1_eq_spatialNorm1_sub]
        exact spatialNorm2_le_two_mul_spatialNorm1 k (y - x)) h
  · exact dist_tendsto_zero_of_le_two_mul (spatialDist1_nonneg k · ·) (spatialDist3_nonneg k · ·)
      (fun y x ↦ by
        rw [spatialDist3_eq_spatialNorm3_sub, spatialDist1_eq_spatialNorm1_sub]
        exact spatialNorm3_le_two_mul_spatialNorm1 k (y - x)) h

private lemma complete_sim_of_metric {k : ℕ} {d : PairSeq → PairSeq → ℝ}
    (m : MetricSpace (AIFSFinSeq k))
    (hc : @CompleteSpace (AIFSFinSeq k) m.toUniformSpace)
    (hd : ∀ y x : AIFSFinSeq k, @dist _ m.toDist y x = d y x)
    {u : ℕ → AIFSFinSeq k}
    (hu : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, 1 - ε < 1 - d (u m) (u n)) :
    ∃! L : AIFSFinSeq k, Filter.Tendsto (fun n ↦ 1 - d (u n) L) Filter.atTop (nhds 1) := by
  let _ : MetricSpace (AIFSFinSeq k) := m
  let _ : CompleteSpace (AIFSFinSeq k) := hc
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    change @dist _ m.toDist (u i) (u j) < ε
    rw [hd]; linarith [hN i hi j hj]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, (sim_tendsto_one_iff_of_metric m hd u L).mpr hL, fun L' hL' ↦ ?_⟩
  have hL'' := (sim_tendsto_one_iff_of_metric m hd u L').mp hL'
  rw [Metric.tendsto_atTop] at hL hL''
  by_contra hne
  have hpos : 0 < dist L L' := dist_pos.mpr (Ne.symm hne)
  obtain ⟨N₁, hN₁⟩ := hL (dist L L' / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hL'' (dist L L' / 2) (by linarith)
  have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
  have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
  linarith [dist_triangle L (u (max N₁ N₂)) L', dist_comm L (u (max N₁ N₂))]

/-- Branchwise completeness of `(AIFSFinSeq k, MD-S_bv)`. -/
theorem complete_spatialSimMD {k : ℕ} (u : ℕ → AIFSFinSeq k)
    (hu : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, 1 - ε < spatialSimMD k (u m) (u n)) :
    ∃! L : AIFSFinSeq k,
      Filter.Tendsto (fun n ↦ spatialSimMD k (u n) L) Filter.atTop (nhds 1) :=
  complete_sim_of_metric (aifsMetricSpace1 k) (completeSpace_aifsMetricSpace1 k)
    (fun _ _ ↦ rfl) hu

/-- Branchwise completeness of `(AIFSFinSeq k, NMD-S_bv)`. -/
theorem complete_spatialSimNMD {k : ℕ} (u : ℕ → AIFSFinSeq k)
    (hu : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, 1 - ε < spatialSimNMD k (u m) (u n)) :
    ∃! L : AIFSFinSeq k,
      Filter.Tendsto (fun n ↦ spatialSimNMD k (u n) L) Filter.atTop (nhds 1) :=
  complete_sim_of_metric (aifsMetricSpace2 k) (completeSpace_aifsMetricSpace2 k)
    (fun _ _ ↦ rfl) hu

/-- Branchwise completeness of `(AIFSFinSeq k, ED-S_bv)`. -/
theorem complete_spatialSimED {k : ℕ} (u : ℕ → AIFSFinSeq k)
    (hu : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, 1 - ε < spatialSimED k (u m) (u n)) :
    ∃! L : AIFSFinSeq k,
      Filter.Tendsto (fun n ↦ spatialSimED k (u n) L) Filter.atTop (nhds 1) :=
  complete_sim_of_metric (aifsMetricSpace3 k) (completeSpace_aifsMetricSpace3 k)
    (fun _ _ ↦ rfl) hu

/-- Completeness of `(AIFSFinSeq k, SSM)`: every sequence whose three similarity branches jointly
tend to `1` converges simultaneously in all three SSM branches to a unique limit in
`AIFSFinSeq k`. -/
theorem complete_spatialSimilarity {k : ℕ} (u : ℕ → AIFSFinSeq k)
    (hu : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      1 - ε < spatialSimMD k (u m) (u n) ∧
        1 - ε < spatialSimNMD k (u m) (u n) ∧
        1 - ε < spatialSimED k (u m) (u n)) :
    ∃! L : AIFSFinSeq k,
      Filter.Tendsto (fun n ↦ spatialSimilarity k (u n) L) Filter.atTop (nhds (1, 1, 1)) := by
  obtain ⟨L, hL, huniq⟩ :=
    complete_spatialSimMD u fun ε hε ↦ let ⟨N, hN⟩ := hu ε hε; ⟨N, fun m hm n hn ↦ (hN m hm n hn).1⟩
  exact ⟨L, (spatialSimilarity_tendsto_one_iff u L).mpr hL,
    fun L' hL' ↦ huniq L' ((spatialSimilarity_tendsto_one_iff u L').mp hL')⟩

end SpatialSimilarity

/-! ### 3. Pattern Recognition and Strong Classification -/

section StrongClassification

/-- Strict unique maximizer recognition: unknown pattern `A : AIFSFinSeq k` is recognized as class
`i : Fin m` among known patterns `B : Fin m → AIFSFinSeq k` under similarity measure `S` iff
`S (B j) A < S (B i) A` for every `j ≠ i`. -/
def IsRecognizedBy (S : PairSeq → PairSeq → ℝ) {k m : ℕ}
    (B : Fin m → AIFSFinSeq k) (A : AIFSFinSeq k) (i : Fin m) : Prop :=
  ∀ j : Fin m, j ≠ i → S (B j) A < S (B i) A

@[simp, grind =] lemma isRecognizedBy_iff (S : PairSeq → PairSeq → ℝ) {k m : ℕ}
    (B : Fin m → AIFSFinSeq k) (A : AIFSFinSeq k) (i : Fin m) :
    IsRecognizedBy S B A i ↔ ∀ j : Fin m, j ≠ i → S (B j) A < S (B i) A := Iff.rfl

/-- Pattern recognition under any similarity measure `S` selects at most one class. -/
theorem IsRecognizedBy.unique {S : PairSeq → PairSeq → ℝ} {k m : ℕ}
    {B : Fin m → AIFSFinSeq k} {A : AIFSFinSeq k} {i₁ i₂ : Fin m}
    (h₁ : IsRecognizedBy S B A i₁) (h₂ : IsRecognizedBy S B A i₂) : i₁ = i₂ := by
  by_contra hne
  exact lt_asymm (h₁ i₂ (Ne.symm hne)) (h₂ i₁ hne)

/-- If `i` is recognized under `S`, then no distinct class `j ≠ i` is recognized under `S`. -/
theorem IsRecognizedBy.not_of_ne {S : PairSeq → PairSeq → ℝ} {k m : ℕ}
    {B : Fin m → AIFSFinSeq k} {A : AIFSFinSeq k} {i j : Fin m}
    (hi : IsRecognizedBy S B A i) (hji : j ≠ i) : ¬ IsRecognizedBy S B A j :=
  fun hj ↦ hji (hj.unique hi)

/-- Strong classification: the recognition of unknown pattern `A` as class `i` by `ED-S_bv` is
verified by both `MD-S_bv` and `NMD-S_bv`. -/
def IsStrongClassification {k m : ℕ} (B : Fin m → AIFSFinSeq k) (A : AIFSFinSeq k)
    (i : Fin m) : Prop :=
  IsRecognizedBy (spatialSimED k) B A i ∧
    IsRecognizedBy (spatialSimMD k) B A i ∧
    IsRecognizedBy (spatialSimNMD k) B A i

@[simp, grind =] lemma isStrongClassification_iff {k m : ℕ}
    (B : Fin m → AIFSFinSeq k) (A : AIFSFinSeq k) (i : Fin m) :
    IsStrongClassification B A i ↔
      IsRecognizedBy (spatialSimED k) B A i ∧
        IsRecognizedBy (spatialSimMD k) B A i ∧
        IsRecognizedBy (spatialSimNMD k) B A i := Iff.rfl

/-- Strong classification selects at most one class. -/
theorem IsStrongClassification.unique {k m : ℕ}
    {B : Fin m → AIFSFinSeq k} {A : AIFSFinSeq k} {i₁ i₂ : Fin m}
    (h₁ : IsStrongClassification B A i₁) (h₂ : IsStrongClassification B A i₂) : i₁ = i₂ :=
  h₁.1.unique h₂.1

/-- For `0 < k`, rescaling `spatialDist1` into `[0, 1]` via `normSpatialSimMD` produces the exact
same pattern recognition results as `spatialSimMD`. -/
theorem isRecognizedBy_normSpatialSimMD_iff {k m : ℕ} (hk : 0 < k)
    (B : Fin m → AIFSFinSeq k) (A : AIFSFinSeq k) (i : Fin m) :
    IsRecognizedBy (normSpatialSimMD k) B A i ↔ IsRecognizedBy (spatialSimMD k) B A i := by
  have hfac : (0 : ℝ) < (4 * (k : ℝ)) / (6 * (k : ℝ) - 3) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact div_pos (by positivity) (by linarith)
  simp only [isRecognizedBy_iff, normSpatialSimMD_def, spatialSimMD_def, normSpatialDist1_def,
    hk.ne', ↓reduceIte, sub_lt_sub_iff_left]
  exact forall₂_congr fun _ _ ↦ mul_lt_mul_iff_right₀ hfac

/-- For `0 < k`, rescaling `spatialDist2` into `[0, 1]` via `normSpatialSimNMD` produces the exact
same pattern recognition results as `spatialSimNMD`. -/
theorem isRecognizedBy_normSpatialSimNMD_iff {k m : ℕ} (hk : 0 < k)
    (B : Fin m → AIFSFinSeq k) (A : AIFSFinSeq k) (i : Fin m) :
    IsRecognizedBy (normSpatialSimNMD k) B A i ↔ IsRecognizedBy (spatialSimNMD k) B A i := by
  have hfac : (0 : ℝ) < (4 * (k : ℝ)) / (6 * (k : ℝ) - 3) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact div_pos (by positivity) (by linarith)
  simp only [isRecognizedBy_iff, normSpatialSimNMD_def, spatialSimNMD_def, normSpatialDist2_def,
    hk.ne', ↓reduceIte, sub_lt_sub_iff_left]
  exact forall₂_congr fun _ _ ↦ mul_lt_mul_iff_right₀ hfac

end StrongClassification

end Papers.arxiv_2312_12020
