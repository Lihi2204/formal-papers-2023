module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caelan Atamanchuk, Luc Devroye, Massimo
   Vicenzo, "An Algorithm to Recover Shredded Random Matrices", arXiv:2310.16715,
   https://arxiv.org/abs/2310.16715, DOI: https://doi.org/10.1137/23m1615784. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16715.AlgorithmReconstruction

/-!
# Worked Reconstruction Examples and Distinct-Column/Row Counterexamples

Concrete worked examples illustrating the two-step shredded-matrix reconstruction algorithm from
Atamanchuk, Devroye, and Vicenzo, *"An Algorithm to Recover Shredded Random Matrices"*
(`arXiv:2310.16715`), including explicit evaluations of `partOneReconstruct`,
`partTwoReconstruct`, and `reconstructAll`, together with the identity-matrix counterexample
showing that distinct rows and columns do not guarantee unique reconstructibility.

## Main declarations

* `Papers.arxiv_2310_16715.weightWindowLen_four_half`,
  `Papers.arxiv_2310_16715.weightWindow_four_half`,
  `Papers.arxiv_2310_16715.weightWindowVal_four_half`: column-weight window `{2, 3}` at
  `n = 4, p = 1 / 2`.
* `Papers.arxiv_2310_16715.ex1Cols`, `Papers.arxiv_2310_16715.ex1Rows`,
  `Papers.arxiv_2310_16715.ex1Matrix`, `Papers.arxiv_2310_16715.ex1Sigma`,
  `Papers.arxiv_2310_16715.ex1Tau`, `Papers.arxiv_2310_16715.terminatesAtStepOne_ex1Matrix`,
  `Papers.arxiv_2310_16715.partOneReconstruct_ex1`,
  `Papers.arxiv_2310_16715.reconstructAll_ex1`: first worked example (unique step-one
  reconstruction).
* `Papers.arxiv_2310_16715.ex2Rows`, `Papers.arxiv_2310_16715.ex2Cols`,
  `Papers.arxiv_2310_16715.ex2Matrix`, `Papers.arxiv_2310_16715.ex2Sigma1`,
  `Papers.arxiv_2310_16715.ex2Sigma2`, `Papers.arxiv_2310_16715.ex2Tau1`,
  `Papers.arxiv_2310_16715.ex2Tau2`, `Papers.arxiv_2310_16715.partOneReconstruct_ex2`,
  `Papers.arxiv_2310_16715.nontrivialColEquivClasses_ex2Matrix`,
  `Papers.arxiv_2310_16715.colSymmFinset_ex2Matrix`,
  `Papers.arxiv_2310_16715.partTwoReconstruct_ex2`,
  `Papers.arxiv_2310_16715.reconstructAll_ex2`: second worked example (`6` step-two
  candidates, `4` valid `(σ, τ)` pairs).
* `Papers.arxiv_2310_16715.injective_rowVec_one`,
  `Papers.arxiv_2310_16715.injective_colVec_one`,
  `Papers.arxiv_2310_16715.not_isUniquelyReconstructible_one`: distinct rows and columns do not
  imply unique reconstructibility (`n ≥ 2` identity matrix).

## Source correspondence

* `main.tex` (`arXiv:2310.16715`), Section 3.3 "An Example":
  * First worked example (lines 205–364): `ex1Cols`, `ex1Rows`, `ex1Matrix`, `ex1Sigma`, `ex1Tau`,
    and all `ex1*` theorems (`partOneReconstruct_ex1`, `reconstructAll_ex1`). In Section 3.3,
    cycle notation denotes the placement map sending each shredded index to its target position,
    whereas `\label{eq:recon}` (and `IsValidReconstruction`) places `ρ (σ i)` in row `i` and
    `γ (τ j)` in column `j`; thus `ex1Sigma⁻¹` is `(142)(3)` and `ex1Tau⁻¹ = ex1Tau` is
    `(13)(24)`.
  * Second worked example (lines 366–511): `ex2Rows`, `ex2Cols`, `ex2Matrix`, `ex2Sigma1`,
    `ex2Sigma2`, `ex2Tau1`, `ex2Tau2`, and all `ex2*` theorems (`partOneReconstruct_ex2`,
    `nontrivialColEquivClasses_ex2Matrix`, `colSymmFinset_ex2Matrix`, `partTwoReconstruct_ex2`,
    `reconstructAll_ex2`). Under the same inverse convention, the `6` elements of
    `signatureCompatiblePerms 4 (1 / 2) ex2Rows ex2Cols` invert to
    `{(12), (12)(34), (123), (124), (1234), (1243)}`, and the `4` valid `(σ, τ)` pairs match
    `{((123), (142), S_{2,3}), ((1234), (142), S_{2,3})}`.
* Sharpness witness for Section 1 (`\label{eq:recon}` remarks): `injective_rowVec_one`,
  `injective_colVec_one`, `not_isUniquelyReconstructible_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_16715

/-! ### Column-weight window at `n = 4, p = 1 / 2` -/

private lemma floor_four_mul_half : ⌊((4 : ℕ) : ℝ) * (1 / 2)⌋₊ = 2 := by
  rw [show ((4 : ℕ) : ℝ) * (1 / 2) = (2 : ℕ) by norm_num, Nat.floor_natCast]

private lemma floor_sqrt_four_mul_half : ⌊Real.sqrt (((4 : ℕ) : ℝ) * (1 / 2))⌋₊ = 1 := by
  rw [show ((4 : ℕ) : ℝ) * (1 / 2) = 2 by norm_num, Nat.floor_eq_iff (Real.sqrt_nonneg 2)]
  exact ⟨Real.le_sqrt_of_sq_le (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- At `n = 4` and `p = 1 / 2`, the column-weight window has length `2`. -/
theorem weightWindowLen_four_half : weightWindowLen 4 (1 / 2) = 2 := by
  rw [weightWindowLen_def, floor_sqrt_four_mul_half]

/-- At `n = 4` and `p = 1 / 2`, the column-weight window is `{2, 3}`. -/
theorem weightWindow_four_half : weightWindow 4 (1 / 2) = {2, 3} := by
  rw [weightWindow_def, floor_four_mul_half, floor_sqrt_four_mul_half]; decide

/-- At `n = 4` and `p = 1 / 2`, the `t`-th weight in the window equals `2 + t.val`. -/
theorem weightWindowVal_four_half (t : Fin (weightWindowLen 4 (1 / 2))) :
    weightWindowVal 4 (1 / 2) t = 2 + t.val := by
  rw [weightWindowVal_def, floor_four_mul_half]

private lemma fin_weightWindowLen_four_half_cases (t : Fin (weightWindowLen 4 (1 / 2))) :
    t.val = 0 ∨ t.val = 1 := by
  have hlt : t.val < 2 := weightWindowLen_four_half ▸ t.isLt; omega

/-! ### First worked `4 × 4` example (unique step-one reconstruction) -/

/-- Shredded columns `γ₁, γ₂, γ₃, γ₄` of the first `4 × 4` worked example. -/
def ex1Cols : Fin 4 → Fin 4 → Fin 2
  | 0 => ![1, 0, 1, 1]
  | 1 => ![0, 1, 1, 0]
  | 2 => ![0, 1, 0, 1]
  | 3 => ![1, 1, 1, 0]

/-- Shredded rows `ρ₁, ρ₂, ρ₃, ρ₄` of the first `4 × 4` worked example. -/
def ex1Rows : Fin 4 → Fin 4 → Fin 2
  | 0 => ![1, 0, 1, 0]
  | 1 => ![0, 1, 1, 0]
  | 2 => ![0, 1, 1, 1]
  | 3 => ![1, 1, 0, 1]

/-- The uniquely reconstructed `4 × 4` binary matrix of the first worked example. -/
def ex1Matrix : Matrix (Fin 4) (Fin 4) (Fin 2) :=
  Matrix.of fun i j ↦
    match i with
    | 0 => ![0, 1, 1, 0] j
    | 1 => ![1, 1, 0, 1] j
    | 2 => ![0, 1, 1, 1] j
    | 3 => ![1, 0, 1, 0] j

/-- Row reconstruction permutation for the first worked example (`0 ↦ 1, 1 ↦ 3, 2 ↦ 2, 3 ↦ 0`);
its inverse is the 1-indexed 3-cycle `(142)(3)`. -/
def ex1Sigma : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3

/-- Column reconstruction permutation for the first worked example (`0 ↦ 2, 1 ↦ 3, 2 ↦ 0, 3 ↦ 1`),
the 1-indexed involution `(13)(24)`. -/
def ex1Tau : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

lemma ex1Sigma_apply (i : Fin 4) : ex1Sigma i = ![1, 3, 2, 0] i := by fin_cases i <;> decide

lemma ex1Tau_apply (j : Fin 4) : ex1Tau j = ![2, 3, 0, 1] j := by fin_cases j <;> decide

/-- Exact Hamming-weight buckets `𝒫_k` of `ex1Cols`: `𝒫_2 = {1, 2}`, `𝒫_3 = {0, 3}`, and all
other buckets are empty. -/
theorem ex1Cols_colWeightBucket (k : ℕ) :
    colWeightBucket ex1Cols k = if k = 2 then {1, 2} else if k = 3 then {0, 3} else ∅ := by
  ext i; rw [mem_colWeightBucket_iff, binaryWeight_def]
  have hw : (∑ r : Fin 4, (ex1Cols i r).val) = ![3, 2, 2, 3] i := by fin_cases i <;> decide
  rw [hw]; clear hw; fin_cases i <;> split_ifs <;> simp_all [eq_comm]

/-- Exact position sub-weight pairs `(s_{j,2}, s_{j,3})` of `ex1Cols`. -/
theorem ex1Cols_posSubWeight (j : Fin 4) :
    (posSubWeight ex1Cols j 2, posSubWeight ex1Cols j 3) =
      ![(0, 2), (2, 1), (1, 2), (1, 1)] j := by
  rw [posSubWeight_def, posSubWeight_def, ex1Cols_colWeightBucket, ex1Cols_colWeightBucket]
  fin_cases j <;> decide

/-- Exact position sub-weight vectors `S_j = posSubWeightVec 4 (1 / 2) ex1Cols j`. -/
theorem ex1Cols_posSubWeightVec (j : Fin 4) (t : Fin (weightWindowLen 4 (1 / 2))) :
    posSubWeightVec 4 (1 / 2) ex1Cols j t =
      if t.val = 0 then (![0, 2, 1, 1] j) else (![2, 1, 2, 1] j) := by
  rw [posSubWeightVec_apply, weightWindowVal_four_half]
  have h := ex1Cols_posSubWeight j
  rcases fin_weightWindowLen_four_half_cases t with ht | ht <;> fin_cases j <;> simp_all

/-- Exact column-position weight classes `I_k` of `ex1Rows`: `I_2 = {0, 3}`, `I_3 = {1, 2}`, and
all other classes are empty. -/
theorem ex1Rows_colPosWeightClass (k : ℕ) :
    colPosWeightClass ex1Rows k = if k = 2 then {0, 3} else if k = 3 then {1, 2} else ∅ := by
  ext i; rw [mem_colPosWeightClass_iff, colPosWeight_def]
  have hw : (∑ r : Fin 4, (ex1Rows r i).val) = ![2, 3, 3, 2] i := by fin_cases i <;> decide
  rw [hw]; clear hw; fin_cases i <;> split_ifs <;> simp_all [eq_comm]

/-- Exact row signature pairs `(t_{j,2}, t_{j,3})` of `ex1Rows`. -/
theorem ex1Rows_rowSigEntry (j : Fin 4) :
    (rowSigEntry ex1Rows j 2, rowSigEntry ex1Rows j 3) =
      ![(1, 1), (0, 2), (1, 2), (2, 1)] j := by
  rw [rowSigEntry_def, rowSigEntry_def, binarySubWeight_def, binarySubWeight_def,
    ex1Rows_colPosWeightClass, ex1Rows_colPosWeightClass]
  fin_cases j <;> decide

/-- Exact row signature vectors `T_j = rowSignature 4 (1 / 2) ex1Rows j`. -/
theorem ex1Rows_rowSignature (j : Fin 4) (t : Fin (weightWindowLen 4 (1 / 2))) :
    rowSignature 4 (1 / 2) ex1Rows j t =
      if t.val = 0 then (![1, 0, 1, 2] j) else (![1, 2, 2, 1] j) := by
  rw [rowSignature_apply, weightWindowVal_four_half]
  have h := ex1Rows_rowSigEntry j
  rcases fin_weightWindowLen_four_half_cases t with ht | ht <;> fin_cases j <;> simp_all

/-- `(ex1Rows, ex1Cols)` is a shredding of `ex1Matrix` witnessed by `(ex1Sigma, ex1Tau)`. -/
theorem ex1Matrix_isShreddingOf : IsShreddingOf ex1Matrix ex1Rows ex1Cols := by
  rw [isShreddingOf_iff]
  refine ⟨ex1Sigma, ex1Tau, fun i ↦ funext fun j ↦ ?_, fun j ↦ funext fun i ↦ ?_⟩
  · rw [rowVec_apply, ex1Sigma_apply]; fin_cases i <;> fin_cases j <;> decide
  · rw [colVec_apply, ex1Tau_apply]; fin_cases j <;> fin_cases i <;> decide

/-- Applying `ex1Sigma` to `ex1Rows` reconstructs `ex1Matrix`. -/
theorem reconstructedMatrix_ex1Rows_ex1Sigma :
    reconstructedMatrix ex1Rows ex1Sigma = ex1Matrix := by
  refine Matrix.ext fun i j ↦ ?_
  rw [reconstructedMatrix_apply, ex1Sigma_apply]; fin_cases i <;> fin_cases j <;> decide

/-- Step one narrows the candidate row permutations of the first worked example to
`{ex1Sigma}`. -/
theorem signatureCompatiblePerms_ex1 :
    signatureCompatiblePerms 4 (1 / 2) ex1Rows ex1Cols = {ex1Sigma} := by
  have hmatch : ∀ r j : Fin 4,
      rowSignature 4 (1 / 2) ex1Rows r = posSubWeightVec 4 (1 / 2) ex1Cols j ↔
        r = ex1Sigma j := by
    intro r j; constructor
    · intro h
      have h0 := congrFun h ⟨0, by rw [weightWindowLen_four_half]; omega⟩
      have h1 := congrFun h ⟨1, by rw [weightWindowLen_four_half]; omega⟩
      simp only [ex1Rows_rowSignature, ex1Cols_posSubWeightVec, ↓reduceIte,
        Nat.one_ne_zero] at h0 h1
      rw [ex1Sigma_apply]; fin_cases r <;> fin_cases j <;> simp_all
    · rintro rfl; funext t
      rw [ex1Rows_rowSignature, ex1Cols_posSubWeightVec, ex1Sigma_apply]
      fin_cases j <;> split_ifs <;> decide
  ext σ; rw [mem_signatureCompatiblePerms_iff, Finset.mem_singleton]
  simp only [hmatch]; exact ⟨fun h ↦ Equiv.Perm.ext h, fun h j ↦ h ▸ rfl⟩

/-- The step-two permutation count for `ex1Matrix` at `p = 1 / 2` is `1`. -/
theorem stepTwoPermCount_ex1Matrix : stepTwoPermCount 4 (1 / 2) ex1Matrix = 1 := by
  rw [← card_signatureCompatiblePerms_eq_stepTwoPermCount (1 / 2) ex1Matrix_isShreddingOf,
    signatureCompatiblePerms_ex1, Finset.card_singleton]

/-- Step one of the reconstruction algorithm terminates directly on `ex1Matrix` at `p = 1 / 2`. -/
theorem terminatesAtStepOne_ex1Matrix : TerminatesAtStepOne 4 (1 / 2) ex1Matrix := by
  rw [terminatesAtStepOne_iff, ← stepTwoPermCount_eq_one_iff]
  refine ⟨stepTwoPermCount_ex1Matrix, fun j₁ j₂ h ↦ ?_⟩
  have h0 : ex1Matrix 0 j₁ = ex1Matrix 0 j₂ := by simpa [colVec_apply] using congrFun h 0
  have h1 : ex1Matrix 1 j₁ = ex1Matrix 1 j₂ := by simpa [colVec_apply] using congrFun h 1
  have h3 : ex1Matrix 3 j₁ = ex1Matrix 3 j₂ := by simpa [colVec_apply] using congrFun h 3
  fin_cases j₁ <;> fin_cases j₂ <;> simp_all [ex1Matrix]

/-- `ex1Matrix` is uniquely reconstructible. -/
theorem isUniquelyReconstructible_ex1Matrix : IsUniquelyReconstructible ex1Matrix :=
  isUniquelyReconstructible_of_terminatesAtStepOne terminatesAtStepOne_ex1Matrix

/-- Complete classification of valid reconstructions of `(ex1Rows, ex1Cols)`: the unique solution
is `(ex1Sigma, ex1Tau)`. -/
theorem isValidReconstruction_ex1_iff (σ τ : Equiv.Perm (Fin 4)) :
    IsValidReconstruction ex1Rows ex1Cols σ τ ↔ σ = ex1Sigma ∧ τ = ex1Tau := by
  constructor
  · intro hvalid
    have hmem : σ ∈ signatureCompatiblePerms 4 (1 / 2) ex1Rows ex1Cols := by
      rw [mem_signatureCompatiblePerms_iff]; exact rowSignature_eq_posSubWeightVec (1 / 2) hvalid
    rw [signatureCompatiblePerms_ex1, Finset.mem_singleton] at hmem
    refine ⟨hmem, Equiv.Perm.ext fun j ↦ ?_⟩
    rw [isValidReconstruction_iff] at hvalid
    have hcol : ∀ i : Fin 4, ex1Rows (ex1Sigma i) j = ex1Cols (τ j) i := fun i ↦
      hmem ▸ hvalid i j
    have h0 := hcol 0; have h1 := hcol 1; have h2 := hcol 2; have h3 := hcol 3
    revert h0 h1 h2 h3; generalize τ j = c; fin_cases j <;> fin_cases c <;> decide
  · rintro ⟨rfl, rfl⟩; rw [isValidReconstruction_iff]; intro i j
    rw [ex1Sigma_apply, ex1Tau_apply]; fin_cases i <;> fin_cases j <;> decide

/-- The total Hamming weight of `ex1Matrix` is `10`. -/
theorem totalBinaryWeight_ex1Matrix : totalBinaryWeight ex1Matrix = 10 := by
  rw [totalBinaryWeight_def]; decide

/-- `ex1Matrix` is neither the zero matrix nor the identity matrix. -/
theorem ex1Matrix_ne_zero_and_ne_one : ex1Matrix ≠ 0 ∧ ex1Matrix ≠ 1 :=
  ⟨fun h ↦ by have := congrFun (congrFun h 0) 1; simp [ex1Matrix] at this,
   fun h ↦ by have := congrFun (congrFun h 0) 0; simp [ex1Matrix] at this⟩

/-- Part one of the reconstruction algorithm terminates on `(ex1Rows, ex1Cols)` and outputs
`some (ex1Sigma, ex1Tau)`. -/
theorem partOneReconstruct_ex1 :
    partOneReconstruct 4 (1 / 2) ex1Rows ex1Cols = some (ex1Sigma, ex1Tau) := by
  rw [partOneReconstruct_eq_some_iff (1 / 2) ex1Matrix_isShreddingOf ex1Sigma ex1Tau]
  exact ⟨terminatesAtStepOne_ex1Matrix,
    (isValidReconstruction_ex1_iff ex1Sigma ex1Tau).mpr ⟨rfl, rfl⟩⟩

/-- The combined two-step reconstruction algorithm outputs the singleton `{(ex1Sigma, ex1Tau)}`
on `(ex1Rows, ex1Cols)`. -/
theorem reconstructAll_ex1 :
    reconstructAll 4 (1 / 2) ex1Rows ex1Cols = {(ex1Sigma, ex1Tau)} := by
  ext ⟨σ, τ⟩
  rw [reconstructAll_iff_isValidReconstruction (1 / 2) ex1Matrix_isShreddingOf σ τ,
    isValidReconstruction_ex1_iff, Finset.mem_singleton, Prod.mk.injEq]

/-! ### Second worked `4 × 4` example (duplicate signatures and duplicate columns) -/

/-- Shredded rows `ρ₁, ρ₂, ρ₃, ρ₄` of the second `4 × 4` worked example (`ρ₃ = ρ₄`). -/
def ex2Rows : Fin 4 → Fin 4 → Fin 2
  | 0 => ![1, 0, 0, 0]
  | 1 => ![1, 1, 1, 0]
  | 2 => ![0, 1, 1, 1]
  | 3 => ![0, 1, 1, 1]

/-- Shredded columns `γ₁, γ₂, γ₃, γ₄` of the second `4 × 4` worked example (`γ₃ = γ₄`). -/
def ex2Cols : Fin 4 → Fin 4 → Fin 2
  | 0 => ![1, 0, 0, 1]
  | 1 => ![0, 1, 1, 0]
  | 2 => ![1, 0, 1, 1]
  | 3 => ![1, 0, 1, 1]

/-- The reconstructed `4 × 4` binary matrix of the second worked example
(`M_{(123)} = M_{(1234)}`). -/
def ex2Matrix : Matrix (Fin 4) (Fin 4) (Fin 2) :=
  Matrix.of fun i j ↦
    match i with
    | 0 => ![0, 1, 1, 1] j
    | 1 => ![1, 0, 0, 0] j
    | 2 => ![1, 1, 1, 0] j
    | 3 => ![0, 1, 1, 1] j

/-- First valid row permutation of the second worked example; its inverse is `(123)`. -/
def ex2Sigma1 : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 0 1

/-- Second valid row permutation of the second worked example; its inverse is `(1234)`. -/
def ex2Sigma2 : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1

/-- First valid column permutation of the second worked example; its inverse is `(142)`. -/
def ex2Tau1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3

/-- Second valid column permutation of the second worked example, obtained from `ex2Tau1` by
transposing the two identical column positions `1` and `2`. -/
def ex2Tau2 : Equiv.Perm (Fin 4) := ex2Tau1 * Equiv.swap 1 2

lemma ex2Sigma1_apply (i : Fin 4) : ex2Sigma1 i = ![2, 0, 1, 3] i := by fin_cases i <;> decide

lemma ex2Sigma2_apply (i : Fin 4) : ex2Sigma2 i = ![3, 0, 1, 2] i := by fin_cases i <;> decide

lemma ex2Tau1_apply (j : Fin 4) : ex2Tau1 j = ![1, 3, 2, 0] j := by fin_cases j <;> decide

lemma ex2Tau2_apply (j : Fin 4) : ex2Tau2 j = ![1, 2, 3, 0] j := by fin_cases j <;> decide

/-- Exact Hamming-weight buckets `𝒫_k` of `ex2Cols`: `𝒫_2 = {0, 1}`, `𝒫_3 = {2, 3}`, and all
other buckets are empty. -/
theorem ex2Cols_colWeightBucket (k : ℕ) :
    colWeightBucket ex2Cols k = if k = 2 then {0, 1} else if k = 3 then {2, 3} else ∅ := by
  ext i; rw [mem_colWeightBucket_iff, binaryWeight_def]
  have hw : (∑ r : Fin 4, (ex2Cols i r).val) = ![2, 2, 3, 3] i := by fin_cases i <;> decide
  rw [hw]; clear hw; fin_cases i <;> split_ifs <;> simp_all [eq_comm]

/-- Exact position sub-weight pairs `(s_{j,2}, s_{j,3})` of `ex2Cols`. -/
theorem ex2Cols_posSubWeight (j : Fin 4) :
    (posSubWeight ex2Cols j 2, posSubWeight ex2Cols j 3) =
      ![(1, 2), (1, 0), (1, 2), (1, 2)] j := by
  rw [posSubWeight_def, posSubWeight_def, ex2Cols_colWeightBucket, ex2Cols_colWeightBucket]
  fin_cases j <;> decide

/-- Exact position sub-weight vectors `S_j = posSubWeightVec 4 (1 / 2) ex2Cols j`. -/
theorem ex2Cols_posSubWeightVec (j : Fin 4) (t : Fin (weightWindowLen 4 (1 / 2))) :
    posSubWeightVec 4 (1 / 2) ex2Cols j t =
      if t.val = 0 then 1 else (![2, 0, 2, 2] j) := by
  rw [posSubWeightVec_apply, weightWindowVal_four_half]
  have h := ex2Cols_posSubWeight j
  rcases fin_weightWindowLen_four_half_cases t with ht | ht <;> fin_cases j <;> simp_all

/-- Exact column-position weight classes `I_k` of `ex2Rows`: `I_2 = {0, 3}`, `I_3 = {1, 2}`, and
all other classes are empty. -/
theorem ex2Rows_colPosWeightClass (k : ℕ) :
    colPosWeightClass ex2Rows k = if k = 2 then {0, 3} else if k = 3 then {1, 2} else ∅ := by
  ext i; rw [mem_colPosWeightClass_iff, colPosWeight_def]
  have hw : (∑ r : Fin 4, (ex2Rows r i).val) = ![2, 3, 3, 2] i := by fin_cases i <;> decide
  rw [hw]; clear hw; fin_cases i <;> split_ifs <;> simp_all [eq_comm]

/-- Exact row signature pairs `(t_{j,2}, t_{j,3})` of `ex2Rows`. -/
theorem ex2Rows_rowSigEntry (j : Fin 4) :
    (rowSigEntry ex2Rows j 2, rowSigEntry ex2Rows j 3) =
      ![(1, 0), (1, 2), (1, 2), (1, 2)] j := by
  rw [rowSigEntry_def, rowSigEntry_def, binarySubWeight_def, binarySubWeight_def,
    ex2Rows_colPosWeightClass, ex2Rows_colPosWeightClass]
  fin_cases j <;> decide

/-- Exact row signature vectors `T_j = rowSignature 4 (1 / 2) ex2Rows j`. -/
theorem ex2Rows_rowSignature (j : Fin 4) (t : Fin (weightWindowLen 4 (1 / 2))) :
    rowSignature 4 (1 / 2) ex2Rows j t =
      if t.val = 0 then 1 else (![0, 2, 2, 2] j) := by
  rw [rowSignature_apply, weightWindowVal_four_half]
  have h := ex2Rows_rowSigEntry j
  rcases fin_weightWindowLen_four_half_cases t with ht | ht <;> fin_cases j <;> simp_all

/-- `(ex2Rows, ex2Cols)` is a shredding of `ex2Matrix` witnessed by `(ex2Sigma1, ex2Tau1)`. -/
theorem ex2Matrix_isShreddingOf : IsShreddingOf ex2Matrix ex2Rows ex2Cols := by
  rw [isShreddingOf_iff]
  refine ⟨ex2Sigma1, ex2Tau1, fun i ↦ funext fun j ↦ ?_, fun j ↦ funext fun i ↦ ?_⟩
  · rw [rowVec_apply, ex2Sigma1_apply]; fin_cases i <;> fin_cases j <;> decide
  · rw [colVec_apply, ex2Tau1_apply]; fin_cases j <;> fin_cases i <;> decide

/-- A row permutation `σ` is signature-compatible for the second worked example if and only if
`σ 1 = 0` (placing row `ρ₁` in position `2`). -/
theorem mem_signatureCompatiblePerms_ex2_iff (σ : Equiv.Perm (Fin 4)) :
    σ ∈ signatureCompatiblePerms 4 (1 / 2) ex2Rows ex2Cols ↔ σ 1 = 0 := by
  rw [mem_signatureCompatiblePerms_iff]; constructor
  · intro h
    have h1 := congrFun (h 1) ⟨1, by rw [weightWindowLen_four_half]; omega⟩
    simp only [ex2Rows_rowSignature, ex2Cols_posSubWeightVec, Nat.one_ne_zero, ↓reduceIte] at h1
    generalize σ 1 = r at h1; fin_cases r <;> simp_all
  · intro h1 j; funext t; rw [ex2Rows_rowSignature, ex2Cols_posSubWeightVec]
    rcases fin_weightWindowLen_four_half_cases t with ht | ht
    · simp [ht]
    · simp only [ht, Nat.one_ne_zero, ↓reduceIte]
      by_cases hj : j = 1
      · subst hj; simp [h1]
      · have hne : σ j ≠ 0 := fun h0 ↦ hj (σ.injective (h0.trans h1.symm))
        generalize σ j = r at hne; fin_cases j <;> fin_cases r <;> simp_all

/-- Step one leaves exactly `6` signature-compatible row permutations in the second worked
example, corresponding under inversion to `{(12), (12)(34), (123), (124), (1234), (1243)}`. -/
theorem signatureCompatiblePerms_ex2 :
    signatureCompatiblePerms 4 (1 / 2) ex2Rows ex2Cols =
      {Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 2 3, ex2Sigma1,
        Equiv.swap 1 3 * Equiv.swap 0 1, ex2Sigma2,
        Equiv.swap 2 3 * Equiv.swap 1 3 * Equiv.swap 0 1} := by
  have hperm : ∀ σ : Equiv.Perm (Fin 4),
      σ 1 = 0 ↔ σ ∈ ({Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 2 3, ex2Sigma1,
        Equiv.swap 1 3 * Equiv.swap 0 1, ex2Sigma2,
        Equiv.swap 2 3 * Equiv.swap 1 3 * Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 4))) := by
    decide
  ext σ; rw [mem_signatureCompatiblePerms_ex2_iff, hperm]

/-- The step-two permutation count for `ex2Matrix` at `p = 1 / 2` is `6 = 1! · 3!`. -/
theorem stepTwoPermCount_ex2Matrix : stepTwoPermCount 4 (1 / 2) ex2Matrix = 6 := by
  rw [← card_signatureCompatiblePerms_eq_stepTwoPermCount (1 / 2) ex2Matrix_isShreddingOf,
    signatureCompatiblePerms_ex2]; decide

/-- Step one of the reconstruction algorithm does not terminate on `ex2Matrix` at `p = 1 / 2`. -/
theorem not_terminatesAtStepOne_ex2Matrix : ¬ TerminatesAtStepOne 4 (1 / 2) ex2Matrix := by
  rw [terminatesAtStepOne_iff, ← stepTwoPermCount_eq_one_iff, stepTwoPermCount_ex2Matrix]
  norm_num

/-- Complete classification of valid reconstructions of `(ex2Rows, ex2Cols)`: there are `4` valid
pairs `(σ, τ)`, given by `σ ∈ {ex2Sigma1, ex2Sigma2}` and `τ ∈ {ex2Tau1, ex2Tau2}`. -/
theorem isValidReconstruction_ex2_iff (σ τ : Equiv.Perm (Fin 4)) :
    IsValidReconstruction ex2Rows ex2Cols σ τ ↔
      (σ = ex2Sigma1 ∨ σ = ex2Sigma2) ∧ (τ = ex2Tau1 ∨ τ = ex2Tau2) := by
  constructor
  · intro hvalid
    have hmem : σ ∈ signatureCompatiblePerms 4 (1 / 2) ex2Rows ex2Cols := by
      rw [mem_signatureCompatiblePerms_iff]; exact rowSignature_eq_posSubWeightVec (1 / 2) hvalid
    rw [signatureCompatiblePerms_ex2] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [isValidReconstruction_iff] at hvalid
    have hσ : σ = ex2Sigma1 ∨ σ = ex2Sigma2 := by
      have hbad : ∀ π : Equiv.Perm (Fin 4),
          (∀ i, ex2Rows (π i) 0 = ex2Cols (τ 0) i) →
            (¬ ∃ c : Fin 4, ∀ i, ex2Rows (π i) 0 = ex2Cols c i) → False :=
        fun _ h1 h2 ↦ h2 ⟨τ 0, h1⟩
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hbad _ (fun i ↦ hvalid i 0) (by decide)).elim
      · exact (hbad _ (fun i ↦ hvalid i 0) (by decide)).elim
      · exact Or.inl rfl
      · exact (hbad _ (fun i ↦ hvalid i 0) (by decide)).elim
      · exact Or.inr rfl
      · exact (hbad _ (fun i ↦ hvalid i 0) (by decide)).elim
    refine ⟨hσ, ?_⟩
    have hcol : ∀ i j : Fin 4, ex2Matrix i j = ex2Cols (τ j) i := fun i j ↦
      (by rcases hσ with rfl | rfl <;> fin_cases i <;> fin_cases j <;> decide :
        ex2Matrix i j = ex2Rows (σ i) j).trans (hvalid i j)
    have hτ0 : τ 0 = 1 := by
      have h0 := hcol 0 0; have h1 := hcol 1 0
      revert h0 h1; generalize τ 0 = c; fin_cases c <;> decide
    have hτ3 : τ 3 = 0 := by
      have h0 := hcol 0 3; have h2 := hcol 2 3
      revert h0 h2; generalize τ 3 = c; fin_cases c <;> decide
    have hτ : ∀ π : Equiv.Perm (Fin 4),
        π 0 = 1 → π 3 = 0 → π = ex2Tau1 ∨ π = ex2Tau2 := by decide
    exact hτ τ hτ0 hτ3
  · rintro ⟨rfl | rfl, rfl | rfl⟩ <;> rw [isValidReconstruction_iff] <;>
      intro i j <;> fin_cases i <;> fin_cases j <;> decide

/-- There are exactly `4` valid reconstruction pairs `(σ, τ)` for `(ex2Rows, ex2Cols)`. -/
theorem card_validReconstructions_ex2 :
    (Finset.univ.filter fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) ↦
      IsValidReconstruction ex2Rows ex2Cols p.1 p.2).card = 4 := by
  have hfilt : (Finset.univ.filter fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) ↦
      IsValidReconstruction ex2Rows ex2Cols p.1 p.2) =
      ({ex2Sigma1, ex2Sigma2} : Finset (Equiv.Perm (Fin 4))) ×ˢ
        ({ex2Tau1, ex2Tau2} : Finset (Equiv.Perm (Fin 4))) := by
    ext ⟨σ, τ⟩; simp [isValidReconstruction_ex2_iff]
  rw [hfilt, Finset.card_product, Finset.card_pair (by decide), Finset.card_pair (by decide)]

/-- Every valid reconstruction of `(ex2Rows, ex2Cols)` produces `ex2Matrix`. -/
theorem reconstructedMatrix_ex2_eq {σ τ : Equiv.Perm (Fin 4)}
    (h : IsValidReconstruction ex2Rows ex2Cols σ τ) :
    reconstructedMatrix ex2Rows σ = ex2Matrix := by
  have hσ := ((isValidReconstruction_ex2_iff σ τ).mp h).1
  refine Matrix.ext fun i j ↦ ?_; rw [reconstructedMatrix_apply]
  rcases hσ with rfl | rfl <;> fin_cases i <;> fin_cases j <;> decide

/-- `ex2Matrix` is not uniquely reconstructible. -/
theorem not_isUniquelyReconstructible_ex2Matrix : ¬ IsUniquelyReconstructible ex2Matrix := by
  refine not_isUniquelyReconstructible_of_not_injective_rowVec fun hinj ↦ ?_
  have heq : rowVec ex2Matrix 0 = rowVec ex2Matrix 3 := funext fun j ↦ by
    rw [rowVec_apply, rowVec_apply]; fin_cases j <;> decide
  exact absurd (hinj heq) (by decide)

/-- `ex2Matrix` is nonzero. -/
theorem ex2Matrix_ne_zero : ex2Matrix ≠ 0 := fun h ↦ by
  have := congrFun (congrFun h 0) 1; simp [ex2Matrix] at this

/-- Part one of the reconstruction algorithm returns `none` on `(ex2Rows, ex2Cols)`, passing
control to part two. -/
theorem partOneReconstruct_ex2 :
    partOneReconstruct 4 (1 / 2) ex2Rows ex2Cols = none := by
  cases h : partOneReconstruct 4 (1 / 2) ex2Rows ex2Cols with
  | none => rfl
  | some _ => exact absurd ((partOneReconstruct_isSome_iff (1 / 2)
      ex2Matrix_isShreddingOf).mp (by rw [h]; rfl)) not_terminatesAtStepOne_ex2Matrix

/-- The unique nontrivial equal-column index class of `ex2Matrix` is `{1, 2}`. -/
theorem nontrivialColEquivClasses_ex2Matrix :
    nontrivialColEquivClasses ex2Matrix = {{1, 2}} := by
  have hcol : ∀ j k : Fin 4, colVec ex2Matrix j = colVec ex2Matrix k ↔
      j = k ∨ j = 1 ∧ k = 2 ∨ j = 2 ∧ k = 1 := fun j k ↦ by
    simp only [funext_iff, colVec_apply]; fin_cases j <;> fin_cases k <;> decide
  have hflt : (Finset.univ.filter fun j ↦ colVec ex2Matrix j = colVec ex2Matrix 1) = {1, 2} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcol]; fin_cases j <;> decide
  rw [nontrivialColEquivClasses_def]; ext I
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨v, rfl⟩, hcard⟩
    rcases Finset.one_lt_card.mp hcard with ⟨a, ha, b, hb, hab⟩
    have ha' : colVec ex2Matrix a = v := (Finset.mem_filter.mp ha).2
    have hb' : colVec ex2Matrix b = v := (Finset.mem_filter.mp hb).2
    have h1 : v = colVec ex2Matrix 1 := by
      rcases (hcol a b).mp (ha'.trans hb'.symm) with rfl | ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hab
      · exact ha'.symm
      · exact hb'.symm
    rw [h1, hflt]
  · rintro rfl; exact ⟨⟨colVec ex2Matrix 1, hflt⟩, by decide⟩

/-- The column-symmetry subgroup of `ex2Matrix` consists of the identity and the transposition
swapping columns `1` and `2`. -/
theorem colSymmFinset_ex2Matrix :
    colSymmFinset ex2Matrix = {1, Equiv.swap 1 2} := by
  have hperm : ∀ π : Equiv.Perm (Fin 4),
      (∀ j i : Fin 4, ex2Matrix i (π j) = ex2Matrix i j) ↔ π = 1 ∨ π = Equiv.swap 1 2 := by
    decide
  ext π
  rw [mem_colSymmFinset_iff, mem_colSymmGroup_iff, Finset.mem_insert, Finset.mem_singleton]
  simpa only [funext_iff, colVec_apply] using hperm π

/-- Part two of the reconstruction algorithm outputs all `4` valid reconstruction pairs on
`(ex2Rows, ex2Cols)`. -/
theorem partTwoReconstruct_ex2 :
    partTwoReconstruct 4 (1 / 2) ex2Rows ex2Cols =
      ({ex2Sigma1, ex2Sigma2} : Finset (Equiv.Perm (Fin 4))) ×ˢ
        ({ex2Tau1, ex2Tau2} : Finset (Equiv.Perm (Fin 4))) := by
  ext ⟨σ, τ⟩
  rw [partTwoReconstruct_iff_isValidReconstruction (1 / 2) ex2Rows ex2Cols σ τ,
    isValidReconstruction_ex2_iff]
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]

/-- The combined two-step reconstruction algorithm outputs all `4` valid reconstruction pairs on
`(ex2Rows, ex2Cols)`. -/
theorem reconstructAll_ex2 :
    reconstructAll 4 (1 / 2) ex2Rows ex2Cols =
      ({ex2Sigma1, ex2Sigma2} : Finset (Equiv.Perm (Fin 4))) ×ˢ
        ({ex2Tau1, ex2Tau2} : Finset (Equiv.Perm (Fin 4))) := by
  ext ⟨σ, τ⟩
  rw [reconstructAll_iff_isValidReconstruction (1 / 2) ex2Matrix_isShreddingOf σ τ,
    isValidReconstruction_ex2_iff]
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]

/-! ### Sharpness witness: distinct rows and columns do not imply unique reconstructibility -/

/-- The rows of the `n × n` binary identity matrix are pairwise distinct. -/
theorem injective_rowVec_one (n : ℕ) :
    Function.Injective (rowVec (1 : Matrix (Fin n) (Fin n) (Fin 2))) := fun i₁ i₂ h ↦ by
  have hi := congrFun h i₁; simp only [rowVec_apply, Matrix.one_apply_eq] at hi
  by_contra hne; rw [Matrix.one_apply_ne (Ne.symm hne)] at hi; exact absurd hi (by decide)

/-- The columns of the `n × n` binary identity matrix are pairwise distinct. -/
theorem injective_colVec_one (n : ℕ) :
    Function.Injective (colVec (1 : Matrix (Fin n) (Fin n) (Fin 2))) := fun j₁ j₂ h ↦ by
  have hj := congrFun h j₁; simp only [colVec_apply, Matrix.one_apply_eq] at hj
  by_contra hne; rw [Matrix.one_apply_ne hne] at hj; exact absurd hj (by decide)

/-- For every `n ≥ 2`, the `n × n` binary identity matrix is not uniquely reconstructible
despite having pairwise distinct rows and pairwise distinct columns. -/
theorem not_isUniquelyReconstructible_one {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsUniquelyReconstructible (1 : Matrix (Fin n) (Fin n) (Fin 2)) := by
  rw [not_isUniquelyReconstructible_iff]
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  refine ⟨Equiv.swap i₀ i₁, Equiv.swap i₀ i₁, fun h ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · have hswap := DFunLike.congr_fun (congrArg Prod.fst h) i₀; simp [hne.symm] at hswap
  · simp only [permuteRowsCols_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]

end Papers.arxiv_2310_16715
