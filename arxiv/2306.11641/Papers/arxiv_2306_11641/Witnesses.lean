module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cathy Yuanchen Li, Emily Wenger, Zeyuan
   Allen-Zhu, Francois Charton, Kristin Lauter, "SALSA VERDE: a machine learning attack on
   Learning With Errors with sparse small secrets", arXiv:2306.11641,
   https://arxiv.org/abs/2306.11641. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11641.Defs
public import Papers.arxiv_2306_11641.Preprocessing
public import Papers.arxiv_2306_11641.SecretRecovery
public import Papers.arxiv_2306_11641.Reductions
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses

Unconditional joint-hypothesis non-vacuity and positive/negative sharpness witnesses for the
definitions and main theorems of `Papers.arxiv_2306_11641`, instantiated on concrete LWE
parameters including `q = 3329` (`main.tex:628`, Table 8) and `ω = 10` (`main.tex:241`).

## Main results

* `Papers.arxiv_2306_11641.witness_lwe_preprocessing_and_permutation`: joint non-vacuity of
  `IsTernarySecret`, `LweBatch.Satisfies`, `preprocessBatch_satisfies`,
  `permuteBatch_satisfies_iff`, and `abs_det_verdeLatticeMatrix` on `n = 4, q = 3329, ω = 10`.
* `Papers.arxiv_2306_11641.witness_distinguishers`: joint witness verifying both invariance and
  separation for single-bit and two-bit distinguishers on `q = 3329`.
* `Papers.arxiv_2306_11641.witness_noMod_positive_and_negative`: concrete `IsNoMod` sample and
  concrete modular wrap-around (`¬ IsNoMod`) sample on `q = 3329` with nonzero error `e = 5`.
* `Papers.arxiv_2306_11641.witness_reductions`: joint witness for dimension reduction, strict
  Hamming-weight decrease under `flipSample`, and strict without-replacement vs. with-replacement
  separation at `n = 256, h = 8, k = 2`.
-/

public section

namespace Papers.arxiv_2306_11641

open scoped Matrix

/-- Concrete sparse binary secret `![1, 0, 1, 0]` of dimension `4` and Hamming weight `2`. -/
def witnessBinarySecret : Fin 4 → ℤ :=
  ![1, 0, 1, 0]

/-- Concrete sparse ternary secret `![1, 0, -1, 1]` of dimension `4` and nonzero count `3`. -/
def witnessTernarySecret : Fin 4 → ℤ :=
  ![1, 0, -1, 1]

/-- Joint non-vacuity witness for ternary LWE batches, lattice preprocessing, covolume
preservation (`ω = 10, q = 3329`), and column permutation invariance. -/
theorem witness_lwe_preprocessing_and_permutation :
    ∃ (batch : LweBatch 4 4 3329) (e : Fin 4 → ℤ)
      (R C Aint : Matrix (Fin 4) (Fin 4) ℤ) (σ : Equiv.Perm (Fin 4)),
      IsTernarySecret witnessTernarySecret ∧
      ¬ IsBinarySecret witnessTernarySecret ∧
      hammingNorm witnessTernarySecret = 3 ∧
      batch.Satisfies witnessTernarySecret e ∧
      (preprocessBatch R C batch).Satisfies witnessTernarySecret (R *ᵥ e) ∧
      (permuteBatch σ batch).Satisfies (permuteSecret σ witnessTernarySecret) e ∧
      hammingNorm (permuteSecret σ witnessTernarySecret) = 3 ∧
      |(verdeLatticeMatrix 10 3329 Aint).det| = (10 * 3329 : ℤ) ^ 4 := by
  let Aint : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of fun i j ↦ ((i.val + 1 : ℕ) * 10 + (j.val + 1 : ℕ) : ℤ)
  let A : Matrix (Fin 4) (Fin 4) (ZMod 3329) := intMatToZMod 3329 Aint
  let e : Fin 4 → ℤ := ![3, -2, 5, -1]
  let batch : LweBatch 4 4 3329 :=
    ⟨A, A *ᵥ intVecToZMod 3329 witnessTernarySecret + intVecToZMod 3329 e⟩
  let R : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i.val + 1 = j.val then -1 else 0
  let C : Matrix (Fin 4) (Fin 4) ℤ := 1
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  have htern : IsTernarySecret witnessTernarySecret := by
    rw [isTernarySecret_iff]
    intro i
    fin_cases i <;> simp [witnessTernarySecret]
  have hnotbin : ¬ IsBinarySecret witnessTernarySecret := by
    rw [isBinarySecret_iff]
    intro h
    have h2 := h 2
    simp [witnessTernarySecret] at h2
  have hnorm : hammingNorm witnessTernarySecret = 3 := by
    decide
  have hsat : batch.Satisfies witnessTernarySecret e := by
    rw [LweBatch.satisfies_iff]
  refine ⟨batch, e, R, C, Aint, σ, htern, hnotbin, hnorm, hsat,
    preprocessBatch_satisfies R C hsat,
    (permuteBatch_satisfies_iff σ batch witnessTernarySecret e).mpr hsat, ?_, ?_⟩
  · rw [hammingNorm_permuteSecret, hnorm]
  · rw [abs_det_verdeLatticeMatrix]
    norm_num

/-- Joint non-vacuity and separation witness for single-bit and two-bit distinguishers on
`q = 3329` (`main.tex:312,318,339`). -/
theorem witness_distinguishers :
    let a : Fin 4 → ZMod 3329 := ![100, 200, 300, 400]
    let K : ℤ := 1500
    let c : ZMod 3329 := 500
    (a + (K : ZMod 3329) • Pi.single 1 1) ⬝ᵥ intVecToZMod 3329 witnessTernarySecret =
      a ⬝ᵥ intVecToZMod 3329 witnessTernarySecret ∧
    3 * (3329 : ℤ) <
      10 * |(((a + (K : ZMod 3329) • Pi.single 0 1) ⬝ᵥ intVecToZMod 3329 witnessTernarySecret -
        a ⬝ᵥ intVecToZMod 3329 witnessTernarySecret).valMinAbs)| ∧
    swapCoords a 0 3 ⬝ᵥ intVecToZMod 3329 witnessTernarySecret =
      a ⬝ᵥ intVecToZMod 3329 witnessTernarySecret ∧
    swapCoords a 0 2 ⬝ᵥ intVecToZMod 3329 witnessTernarySecret ≠
      a ⬝ᵥ intVecToZMod 3329 witnessTernarySecret ∧
    shiftPair a 0 3 c ⬝ᵥ intVecToZMod 3329 witnessTernarySecret =
      a ⬝ᵥ intVecToZMod 3329 witnessTernarySecret ∧
    shiftPair a 0 2 c ⬝ᵥ intVecToZMod 3329 witnessTernarySecret ≠
      a ⬝ᵥ intVecToZMod 3329 witnessTernarySecret := by
  intro a K c
  have htern : IsTernarySecret witnessTernarySecret := by
    rw [isTernarySecret_iff]
    intro i
    fin_cases i <;> simp [witnessTernarySecret]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact singleBitDistinguisher_eq_of_zero a (by decide : witnessTernarySecret 1 = 0) _
  · exact singleBitDistinguisher_gap_of_range a htern
      (by decide : witnessTernarySecret 0 ≠ 0) (by norm_num) (by norm_num)
  · exact swapCoords_invariance_of_eq a
      (by decide : witnessTernarySecret 0 = witnessTernarySecret 3)
  · exact swapCoords_ne_of_ternary_ne htern
      (by decide : witnessTernarySecret 0 ≠ 0)
      (by decide : witnessTernarySecret 2 ≠ 0)
      (by decide : witnessTernarySecret 0 ≠ witnessTernarySecret 2)
      (by decide : (2 : ZMod 3329) * (a 2 - a 0) ≠ 0)
  · exact shiftPair_invariance_of_eq a
      (by decide : witnessTernarySecret 0 = witnessTernarySecret 3) c
  · exact shiftPair_ne_of_ternary_ne a htern
      (by decide : witnessTernarySecret 0 ≠ 0)
      (by decide : witnessTernarySecret 2 ≠ 0)
      (by decide : witnessTernarySecret 0 ≠ witnessTernarySecret 2)
      (by decide : (2 : ZMod 3329) * c ≠ 0)

/-- Positive and negative sharpness witness for `IsNoMod` on `q = 3329` with nonzero error `e = 5`:
`sample₁` has no modular wrap-around (`IsNoMod` holds, residual `-5`), while `sample₂` wraps around
modulo `3329` (`¬ IsNoMod`, residual `3324`). -/
theorem witness_noMod_positive_and_negative :
    ∃ (sample₁ sample₂ : LweSample 4 3329),
      sample₁.Satisfies witnessTernarySecret 5 ∧
      IsNoMod 3329 sample₁.a sample₁.b witnessTernarySecret ∧
      noModResidual 3329 sample₁.a sample₁.b witnessTernarySecret = -5 ∧
      sample₂.Satisfies witnessTernarySecret 5 ∧
      ¬ IsNoMod 3329 sample₂.a sample₂.b witnessTernarySecret ∧
      noModResidual 3329 sample₂.a sample₂.b witnessTernarySecret = 3324 := by
  let a₁ : Fin 4 → ZMod 3329 := ![100, 200, 50, 30]
  let sample₁ : LweSample 4 3329 :=
    ⟨a₁, a₁ ⬝ᵥ intVecToZMod 3329 witnessTernarySecret + (5 : ZMod 3329)⟩
  let a₂ : Fin 4 → ZMod 3329 := ![1000, 200, 0, 1000]
  let sample₂ : LweSample 4 3329 :=
    ⟨a₂, a₂ ⬝ᵥ intVecToZMod 3329 witnessTernarySecret + (5 : ZMod 3329)⟩
  have hsat₁ : sample₁.Satisfies witnessTernarySecret 5 := by
    rw [LweSample.satisfies_iff]; norm_cast
  have hsat₂ : sample₂.Satisfies witnessTernarySecret 5 := by
    rw [LweSample.satisfies_iff]; norm_cast
  have hdot₁ : centeredDot 3329 a₁ witnessTernarySecret = 80 := by
    rw [centeredDot_eq_sum]
    decide
  have hdot₂ : centeredDot 3329 a₂ witnessTernarySecret = 2000 := by
    rw [centeredDot_eq_sum]
    decide
  have hb₁ : sample₁.b.valMinAbs = 85 := by decide
  have hb₂ : sample₂.b.valMinAbs = -1324 := by decide
  have hres₁ : noModResidual 3329 sample₁.a sample₁.b witnessTernarySecret = -5 := by
    rw [noModResidual_eq_sub, show sample₁.a = a₁ from rfl, hdot₁, hb₁]
    norm_num
  have hres₂ : noModResidual 3329 sample₂.a sample₂.b witnessTernarySecret = 3324 := by
    rw [noModResidual_eq_sub, show sample₂.a = a₂ from rfl, hdot₂, hb₂]
    norm_num
  refine ⟨sample₁, sample₂, hsat₁, ?_, hres₁, hsat₂, ?_, hres₂⟩
  · rw [isNoMod_iff, hres₁]
    norm_num
  · rw [isNoMod_iff, hres₂]
    norm_num

/-- Joint non-vacuity witness for dimension reduction, strict Hamming-weight reduction via
bit-flipping (`h = 2 → 1`), and strict without-replacement vs. with-replacement separation at
`n = 256, h = 8, k = 2` (`main.tex:191,769,779,787`). -/
theorem witness_reductions :
    ∃ (sample : LweSample 4 3329) (Z S : Finset (Fin 4)),
      IsBinarySecret witnessBinarySecret ∧
      sample.Satisfies witnessBinarySecret 7 ∧
      Fintype.card {i : Fin 4 // i ∉ Z} = 2 ∧
      hammingNorm (dimReduceVec Z witnessBinarySecret) = 2 ∧
      (flipSample S sample).Satisfies (flipSecret S witnessBinarySecret) 7 ∧
      hammingNorm (flipSecret S witnessBinarySecret) < hammingNorm witnessBinarySecret ∧
      (((256 - 8).choose 2 : ℝ) / ((256 : ℕ).choose 2 : ℝ)) <
        (((256 - 8 : ℕ) : ℝ) / (256 : ℝ)) ^ 2 := by
  let a : Fin 4 → ZMod 3329 := ![40, 15, 25, 90]
  let sample : LweSample 4 3329 :=
    ⟨a, a ⬝ᵥ intVecToZMod 3329 witnessBinarySecret + (7 : ZMod 3329)⟩
  let Z : Finset (Fin 4) := {1, 3}
  let S : Finset (Fin 4) := {0, 1, 2}
  have hbin : IsBinarySecret witnessBinarySecret := by
    rw [isBinarySecret_iff]
    intro i
    fin_cases i <;> simp [witnessBinarySecret]
  have hsat : sample.Satisfies witnessBinarySecret 7 := by
    rw [LweSample.satisfies_iff]; norm_cast
  have hZ : ∀ i ∈ Z, witnessBinarySecret i = 0 := by
    intro i hi
    fin_cases i <;> simp [Z, witnessBinarySecret] at hi ⊢
  refine ⟨sample, Z, S, hbin, hsat, ?_, ?_, flipSample_satisfies S hsat, ?_, ?_⟩
  · rw [card_dimReduceIndex Z]
    decide
  · rw [dimReduce_hammingNorm Z hZ]
    decide
  · rw [hammingNorm_flipSecret_lt_iff S hbin]
    decide
  · exact choose_div_choose_lt_pow (n := 256) (h := 8) (k := 2) (by norm_num) (by norm_num)
      (by norm_num)

end Papers.arxiv_2306_11641
