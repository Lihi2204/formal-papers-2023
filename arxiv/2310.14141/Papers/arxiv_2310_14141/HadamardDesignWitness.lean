module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro H. G. Lugão, Renato Portugal,
   "Quantum search by continuous-time quantum walk on t-designs", arXiv:2310.14141 (v1),
   https://arxiv.org/abs/2310.14141v1, DOI: https://doi.org/10.1007/s11128-024-04355-4. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.Hadamard
public import Papers.arxiv_2310_14141.SpectralDecomposition

/-!
# Constructive Hadamard Symmetric Design Witnesses

This module constructs an explicit infinite family of symmetric `2`-designs from Sylvester
Hadamard matrices under standard Lean axioms, instantiating the spectral decomposition of
`Papers.arxiv_2310_14141.SpectralDecomposition` on arbitrary members of the family (`n ≥ 1`) as
well as on the concrete Fano `2-(7, 3, 1)` design (`n = 1`, 14-vertex Heawood Levi graph) and the
Hadamard `2-(15, 7, 3)` design (`n = 2`, 30-vertex Levi graph with integral spectrum
`{7, 2, -2, -7}`).

## Main declarations

- **Infinite Sylvester Hadamard family**:
  `Papers.arxiv_2310_14141.isNormalizedHadamard_hadamardPowTwo`,
  `sylvesterSymmetricDesign`, `sylvesterSymmetricDesign_def`,
  `isSymmetricBIBD_sylvesterSymmetricDesign`, `isTDesign_sylvesterSymmetricDesign`,
  `card_sylvesterSymmetricDesign`, `designReplication_sylvester`, `designPairCount_two`,
  `designEigenvalue_sylvester`, `spectrum_sylvesterLeviGraph`.
- **Concrete Fano `2-(7, 3, 1)` witness**: `fanoSymmetricDesign`, `fanoSymmetricDesign_def`,
  `fanoSymmetricDesign_eq_hadamardEight`, `isTDesign_fanoSymmetricDesign`,
  `isSymmetricBIBD_fanoSymmetricDesign`, `card_fanoSymmetricDesign`, `spectrum_fanoLeviGraph`.
- **Concrete Hadamard `2-(15, 7, 3)` witness**: `hadamardFifteenDesign`,
  `hadamardFifteenDesign_def`, `isTDesign_hadamardFifteenDesign`,
  `isSymmetricBIBD_hadamardFifteenDesign`, `card_hadamardFifteenDesign`,
  `spectrum_hadamardFifteenLeviGraph`.

## Source correspondence

Provides explicit non-vacuity and concrete counterexample witnesses for Section 2 and Section 3
of Lugão and Portugal
(arXiv:2310.14141v1, `sn-article.tex`).

## Formalization Notes

None.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2310_14141

section SylvesterFamilyAndWitness

private lemma isNormalizedHadamard_reindex_finCongr {m n : ℕ} (h : m = n)
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsNormalizedHadamard) :
    (Matrix.reindex (finCongr h) (finCongr h) H).IsNormalizedHadamard := by
  rw [Matrix.isNormalizedHadamard_iff]
  refine ⟨hH.isHadamard.reindex (finCongr h) (finCongr h), fun i j hi ↦ ?_, fun i j hj ↦ ?_⟩
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hH.row_zero ((finCongr h).symm j) hi
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hH.col_zero ((finCongr h).symm i) hj

/-- Every Sylvester Hadamard matrix `Matrix.hadamardPowTwo k` of order `2 ^ k` is normalized
Hadamard (row `0` and column `0` consist of `1`s). -/
theorem isNormalizedHadamard_hadamardPowTwo (k : ℕ) :
    (Matrix.hadamardPowTwo k).IsNormalizedHadamard := by
  induction k with
  | zero =>
    rw [Matrix.hadamardPowTwo_zero, Matrix.isNormalizedHadamard_iff]
    exact ⟨Matrix.isHadamard_hadamardOne, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  | succ k ih =>
    rw [Matrix.hadamardPowTwo_succ]
    exact isNormalizedHadamard_reindex_finCongr _ ih.sylvesterDouble

/-- Explicit infinite family of symmetric Hadamard `2`-designs of parameters
`2-(4 * 2^n - 1, 2 * 2^n - 1, 2^n - 1)` constructed from `Matrix.hadamardPowTwo (n + 2)` and
`Matrix.hadamardDesignFinset`. -/
@[expose] def sylvesterSymmetricDesign (n : ℕ) : Finset (Finset (Fin (4 * 2 ^ n - 1))) :=
  Matrix.hadamardDesignFinset
    (Matrix.reindex (finCongr (by ring : 2 ^ (n + 2) = 4 * 2 ^ n))
      (finCongr (by ring : 2 ^ (n + 2) = 4 * 2 ^ n)) (Matrix.hadamardPowTwo (n + 2)))

/-- Definitional unfolding of `sylvesterSymmetricDesign`. -/
theorem sylvesterSymmetricDesign_def (n : ℕ) :
    sylvesterSymmetricDesign n = Matrix.hadamardDesignFinset
      (Matrix.reindex (finCongr (by ring : 2 ^ (n + 2) = 4 * 2 ^ n))
        (finCongr (by ring : 2 ^ (n + 2) = 4 * 2 ^ n)) (Matrix.hadamardPowTwo (n + 2))) := rfl

/-- For every `n ≥ 1`, `sylvesterSymmetricDesign n` is a symmetric
`(4 * 2^n - 1, 2 * 2^n - 1, 2^n - 1)`-BIBD. -/
theorem isSymmetricBIBD_sylvesterSymmetricDesign {n : ℕ} (hn : 1 ≤ n) :
    (sylvesterSymmetricDesign n).IsSymmetricBIBD
      (4 * 2 ^ n - 1) (2 * 2 ^ n - 1) (2 ^ n - 1) := by
  have hm : 2 ≤ 2 ^ n :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
  have hnorm : (Matrix.reindex (finCongr (by ring : 2 ^ (n + 2) = 4 * 2 ^ n))
      (finCongr (by ring : 2 ^ (n + 2) = 4 * 2 ^ n))
      (Matrix.hadamardPowTwo (n + 2))).IsNormalizedHadamard :=
    isNormalizedHadamard_reindex_finCongr _ (isNormalizedHadamard_hadamardPowTwo (n + 2))
  exact hnorm.isSymmetricBIBD_hadamardDesignFinset hm

/-- For every `n ≥ 1`, `sylvesterSymmetricDesign n` is a
`2-(4 * 2^n - 1, 2 * 2^n - 1, 2^n - 1)`-design. -/
theorem isTDesign_sylvesterSymmetricDesign {n : ℕ} (hn : 1 ≤ n) :
    (sylvesterSymmetricDesign n).IsTDesign 2 (4 * 2 ^ n - 1) (2 * 2 ^ n - 1) (2 ^ n - 1) :=
  (isSymmetricBIBD_sylvesterSymmetricDesign hn).isTDesign

/-- For every `n ≥ 1`, `sylvesterSymmetricDesign n` has `4 * 2^n - 1` blocks. -/
theorem card_sylvesterSymmetricDesign {n : ℕ} (hn : 1 ≤ n) :
    #(sylvesterSymmetricDesign n) = 4 * 2 ^ n - 1 :=
  (isSymmetricBIBD_sylvesterSymmetricDesign hn).card_blocks

/-- At `t = 2`, the pair-count parameter `designPairCount 2 v k l` equals `l`. -/
@[simp, grind =]
theorem designPairCount_two (v k l : ℕ) : designPairCount 2 v k l = l := by
  simp [designPairCount_def]

/-- Replication number `r = 2 * 2^n - 1` of `sylvesterSymmetricDesign n` for `n ≥ 1`. -/
theorem designReplication_sylvester {n : ℕ} (hn : 1 ≤ n) :
    designReplication 2 (4 * 2 ^ n - 1) (2 * 2 ^ n - 1) (2 ^ n - 1) = 2 * 2 ^ n - 1 := by
  have hm : 2 ≤ 2 ^ n :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
  exact symmetric_replication_eq_blockSize le_rfl (by omega)
    (isTDesign_sylvesterSymmetricDesign hn) (card_sylvesterSymmetricDesign hn)

/-- Closed-form eigenvalues `![2 * 2^n - 1, √(2^n), -√(2^n), -(2 * 2^n - 1)]` of the Levi graph of
`sylvesterSymmetricDesign n` for `n ≥ 1`. -/
theorem designEigenvalue_sylvester {n : ℕ} (hn : 1 ≤ n) :
    designEigenvalue 2 (4 * 2 ^ n - 1) (2 * 2 ^ n - 1) (2 ^ n - 1) =
      ![((2 * 2 ^ n - 1 : ℕ) : ℝ), Real.sqrt ((2 : ℝ) ^ n),
        -Real.sqrt ((2 : ℝ) ^ n), -((2 * 2 ^ n - 1 : ℕ) : ℝ)] := by
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have h2pow : 1 ≤ 2 * 2 ^ n := by omega
  have hsub : ((designReplication 2 (4 * 2 ^ n - 1) (2 * 2 ^ n - 1) (2 ^ n - 1) : ℝ) -
      (designPairCount 2 (4 * 2 ^ n - 1) (2 * 2 ^ n - 1) (2 ^ n - 1) : ℝ)) = (2 : ℝ) ^ n := by
    rw [designReplication_sylvester hn, designPairCount_two,
      Nat.cast_sub h2pow, Nat.cast_sub hpow]
    push_cast
    ring
  rw [designEigenvalue_def, hsub]

private lemma spectrum_designLeviGraph_of_sqrt {V : Type*} [Fintype V] [DecidableEq V]
    {v k l : ℕ} {B : Finset (Finset V)} (htv : 2 ≤ v) (hB : B.IsTDesign 2 v k l)
    (hsym : #B = v) {s : ℝ}
    (hs : Real.sqrt ((designReplication 2 v k l : ℝ) - (l : ℝ)) = s) :
    (∀ θ : ℝ, θ ∈ (designLeviGraph V B).spectrumMultiset ↔
        θ = (k : ℝ) ∨ θ = s ∨ θ = -s ∨ θ = -(k : ℝ)) ∧
      (designLeviGraph V B).eigenvalueMultiplicity (k : ℝ) = 1 ∧
      (designLeviGraph V B).eigenvalueMultiplicity s = v - 1 ∧
      (designLeviGraph V B).eigenvalueMultiplicity (-s) = v - 1 ∧
      (designLeviGraph V B).eigenvalueMultiplicity (-(k : ℝ)) = 1 := by
  have hm0 := eigenvalueMultiplicity_designLeviGraph_zero le_rfl htv hB hsym
  have hm1 := eigenvalueMultiplicity_designLeviGraph_one le_rfl htv hB hsym
  have hm2 := eigenvalueMultiplicity_designLeviGraph_two le_rfl htv hB hsym
  have hm3 := eigenvalueMultiplicity_designLeviGraph_three le_rfl htv hB hsym
  refine ⟨fun θ ↦ ?_, by simpa using hm0, by simpa [hs] using hm1,
    by simpa [hs] using hm2, by simpa using hm3⟩
  rw [mem_spectrumMultiset_designLeviGraph_iff le_rfl htv hB hsym]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [hs]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [hs]⟩
    · exact ⟨2, by simp [hs]⟩
    · exact ⟨3, by simp⟩

/-- Spectrum and eigenvalue multiplicities of the Levi graph of `sylvesterSymmetricDesign n`
(`n ≥ 1`): eigenvalues `{±(2 * 2^n - 1), ±√(2^n)}` with multiplicities `1, 4 * 2^n - 2,
4 * 2^n - 2, 1`. -/
theorem spectrum_sylvesterLeviGraph {n : ℕ} (hn : 1 ≤ n) :
    let G := designLeviGraph (Fin (4 * 2 ^ n - 1)) (sylvesterSymmetricDesign n)
    (∀ θ : ℝ, θ ∈ G.spectrumMultiset ↔
        θ = ((2 * 2 ^ n - 1 : ℕ) : ℝ) ∨ θ = Real.sqrt ((2 : ℝ) ^ n) ∨
          θ = -Real.sqrt ((2 : ℝ) ^ n) ∨ θ = -((2 * 2 ^ n - 1 : ℕ) : ℝ)) ∧
      G.eigenvalueMultiplicity ((2 * 2 ^ n - 1 : ℕ) : ℝ) = 1 ∧
      G.eigenvalueMultiplicity (Real.sqrt ((2 : ℝ) ^ n)) = 4 * 2 ^ n - 2 ∧
      G.eigenvalueMultiplicity (-Real.sqrt ((2 : ℝ) ^ n)) = 4 * 2 ^ n - 2 ∧
      G.eigenvalueMultiplicity (-((2 * 2 ^ n - 1 : ℕ) : ℝ)) = 1 := by
  intro G
  have hm : 2 ≤ 2 ^ n :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
  have hpow : 1 ≤ 2 ^ n := by omega
  have h2pow : 1 ≤ 2 * 2 ^ n := by omega
  have hs : Real.sqrt ((designReplication 2 (4 * 2 ^ n - 1) (2 * 2 ^ n - 1) (2 ^ n - 1) : ℝ) -
      ((2 ^ n - 1 : ℕ) : ℝ)) = Real.sqrt ((2 : ℝ) ^ n) := by
    congr 1
    rw [designReplication_sylvester hn, Nat.cast_sub h2pow, Nat.cast_sub hpow]
    push_cast; ring
  have hmult : 4 * 2 ^ n - 1 - 1 = 4 * 2 ^ n - 2 := by omega
  have hspec := spectrum_designLeviGraph_of_sqrt (by omega)
    (isTDesign_sylvesterSymmetricDesign hn) (card_sylvesterSymmetricDesign hn) hs
  rwa [hmult] at hspec

/-- Concrete Fano plane `2-(7, 3, 1)` symmetric design obtained at `n = 1` of
`sylvesterSymmetricDesign`. -/
@[expose] def fanoSymmetricDesign : Finset (Finset (Fin 7)) := sylvesterSymmetricDesign 1

/-- Definitional unfolding of `fanoSymmetricDesign`. -/
theorem fanoSymmetricDesign_def : fanoSymmetricDesign = sylvesterSymmetricDesign 1 := rfl

/-- `fanoSymmetricDesign` coincides with `Matrix.hadamardDesignFinset Matrix.hadamardEight`. -/
theorem fanoSymmetricDesign_eq_hadamardEight :
    fanoSymmetricDesign = Matrix.hadamardDesignFinset (m := 2) Matrix.hadamardEight := by
  have hmat : Matrix.reindex (finCongr (by ring : 2 ^ (1 + 2) = 4 * 2 ^ 1))
      (finCongr (by ring : 2 ^ (1 + 2) = 4 * 2 ^ 1))
      (Matrix.hadamardPowTwo (1 + 2)) = Matrix.hadamardEight := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [fanoSymmetricDesign_def, sylvesterSymmetricDesign_def, hmat]

/-- `fanoSymmetricDesign` is a concrete `2-(7, 3, 1)`-design. -/
theorem isTDesign_fanoSymmetricDesign :
    fanoSymmetricDesign.IsTDesign 2 7 3 1 := isTDesign_sylvesterSymmetricDesign (n := 1) le_rfl

/-- `fanoSymmetricDesign` is a concrete symmetric `(7, 3, 1)`-BIBD. -/
theorem isSymmetricBIBD_fanoSymmetricDesign :
    fanoSymmetricDesign.IsSymmetricBIBD 7 3 1 :=
  isSymmetricBIBD_sylvesterSymmetricDesign (n := 1) le_rfl

/-- `fanoSymmetricDesign` has `7` blocks. -/
theorem card_fanoSymmetricDesign :
    #fanoSymmetricDesign = 7 := card_sylvesterSymmetricDesign (n := 1) le_rfl

/-- Spectrum characterization of the 14-vertex Heawood Levi graph `designLeviGraph (Fin 7)
fanoSymmetricDesign`: its eigenvalues are `{3, √2, -√2, -3}` with multiplicities `1, 6, 6, 1`. -/
theorem spectrum_fanoLeviGraph :
    (∀ θ : ℝ, θ ∈ (designLeviGraph (Fin 7) fanoSymmetricDesign).spectrumMultiset ↔
        θ = 3 ∨ θ = Real.sqrt 2 ∨ θ = -Real.sqrt 2 ∨ θ = -3) ∧
      (designLeviGraph (Fin 7) fanoSymmetricDesign).eigenvalueMultiplicity 3 = 1 ∧
      (designLeviGraph (Fin 7) fanoSymmetricDesign).eigenvalueMultiplicity (Real.sqrt 2) = 6 ∧
      (designLeviGraph (Fin 7) fanoSymmetricDesign).eigenvalueMultiplicity (-Real.sqrt 2) = 6 ∧
      (designLeviGraph (Fin 7) fanoSymmetricDesign).eigenvalueMultiplicity (-3) = 1 := by
  have hr : designReplication 2 7 3 1 = 3 := by decide
  have hs : Real.sqrt ((designReplication 2 7 3 1 : ℝ) - ((1 : ℕ) : ℝ)) = Real.sqrt 2 := by
    rw [hr]; norm_num
  simpa using spectrum_designLeviGraph_of_sqrt (by decide) isTDesign_fanoSymmetricDesign
    card_fanoSymmetricDesign hs

/-- Concrete Hadamard `2-(15, 7, 3)` symmetric design obtained at `n = 2` of
`sylvesterSymmetricDesign`. -/
@[expose] def hadamardFifteenDesign : Finset (Finset (Fin 15)) := sylvesterSymmetricDesign 2

/-- Definitional unfolding of `hadamardFifteenDesign`. -/
theorem hadamardFifteenDesign_def : hadamardFifteenDesign = sylvesterSymmetricDesign 2 := rfl

/-- `hadamardFifteenDesign` is a concrete `2-(15, 7, 3)`-design. -/
theorem isTDesign_hadamardFifteenDesign :
    hadamardFifteenDesign.IsTDesign 2 15 7 3 :=
  isTDesign_sylvesterSymmetricDesign (n := 2) (by decide)

/-- `hadamardFifteenDesign` is a concrete symmetric `(15, 7, 3)`-BIBD. -/
theorem isSymmetricBIBD_hadamardFifteenDesign :
    hadamardFifteenDesign.IsSymmetricBIBD 15 7 3 :=
  isSymmetricBIBD_sylvesterSymmetricDesign (n := 2) (by decide)

/-- `hadamardFifteenDesign` has `15` blocks. -/
theorem card_hadamardFifteenDesign :
    #hadamardFifteenDesign = 15 := card_sylvesterSymmetricDesign (n := 2) (by decide)

/-- Spectrum characterization of the 30-vertex Levi graph `designLeviGraph (Fin 15)
hadamardFifteenDesign`: its eigenvalues are `{7, 2, -2, -7}` with multiplicities `1, 14, 14, 1`. -/
theorem spectrum_hadamardFifteenLeviGraph :
    (∀ θ : ℝ, θ ∈ (designLeviGraph (Fin 15) hadamardFifteenDesign).spectrumMultiset ↔
        θ = 7 ∨ θ = 2 ∨ θ = -2 ∨ θ = -7) ∧
      (designLeviGraph (Fin 15) hadamardFifteenDesign).eigenvalueMultiplicity 7 = 1 ∧
      (designLeviGraph (Fin 15) hadamardFifteenDesign).eigenvalueMultiplicity 2 = 14 ∧
      (designLeviGraph (Fin 15) hadamardFifteenDesign).eigenvalueMultiplicity (-2) = 14 ∧
      (designLeviGraph (Fin 15) hadamardFifteenDesign).eigenvalueMultiplicity (-7) = 1 := by
  have hr : designReplication 2 15 7 3 = 7 := by decide
  have hs : Real.sqrt ((designReplication 2 15 7 3 : ℝ) - ((3 : ℕ) : ℝ)) = 2 := by
    rw [hr, show ((7 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  simpa using spectrum_designLeviGraph_of_sqrt (by decide) isTDesign_hadamardFifteenDesign
    card_hadamardFifteenDesign hs

end SylvesterFamilyAndWitness

end Papers.arxiv_2310_14141

end
