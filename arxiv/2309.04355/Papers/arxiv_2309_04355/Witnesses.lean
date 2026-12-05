module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Skyler Ruiter, Seth Wolfgang, Marc Tunnell,
   Timothy Triche, Erin Carrier, Zachary DeBruine, "Value-Compressed Sparse Column (VCSC):
   Sparse Matrix Storage for Redundant Data", arXiv:2309.04355,
   https://arxiv.org/abs/2309.04355, DOI: https://doi.org/10.1109/BigData62323.2024.10825091.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04355.Operations
public import Papers.arxiv_2309_04355.Redundancy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses

This module provides unconditional, non-degenerate intended-domain witnesses (with zero unproved
hypotheses) jointly instantiating all sparse matrix formats, flat byte serialization, compressed
operations, redundancy thresholds, and dense-matrix compression regimes from `arXiv:2309.04355`.

All results are proved strictly under standard Lean axioms.

## Main definitions

* `witnessRedundantMatrix` — `10 × 2` redundant `UInt32` sparse matrix (`nnz = 14`, `nUniq = 4`)
* `witnessDistinctMatrix` — `6 × 2` zero-redundancy `ℤ` sparse matrix (`nnz = 6`, `nUniq = 6`)
* `witnessDenseConstU32`, `witnessDenseConstU64` — `8 × 3` fully dense columnwise-constant matrices
* `witnessOpsMatrix` — `6 × 2` redundant `ℤ` matrix for SpMV, SpMM, and scalar multiplication

## Main results

* `witness_redundant_compression_chain` — proves `IVCSC_size < denseByteSize < VCSC_size < CSC_size`
  alongside lossless `COO`/`CSC`/`VCSC`/`IVCSC` round-trip and flat-byte IVCSC deserialization.
* `witness_zero_redundancy_overhead` — sharpness witness showing `CSC_size < VCSC_size` when
  `MMR = 0`.
* `witness_delta_bytewidth_reduction` — concrete strictly increasing row list reaching row `290`
  (`byteWidth 290 = 2`) whose positive-delta encoding fits in `1` byte (`listByteWidth = 1`).
* `witness_fully_dense_compression` — joint inhabitation of
  `ivcsc_lt_dense_of_fully_dense_constant` (4B values) and `vcsc_lt_dense_of_fully_dense_constant`
  (8B values, 4B indices).
* `witness_operations_joint` — joint witness of `VCSCMatrix.scale` (strictly fewer scalar
  multiplications than `nnz`), `SpMV`, `SpMM`, and nonzero-iterator permutation equivalence.
-/

public section

namespace Papers.arxiv_2309_04355

/-- A `10 × 2` redundant `UInt32` sparse matrix with two distinct nonzero values (`7`, `42`),
populated row `0`, zero rows, and `nnz = 14`, `nUniq = 2` per column. -/
public def witnessRedundantMatrix : Matrix (Fin 10) (Fin 2) UInt32 :=
  Matrix.of fun i j ↦
    if j.val = 0 then
      if i.val = 0 ∨ i.val = 2 ∨ i.val = 5 ∨ i.val = 8 then 7
      else if i.val = 1 ∨ i.val = 4 ∨ i.val = 9 then 42
      else 0
    else
      if i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 6 ∨ i.val = 9 then 7
      else if i.val = 2 ∨ i.val = 7 then 42
      else 0

private theorem witnessRedundant_stats :
    colNnz witnessRedundantMatrix 0 = 7 ∧ colNnz witnessRedundantMatrix 1 = 7 ∧
    colNUniq witnessRedundantMatrix 0 = 2 ∧ colNUniq witnessRedundantMatrix 1 = 2 ∧
    matrixNnz witnessRedundantMatrix = 14 := by
  have h0z : colNnz witnessRedundantMatrix 0 = 7 := by
    rw [colNnz_eq_card]
    have hs : colSupport witnessRedundantMatrix 0 = {0, 1, 2, 4, 5, 8, 9} := by
      ext i
      rw [mem_colSupport]
      fin_cases i <;> decide
    rw [hs]
    decide
  have h1z : colNnz witnessRedundantMatrix 1 = 7 := by
    rw [colNnz_eq_card]
    have hs : colSupport witnessRedundantMatrix 1 = {0, 1, 2, 3, 6, 7, 9} := by
      ext i
      rw [mem_colSupport]
      fin_cases i <;> decide
    rw [hs]
    decide
  have h0u : colNUniq witnessRedundantMatrix 0 = 2 := by
    rw [colNUniq_eq_card]
    have hu : colUniqueVals witnessRedundantMatrix 0 = {7, 42} := by
      ext v
      rw [mem_colUniqueVals]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl, hne⟩
        fin_cases i <;> simp_all [witnessRedundantMatrix]
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
    rw [hu]
    decide
  have h1u : colNUniq witnessRedundantMatrix 1 = 2 := by
    rw [colNUniq_eq_card]
    have hu : colUniqueVals witnessRedundantMatrix 1 = {7, 42} := by
      ext v
      rw [mem_colUniqueVals]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl, hne⟩
        fin_cases i <;> simp_all [witnessRedundantMatrix]
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
    rw [hu]
    decide
  have hnnz : matrixNnz witnessRedundantMatrix = 14 := by
    rw [matrixNnz_eq_sum, Fin.sum_univ_two, h0z, h1z]
  exact ⟨h0z, h1z, h0u, h1u, hnnz⟩

/-- Joint witness on `witnessRedundantMatrix` (4-byte `UInt32` values, 4-byte indices):
all four formats agree losslessly on `toMatrix`, flat single-array IVCSC byte decoding round-trips
for every column, and byte sizes satisfy `IVCSC (54B) < Dense (80B) < VCSC (96B) < CSC (124B)`. -/
public theorem witness_redundant_compression_chain :
    let A := witnessRedundantMatrix
    let C := CSCMatrix.ofMatrix A
    let V := VCSCMatrix.ofMatrix A
    let I := IVCSCMatrix.ofMatrix A
    C.toMatrix = A ∧ V.toMatrix = A ∧ I.toMatrix = A ∧
    (∀ j : Fin 2, decodeIVCSCColumnBytes uint32Codec ((I.cols j).encodeBytes uint32Codec) =
      some ((I.cols j).sections.map (fun s ↦ (s.value, s.idxWidth, s.deltas)))) ∧
    I.byteSize 4 ≤ 54 ∧
    I.byteSize 4 < denseByteSize 10 2 4 ∧
    denseByteSize 10 2 4 < V.byteSize 4 4 ∧
    V.byteSize 4 4 < C.byteSize 4 4 := by
  dsimp only
  set A := witnessRedundantMatrix
  set C := CSCMatrix.ofMatrix A
  set V := VCSCMatrix.ofMatrix A
  set I := IVCSCMatrix.ofMatrix A
  have hC : C.toMatrix = A := CSCMatrix.toMatrix_ofMatrix A
  have hV : V.toMatrix = A := VCSCMatrix.toMatrix_ofMatrix A
  have hI : I.toMatrix = A := IVCSCMatrix.toMatrix_ofMatrix A
  have hst := witnessRedundant_stats
  have hdec : ∀ j : Fin 2, decodeIVCSCColumnBytes uint32Codec ((I.cols j).encodeBytes uint32Codec) =
      some ((I.cols j).sections.map (fun s ↦ (s.value, s.idxWidth, s.deltas))) := by
    intro j
    apply (I.cols j).decodeBytes_encodeBytes uint32Codec
    intro s _
    have hw : s.idxWidth ≤ 1 := s.idxWidth_le_of_rows le_rfl (by norm_num)
    omega
  have hI_le : I.byteSize 4 ≤ 54 := by
    have hbd := ivcsc_byteSize_le_of_rows (valSize := 4) (w := 1) le_rfl (by norm_num) I
    rw [hI, Fin.sum_univ_two, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2] at hbd
    omega
  have hV_eq : V.byteSize 4 4 = 96 := by
    rw [V.byteSize_eq_formula, hV, Fin.sum_univ_two, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1]
  have hC_eq : C.byteSize 4 4 = 124 := by
    rw [C.byteSize_eq_formula, hC, hst.2.2.2.2]
  have hD_eq : denseByteSize 10 2 4 = 80 := by rw [denseByteSize_eq]
  exact ⟨hC, hV, hI, hdec, hI_le, by omega, by omega, by omega⟩

/-- A `6 × 2` zero-redundancy `ℤ` matrix where every nonzero entry in each column is distinct
(`nnz = 6`, `nUniq = 6`, `MMR = 0`). -/
public def witnessDistinctMatrix : Matrix (Fin 6) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    if j.val = 0 then
      if i.val = 0 then 1 else if i.val = 2 then 2 else if i.val = 5 then 3 else 0
    else
      if i.val = 1 then 4 else if i.val = 3 then 5 else if i.val = 4 then 6 else 0

/-- Sharpness witness (`main.tex:351`): at zero redundancy (`MMR = 0`), VCSC requires strictly more
memory than CSC (`CSC = 60B < VCSC = 80B` for 4B values and 4B indices). -/
public theorem witness_zero_redundancy_overhead :
    let A := witnessDistinctMatrix
    let C := CSCMatrix.ofMatrix A
    let V := VCSCMatrix.ofMatrix A
    meanMatrixRedundancy A = 0 ∧ C.byteSize 4 4 < V.byteSize 4 4 := by
  dsimp only
  set A := witnessDistinctMatrix
  have h0z : colNnz A 0 = 3 := by
    rw [colNnz_eq_card]
    have hs : colSupport A 0 = {0, 2, 5} := by
      ext i; rw [mem_colSupport]; fin_cases i <;> decide
    rw [hs]; decide
  have h1z : colNnz A 1 = 3 := by
    rw [colNnz_eq_card]
    have hs : colSupport A 1 = {1, 3, 4} := by
      ext i; rw [mem_colSupport]; fin_cases i <;> decide
    rw [hs]; decide
  have h0u : colNUniq A 0 = 3 := by
    rw [colNUniq_eq_card]
    have hu : colUniqueVals A 0 = {1, 2, 3} := by
      ext v
      rw [mem_colUniqueVals]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl, hne⟩
        fin_cases i <;> simp_all [A, witnessDistinctMatrix]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨5, by decide, by decide⟩
    rw [hu]; decide
  have h1u : colNUniq A 1 = 3 := by
    rw [colNUniq_eq_card]
    have hu : colUniqueVals A 1 = {4, 5, 6} := by
      ext v
      rw [mem_colUniqueVals]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl, hne⟩
        fin_cases i <;> simp_all [A, witnessDistinctMatrix]
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨3, by decide, by decide⟩
        · exact ⟨4, by decide, by decide⟩
    rw [hu]; decide
  have hzero : ∀ j : Fin 2, colNUniq A j = colNnz A j := by
    intro j; fin_cases j <;> simp [h0z, h1z, h0u, h1u]
  have hnnz : matrixNnz A = 6 := by
    rw [matrixNnz_eq_sum, Fin.sum_univ_two, h0z, h1z]
  have hmmr : meanMatrixRedundancy A = 0 :=
    meanMatrixRedundancy_eq_zero_of_all_distinct hzero
  have hlt : (CSCMatrix.ofMatrix A).byteSize 4 4 < (VCSCMatrix.ofMatrix A).byteSize 4 4 := by
    apply vcsc_gt_csc_of_zero_redundancy 4 4 (by norm_num) (VCSCMatrix.ofMatrix A)
      (CSCMatrix.ofMatrix A)
    · rw [VCSCMatrix.toMatrix_ofMatrix, CSCMatrix.toMatrix_ofMatrix]
    · intro j; rw [VCSCMatrix.toMatrix_ofMatrix]; exact hzero j
    · rw [VCSCMatrix.toMatrix_ofMatrix, hnnz]; omega
  exact ⟨hmmr, hlt⟩

/-- Concrete delta-width reduction witness (`main.tex:238-240`): row indices `[10, 110, 210, 290]`
exceed single-byte raw storage (`byteWidth 290 = 2`), yet their positive-delta encoding
`[10, 100, 100, 80]` byte-packs losslessly into `1` byte per index (`listByteWidth = 1`). -/
public theorem witness_delta_bytewidth_reduction :
    let rows : List ℕ := [10, 110, 210, 290]
    let ds := positiveDeltaEncode rows
    byteWidth 290 = 2 ∧
    ds = [10, 100, 100, 80] ∧
    listByteWidth ds = 1 ∧
    (encodeDeltaBytes 1 ds).length = 5 ∧
    decodeDeltaBytes 1 (encodeDeltaBytes 1 ds) = some (ds, []) ∧
    positiveDeltaDecode ds = rows := by
  dsimp only
  have hbw290 : byteWidth 290 = 2 := by
    have hle : byteWidth 290 ≤ 2 := byteWidth_le_of_lt_pow (by norm_num) (by norm_num)
    have hgt : byteWidth 290 ≠ 1 := by
      intro h1
      have hlt := byteWidth_eq_one_iff.mp h1
      omega
    have hge := one_le_byteWidth 290
    omega
  have hds : positiveDeltaEncode [10, 110, 210, 290] = [10, 100, 100, 80] := by
    simp
  have hw1 : listByteWidth [10, 100, 100, 80] = 1 := by
    have hle : listByteWidth [10, 100, 100, 80] ≤ 1 := by
      apply listByteWidth_le_of_lt_pow le_rfl
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> norm_num
    have hge := one_le_listByteWidth [10, 100, 100, 80]
    omega
  have hlen : (encodeDeltaBytes 1 [10, 100, 100, 80]).length = 5 := by
    rw [encodeDeltaBytes_length]
    norm_num
  have hdec : decodeDeltaBytes 1 (encodeDeltaBytes 1 [10, 100, 100, 80]) =
      some ([10, 100, 100, 80], []) := by
    have h := decodeDeltaBytes_encodeDeltaBytes_append (w := 1) (d₀ := 10) (by norm_num)
      [100, 100, 80] [] (by norm_num)
      (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;> norm_num)
      (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;> norm_num)
    simpa using h
  have hround : positiveDeltaDecode [10, 100, 100, 80] = [10, 110, 210, 290] := by
    simp
  rw [hds]
  exact ⟨hbw290, rfl, hw1, hlen, hdec, hround⟩

/-- Fully dense `8 × 3` columnwise-constant `UInt32` (4-byte) matrix. -/
public def witnessDenseConstU32 : Matrix (Fin 8) (Fin 3) UInt32 :=
  Matrix.of fun _ j ↦ UInt32.ofNat (j.val + 1)

/-- Fully dense `8 × 3` columnwise-constant `UInt64` (8-byte) matrix. -/
public def witnessDenseConstU64 : Matrix (Fin 8) (Fin 3) UInt64 :=
  Matrix.of fun _ j ↦ UInt64.ofNat (j.val + 1)

/-- Joint dense-matrix compression witness (`main.tex:321`): both IVCSC (4-byte values) and VCSC
(8-byte values, 4-byte indices) compress strictly below dense storage on fully dense
columnwise-constant `8 × 3` matrices. -/
public theorem witness_fully_dense_compression :
    (IVCSCMatrix.ofMatrix witnessDenseConstU32).byteSize 4 < denseByteSize 8 3 4 ∧
    (VCSCMatrix.ofMatrix witnessDenseConstU64).byteSize 8 4 < denseByteSize 8 3 8 := by
  constructor
  · apply ivcsc_lt_dense_of_fully_dense_constant (by norm_num) (by norm_num) (by norm_num)
    · intro j
      rw [IVCSCMatrix.toMatrix_ofMatrix, colNnz_eq_card]
      have hs : colSupport witnessDenseConstU32 j = Finset.univ := by
        ext i
        rw [mem_colSupport]
        fin_cases j <;> simp [witnessDenseConstU32]
      rw [hs]; simp
    · intro j
      rw [IVCSCMatrix.toMatrix_ofMatrix, colNUniq_eq_card]
      have hu : colUniqueVals witnessDenseConstU32 j = {UInt32.ofNat (j.val + 1)} := by
        ext v
        rw [mem_colUniqueVals, Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl, -⟩; rfl
        · rintro rfl
          refine ⟨0, rfl, ?_⟩
          fin_cases j <;> decide
      rw [hu]; simp
  · apply vcsc_lt_dense_of_fully_dense_constant (by norm_num) (by norm_num) (by norm_num)
    · intro j
      rw [VCSCMatrix.toMatrix_ofMatrix, colNnz_eq_card]
      have hs : colSupport witnessDenseConstU64 j = Finset.univ := by
        ext i
        rw [mem_colSupport]
        fin_cases j <;> simp [witnessDenseConstU64]
      rw [hs]; simp
    · intro j
      rw [VCSCMatrix.toMatrix_ofMatrix, colNUniq_eq_card]
      have hu : colUniqueVals witnessDenseConstU64 j = {UInt64.ofNat (j.val + 1)} := by
        ext v
        rw [mem_colUniqueVals, Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl, -⟩; rfl
        · rintro rfl
          refine ⟨0, rfl, ?_⟩
          fin_cases j <;> decide
      rw [hu]; simp

/-- Redundant `6 × 2` integer matrix witnessing compressed operations (`scale`, `SpMV`, `SpMM`,
and nonzero iteration). -/
public def witnessOpsMatrix : Matrix (Fin 6) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    if j.val = 0 then
      if i.val = 0 ∨ i.val = 2 ∨ i.val = 4 then 3 else if i.val = 5 then -2 else 0
    else
      if i.val = 1 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 then 5 else 0

/-- Joint witness for VCSC and IVCSC compressed operations (`main.tex:292, 501-506`):
scalar multiplication touches strictly fewer entries (`3 < 8`) while agreeing with `c • A`,
and compressed SpMV, SpMM, and nonzero iterators agree with dense matrix arithmetic. -/
public theorem witness_operations_joint :
    let A := witnessOpsMatrix
    let V := VCSCMatrix.ofMatrix A
    let I := IVCSCMatrix.ofMatrix A
    let C := CSCMatrix.ofMatrix A
    let x : Fin 2 → ℤ := ![2, -1]
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun j k ↦ (j.val + 2 * k.val + 1 : ℤ)
    (V.scale 4).toMatrix = (4 : ℤ) • A ∧
    (∑ j : Fin 2, (V.cols j).values.length) < matrixNnz A ∧
    V.mulVec x = A.mulVec x ∧
    I.mulVec x = A.mulVec x ∧
    V.mulMatrix B = A * B ∧
    I.mulMatrix B = A * B ∧
    V.nonzeroEntries.Perm C.nonzeroEntries ∧
    I.nonzeroEntries.Perm C.nonzeroEntries := by
  dsimp only
  set A := witnessOpsMatrix
  set V := VCSCMatrix.ofMatrix A
  set I := IVCSCMatrix.ofMatrix A
  set C := CSCMatrix.ofMatrix A
  set x : Fin 2 → ℤ := ![2, -1]
  set B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun j k ↦ (j.val + 2 * k.val + 1 : ℤ)
  have hV : V.toMatrix = A := VCSCMatrix.toMatrix_ofMatrix A
  have hI : I.toMatrix = A := IVCSCMatrix.toMatrix_ofMatrix A
  have hC : C.toMatrix = A := CSCMatrix.toMatrix_ofMatrix A
  have hmulCount : ∑ j : Fin 2, (V.cols j).values.length < matrixNnz A := by
    have h0z : colNnz A 0 = 4 := by
      rw [colNnz_eq_card]
      have hs : colSupport A 0 = {0, 2, 4, 5} := by
        ext i; rw [mem_colSupport]; fin_cases i <;> decide
      rw [hs]; decide
    have h1z : colNnz A 1 = 4 := by
      rw [colNnz_eq_card]
      have hs : colSupport A 1 = {1, 3, 4, 5} := by
        ext i; rw [mem_colSupport]; fin_cases i <;> decide
      rw [hs]; decide
    have h0u : colNUniq A 0 = 2 := by
      rw [colNUniq_eq_card]
      have hu : colUniqueVals A 0 = {3, -2} := by
        ext v; rw [mem_colUniqueVals]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl, hne⟩; fin_cases i <;> simp_all [A, witnessOpsMatrix]
        · rintro (rfl | rfl)
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨5, by decide, by decide⟩
      rw [hu]; decide
    have h1u : colNUniq A 1 = 1 := by
      rw [colNUniq_eq_card]
      have hu : colUniqueVals A 1 = {5} := by
        ext v; rw [mem_colUniqueVals, Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl, hne⟩; fin_cases i <;> simp_all [A, witnessOpsMatrix]
        · rintro rfl; exact ⟨1, by decide, by decide⟩
      rw [hu]; decide
    have hsum_v : ∑ j : Fin 2, (V.cols j).values.length = 3 := by
      rw [Fin.sum_univ_two, V.col_values_length_eq_colNUniq 0, V.col_values_length_eq_colNUniq 1,
        hV, h0u, h1u]
    have hnnz : matrixNnz A = 8 := by
      rw [matrixNnz_eq_sum, Fin.sum_univ_two, h0z, h1z]
    omega
  refine ⟨?_, hmulCount, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [V.toMatrix_scale, hV]
  · rw [V.mulVec_eq, hV]
  · rw [I.mulVec_eq, hI]
  · rw [V.mulMatrix_eq, hV]
  · rw [I.mulMatrix_eq, hI]
  · exact V.nonzeroEntries_perm_csc C (hV.trans hC.symm)
  · exact I.nonzeroEntries_perm_csc C (hI.trans hC.symm)

end Papers.arxiv_2309_04355

end
