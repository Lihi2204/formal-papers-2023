module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Saak, Jonas Schulze,
   "Diagonally-Addressed Matrix Nicknack: How to improve SpMV performance", arXiv:2307.06305v1,
   https://arxiv.org/abs/2307.06305, DOI: https://doi.org/10.1002/pamm.202300228. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.CompressedSparseRow

/-!
# Diagonally-Addressed CSR Storage, Bijection, Bit-Width Bounds, and Bandwidth Reduction

Formalization of the sparse matrix storage theory from Sections 1–3 of Jens Saak and Jonas Schulze,
*Diagonally-Addressed Matrix Nicknack: How to improve SpMV performance*
(`DAMN-SpMV/body.tex`):

1. **Diagonally-Addressed CSR (`DACSR`) and Canonical `StrictDACSR`**:
   storage of relative diagonal offsets `dcolids i = c_i - r_i`, computable owning row map
   `DACSR.rowOfIdx` and absolute column recovery `DACSR.absColIdx`, lossless round-trip equivalence
   `CSR.equivDACSR : CSR m n nnz R ≃ DACSR m n nnz R`, matrix reconstruction `DACSR.toMatrix`,
   strictness and row-sortedness preservation, and canonical bijections
   `StrictDACSR.equivStrictCSR` and `StrictDACSR.equivMatrix`.
2. **Diagonal Offset Range & Signed Two's-Complement Bit-Width Theory**:
   pattern bandwidth `DACSR.patternBandwidth`, unconditional offset bounds in
   `[-patternBandwidth, patternBandwidth]`, equality `patternBandwidth = rectBandwidth` and offset
   containment in `[-w(A), w(A)]` for strict DA-CSR, signed $b$-bit two's-complement
   representability `MemSignedTwosComp`, the sharp symmetric interval criterion
   `w < 2 ^ (b - 1)`, `int16_t` and `int32_t` specializations, symmetric-matrix necessity, and the
   plain CSR column-index criterion `n ≤ 2 ^ (b - 1)` under `HasFullStructuralRank`.
3. **Comparison with Diagonal (DIA) Storage**:
   unclipped dense-diagonal DIA scalar capacity `diaScalarSlots`, universal upper bound
   `A.nnz ≤ diaScalarSlots A`, strict savings `A.nnz < diaScalarSlots A` whenever `A` has any
   off-diagonal nonzero entry, and exact equality characterization `nnz_eq_diaScalarSlots_iff`.
4. **Source Discrepancy Disproofs & Sharp Repairs**:
   formal counterexamples to `rowptr[r] < nnz` on `0 ≤ r ≤ nrows` and on `0 ≤ r < nrows` with empty
   trailing rows (`CSR.erratum_not_forall_rowptr_lt_nnz`, `DACSR.erratum_not_forall_rowptr_lt_nnz`,
   `CSR.erratum_exists_strict_csr_rowptr_castSucc_eq_nnz`), and formal counterexample to `[-w, w]`
   containment when pattern DA-CSR stores explicit off-diagonal zeros
   (`DACSR.erratum_exists_pattern_offset_not_mem_Icc_rectBandwidth`).
5. **Examples & Permutation Bandwidth Reduction**:
   Section 2 Example 1 (`exists_example_one_rainbow_dacsr`), symmetric permutation invariance of
   `nnz`, `HasFullStructuralRank`, and linear systems paired with reduced-bandwidth signed $b$-bit
   DA-CSR representability (`perm_preserves_nnz_structuralRank_and_reduces_dacsr_bitwidth`),
   concrete finite-scale witness (`exists_large_bw_perm_fits_signed_bits`), and the exact numerical
   thresholds for `GHS_posdef/ldoor`, `Janna/Bump_2911`, and Section 3 SuiteSparse selection
   (`ldoor_and_bump_bitwidth_thresholds`, `suitesparse_selection_ratios`).

## Main declarations

- **DA-CSR & lossless equivalences**: `DACSR`, `DACSR.ext`, `DACSR.rowSlice`,
  `DACSR.rowOfIdx`, `DACSR.absColIdx`, `CSR.toDACSR`, `DACSR.toCSR`,
  `CSR.equivDACSR`, `DACSR.toMatrix`, `DACSR.IsStrict`,
  `DACSR.IsRowSorted`, `StrictDACSR`, `StrictDACSR.equivStrictCSR`,
  `toStrictDACSR`, `StrictDACSR.equivMatrix`.
- **Offset range & two's-complement bit-width**: `DACSR.patternBandwidth`,
  `DACSR.dcolids_mem_Icc_patternBandwidth`,
  `DACSR.rectBandwidth_toMatrix_le_patternBandwidth`,
  `DACSR.IsStrict.patternBandwidth_eq_rectBandwidth`,
  `DACSR.IsStrict.dcolids_mem_Icc_rectBandwidth`, `MemSignedTwosComp`,
  `forall_Icc_memSignedTwosComp_iff_lt`,
  `DACSR.IsStrict.dcolids_memSignedTwosComp_of_rectBandwidth_lt`,
  `IsSymm.forall_toStrictDACSR_dcolids_memSignedTwosComp_iff`,
  `forall_fin_memSignedTwosComp_iff_le`,
  `HasFullStructuralRank.forall_toStrictCSR_colids_memSignedTwosComp_iff`.
- **DIA storage comparison**: `diaScalarSlots`, `nnz_le_diaScalarSlots`,
  `nnz_lt_diaScalarSlots_of_exists_offDiag_ne_zero`, `nnz_eq_diaScalarSlots_iff`.
- **Errata disproofs & repairs**: `CSR.erratum_not_forall_rowptr_lt_nnz`,
  `DACSR.erratum_not_forall_rowptr_lt_nnz`,
  `CSR.erratum_exists_strict_csr_rowptr_castSucc_eq_nnz`,
  `DACSR.rowptr_le_nnz`, `DACSR.rowptr_lt_nnz_iff`,
  `DACSR.erratum_exists_pattern_offset_not_mem_Icc_rectBandwidth`.
- **Examples, permutation reduction & SuiteSparse thresholds**:
  `exists_example_one_rainbow_dacsr`,
  `perm_preserves_nnz_structuralRank_and_reduces_dacsr_bitwidth`,
  `exists_large_bw_perm_fits_signed_bits`,
  `ldoor_and_bump_bitwidth_thresholds`, `suitesparse_selection_ratios`.

## Source correspondence

- `DAMN-SpMV/abstract.tex` (`lines 1–13`) and
  `DAMN-SpMV/body.tex`:
  - Section 1 (`\label{fig:layout}`, `body.tex:37–59`): lossless DA-CSR storage
    (`CSR.equivDACSR`, `StrictDACSR.equivMatrix`) and unpadded scalar count vs
    dense-diagonal DIA storage (`diaScalarSlots`, `nnz_le_diaScalarSlots`,
    `nnz_lt_diaScalarSlots_of_exists_offDiag_ne_zero`, `nnz_eq_diaScalarSlots_iff`).
  - Section 2 (`\label{sec:da-storage}`, `\label{snippet:csr}`, `body.tex:86–129`): `DACSR`,
    `StrictDACSR`, `DACSR.patternBandwidth`,
    `DACSR.IsStrict.dcolids_mem_Icc_rectBandwidth`, `MemSignedTwosComp`,
    `forall_Icc_memSignedTwosComp_iff_lt`.
  - Section 2, Example 1 (`body.tex:132–169`): `exists_example_one_rainbow_dacsr`.
  - Section 2, Example 2 & Example 3 (`\label{fig:spy:ldoor}`, `body.tex:189–241`):
    `perm_preserves_nnz_structuralRank_and_reduces_dacsr_bitwidth`,
    `exists_large_bw_perm_fits_signed_bits`, `ldoor_and_bump_bitwidth_thresholds`.
  - Section 3 (`\label{sec:matrices}`, `body.tex:286–310`):
    `HasFullStructuralRank.forall_toStrictCSR_colids_memSignedTwosComp_iff`,
    `suitesparse_selection_ratios`.

-/

@[expose] public section

namespace Papers.arxiv_2307_06305

open Matrix

/-! ### 1. Diagonally-Addressed CSR (`DACSR`), Lossless Bijection with `CSR`, and `StrictDACSR` -/

/-- Diagonally-Addressed Compressed Sparse Row (DA-CSR) representation of an `m × n` matrix with
`nnz` stored pattern slots over `R`, storing monotone row pointers `rowptr : Fin (m + 1) → ℕ`,
relative diagonal offsets `dcolids : Fin nnz → ℤ` (`c_i - r_i`) valid and duplicate-free within
each row slice, and entry values `values : Fin nnz → R`. -/
@[ext]
structure DACSR (m n nnz : ℕ) (R : Type*) where
  /-- Row pointer offsets of length `m + 1`, with `rowptr 0 = 0` and `rowptr (Fin.last m) = nnz`. -/
  rowptr : Fin (m + 1) → ℕ
  /-- Signed relative diagonal offsets `c_i - r_i` for the `nnz` stored slots. -/
  dcolids : Fin nnz → ℤ
  /-- Matrix entry values corresponding to each stored slot. -/
  values : Fin nnz → R
  /-- Initial row pointer vanishes. -/
  rowptr_zero : rowptr 0 = 0
  /-- Terminal row pointer equals the slot count `nnz`. -/
  rowptr_last : rowptr (Fin.last m) = nnz
  /-- Row pointers are monotone nondecreasing. -/
  rowptr_mono : Monotone rowptr
  /-- Every diagonal offset in row `r` places `r + dcolids i` inside `[0, n)`. -/
  dcolids_bounds :
    ∀ (r : Fin m) (i : Fin nnz),
      rowptr r.castSucc ≤ i.val → i.val < rowptr r.succ →
      -(r : ℤ) ≤ dcolids i ∧ dcolids i < (n : ℤ) - (r : ℤ)
  /-- Diagonal offsets are duplicate-free within every row slice. -/
  dcolids_nodup_per_row :
    ∀ (r : Fin m) (i j : Fin nnz),
      rowptr r.castSucc ≤ i.val → i.val < rowptr r.succ →
      rowptr r.castSucc ≤ j.val → j.val < rowptr r.succ →
      dcolids i = dcolids j → i = j

namespace DACSR

section Basic

variable {m n nnz : ℕ} {R : Type*}

/-- Every DA-CSR row pointer is bounded above by `nnz`. -/
theorem rowptr_le_nnz (D : DACSR m n nnz R) (r : Fin (m + 1)) : D.rowptr r ≤ nnz :=
  (D.rowptr_mono (Fin.le_last r)).trans_eq D.rowptr_last

/-- Adjacent DA-CSR row pointers satisfy `D.rowptr r.castSucc ≤ D.rowptr r.succ`. -/
theorem rowptr_castSucc_le_succ (D : DACSR m n nnz R) (r : Fin m) :
    D.rowptr r.castSucc ≤ D.rowptr r.succ :=
  D.rowptr_mono (Fin.castSucc_le_succ r)

/-- The finite set of DA-CSR storage indices belonging to row `r : Fin m`. -/
def rowSlice (D : DACSR m n nnz R) (r : Fin m) : Finset (Fin nnz) :=
  Finset.univ.filter fun i : Fin nnz ↦ D.rowptr r.castSucc ≤ i.val ∧ i.val < D.rowptr r.succ

/-- Definitional unfolding of `DACSR.rowSlice`. -/
theorem rowSlice_def (D : DACSR m n nnz R) (r : Fin m) :
    D.rowSlice r =
      Finset.univ.filter fun i : Fin nnz ↦ D.rowptr r.castSucc ≤ i.val ∧ i.val < D.rowptr r.succ :=
  rfl

@[simp, grind =]
theorem mem_rowSlice_iff (D : DACSR m n nnz R) (r : Fin m) (i : Fin nnz) :
    i ∈ D.rowSlice r ↔ D.rowptr r.castSucc ≤ i.val ∧ i.val < D.rowptr r.succ := by
  simp [rowSlice_def]

/-- The candidate row set `{r : Fin m | D.rowptr r.castSucc ≤ i.val}` is nonempty. -/
theorem filter_rowptr_le_nonempty (D : DACSR m n nnz R) (i : Fin nnz) :
    (Finset.univ.filter fun r : Fin m ↦ D.rowptr r.castSucc ≤ i.val).Nonempty := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    subst hm0; have h0 := D.rowptr_last
    rw [show Fin.last 0 = 0 from rfl, D.rowptr_zero] at h0
    exact absurd i.isLt (by omega)
  refine ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [show (⟨0, hm⟩ : Fin m).castSucc = 0 from rfl, D.rowptr_zero]
  exact Nat.zero_le _

/-- The unique owning row `r : Fin m` of a DA-CSR storage index `i : Fin nnz`, computed as the
largest row index `r` with `D.rowptr r.castSucc ≤ i.val`. -/
def rowOfIdx (D : DACSR m n nnz R) (i : Fin nnz) : Fin m :=
  (Finset.univ.filter fun r : Fin m ↦ D.rowptr r.castSucc ≤ i.val).max'
    (D.filter_rowptr_le_nonempty i)

/-- Definitional unfolding of `DACSR.rowOfIdx`. -/
theorem rowOfIdx_def (D : DACSR m n nnz R) (i : Fin nnz) :
    D.rowOfIdx i =
      (Finset.univ.filter fun r : Fin m ↦ D.rowptr r.castSucc ≤ i.val).max'
        (D.filter_rowptr_le_nonempty i) :=
  rfl

/-- Lower row-pointer bound for `D.rowOfIdx i`. -/
theorem rowptr_castSucc_le_rowOfIdx (D : DACSR m n nnz R) (i : Fin nnz) :
    D.rowptr (D.rowOfIdx i).castSucc ≤ i.val := by
  rw [rowOfIdx_def]
  exact (Finset.mem_filter.mp
    (Finset.max'_mem (Finset.univ.filter fun r : Fin m ↦ D.rowptr r.castSucc ≤ i.val) _)).2

/-- Strict upper row-pointer bound for `D.rowOfIdx i`. -/
theorem lt_rowptr_succ_rowOfIdx (D : DACSR m n nnz R) (i : Fin nnz) :
    i.val < D.rowptr (D.rowOfIdx i).succ := by
  by_cases hlast : (D.rowOfIdx i).val + 1 = m
  · rw [show (D.rowOfIdx i).succ = Fin.last m from Fin.ext hlast, D.rowptr_last]
    exact i.isLt
  · let r' : Fin m := ⟨(D.rowOfIdx i).val + 1, Nat.lt_of_le_of_ne (D.rowOfIdx i).isLt hlast⟩
    by_contra hle; push Not at hle
    exact (not_le_of_gt (Nat.lt_succ_self (D.rowOfIdx i)))
      (Finset.le_max' _ r' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))

/-- Every storage slot `i` belongs to `D.rowSlice (D.rowOfIdx i)`. -/
theorem mem_rowSlice_rowOfIdx (D : DACSR m n nnz R) (i : Fin nnz) :
    i ∈ D.rowSlice (D.rowOfIdx i) :=
  (D.mem_rowSlice_iff (D.rowOfIdx i) i).mpr
    ⟨D.rowptr_castSucc_le_rowOfIdx i, D.lt_rowptr_succ_rowOfIdx i⟩

@[simp]
theorem rowOfIdx_eq_iff (D : DACSR m n nnz R) (i : Fin nnz) (r : Fin m) :
    D.rowOfIdx i = r ↔ D.rowptr r.castSucc ≤ i.val ∧ i.val < D.rowptr r.succ := by
  refine ⟨fun h ↦ h ▸ ⟨D.rowptr_castSucc_le_rowOfIdx i, D.lt_rowptr_succ_rowOfIdx i⟩, fun hr ↦ ?_⟩
  by_contra hne
  have hown := (D.mem_rowSlice_iff _ i).mp (D.mem_rowSlice_rowOfIdx i)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : D.rowptr (D.rowOfIdx i).succ ≤ D.rowptr r.castSucc := D.rowptr_mono hlt
    omega
  · have hmono : D.rowptr r.succ ≤ D.rowptr (D.rowOfIdx i).castSucc := D.rowptr_mono hgt
    omega

/-- If `i ∈ D.rowSlice r`, then `D.rowOfIdx i = r`. -/
theorem rowOfIdx_eq_of_mem_rowSlice {D : DACSR m n nnz R} {r : Fin m} {i : Fin nnz}
    (hi : i ∈ D.rowSlice r) : D.rowOfIdx i = r :=
  (D.rowOfIdx_eq_iff i r).mpr ((D.mem_rowSlice_iff r i).mp hi)

/-- Diagonal offset bounds at the owning row `D.rowOfIdx i`. -/
theorem dcolids_bounds_rowOfIdx (D : DACSR m n nnz R) (i : Fin nnz) :
    -(D.rowOfIdx i : ℤ) ≤ D.dcolids i ∧ D.dcolids i < (n : ℤ) - (D.rowOfIdx i : ℤ) :=
  D.dcolids_bounds (D.rowOfIdx i) i (D.rowptr_castSucc_le_rowOfIdx i)
    (D.lt_rowptr_succ_rowOfIdx i)

/-- Diagonal offset bounds for any slot `i ∈ D.rowSlice r`. -/
theorem dcolids_bounds_of_mem_rowSlice {D : DACSR m n nnz R} {r : Fin m} {i : Fin nnz}
    (hi : i ∈ D.rowSlice r) :
    -(r : ℤ) ≤ D.dcolids i ∧ D.dcolids i < (n : ℤ) - (r : ℤ) :=
  D.dcolids_bounds r i ((D.mem_rowSlice_iff r i).mp hi).1 ((D.mem_rowSlice_iff r i).mp hi).2

/-- For `i ∈ D.rowSlice r`, the shifted column index `(r : ℤ) + D.dcolids i` is nonnegative. -/
theorem add_dcolids_nonneg_of_mem_rowSlice {D : DACSR m n nnz R} {r : Fin m} {i : Fin nnz}
    (hi : i ∈ D.rowSlice r) : 0 ≤ (r : ℤ) + D.dcolids i := by
  have hb := D.dcolids_bounds_of_mem_rowSlice hi; omega

/-- For `i ∈ D.rowSlice r`, the shifted column index `(r : ℤ) + D.dcolids i` is strictly less than
`n`. -/
theorem add_dcolids_lt_of_mem_rowSlice {D : DACSR m n nnz R} {r : Fin m} {i : Fin nnz}
    (hi : i ∈ D.rowSlice r) : (r : ℤ) + D.dcolids i < (n : ℤ) := by
  have hb := D.dcolids_bounds_of_mem_rowSlice hi; omega

/-- Absolute column index `c_i = r_i + dcolids[i] : Fin n` recovered from a DA-CSR slot `i`. -/
def absColIdx (D : DACSR m n nnz R) (i : Fin nnz) : Fin n :=
  ⟨((D.rowOfIdx i : ℤ) + D.dcolids i).toNat, by have hb := D.dcolids_bounds_rowOfIdx i; omega⟩

/-- Natural-number value of `D.absColIdx i` expressed via `Int.natAbs`. -/
theorem absColIdx_val (D : DACSR m n nnz R) (i : Fin nnz) :
    (D.absColIdx i).val = Int.natAbs ((D.rowOfIdx i : ℤ) + D.dcolids i) := by
  dsimp [absColIdx]; have hb := D.dcolids_bounds_rowOfIdx i; omega

@[simp, grind =]
theorem coe_absColIdx (D : DACSR m n nnz R) (i : Fin nnz) :
    (D.absColIdx i : ℤ) = (D.rowOfIdx i : ℤ) + D.dcolids i := by
  dsimp [absColIdx]; have hb := D.dcolids_bounds_rowOfIdx i; omega

/-- Each stored diagonal offset equals `(D.absColIdx i : ℤ) - (D.rowOfIdx i : ℤ)`. -/
theorem dcolids_eq_sub_absColIdx (D : DACSR m n nnz R) (i : Fin nnz) :
    D.dcolids i = (D.absColIdx i : ℤ) - (D.rowOfIdx i : ℤ) := by simp

/-- For `i ∈ D.rowSlice r`, `(D.absColIdx i : ℤ) = (r : ℤ) + D.dcolids i`. -/
theorem coe_absColIdx_of_mem_rowSlice {D : DACSR m n nnz R} {r : Fin m} {i : Fin nnz}
    (hi : i ∈ D.rowSlice r) : (D.absColIdx i : ℤ) = (r : ℤ) + D.dcolids i := by
  rw [D.coe_absColIdx i, D.rowOfIdx_eq_of_mem_rowSlice hi]

end Basic

end DACSR

section CSRConversion

variable {m n nnz : ℕ} {R : Type*}

/-- Convert a standard CSR representation `C` into DA-CSR by replacing each absolute column index
`c_i` with its relative diagonal offset `c_i - r_i`. -/
def CSR.toDACSR (C : CSR m n nnz R) : DACSR m n nnz R where
  rowptr := C.rowptr
  dcolids := fun i ↦ (C.colids i : ℤ) - (C.rowOfIdx i : ℤ)
  values := C.values
  rowptr_zero := C.rowptr_zero
  rowptr_last := C.rowptr_last
  rowptr_mono := C.rowptr_mono
  dcolids_bounds := fun r i hi₁ hi₂ ↦ by
    have hr : C.rowOfIdx i = r := (C.rowOfIdx_eq_iff i r).mpr ⟨hi₁, hi₂⟩
    have hc : (C.colids i).val < n := (C.colids i).isLt
    rw [hr]; omega
  dcolids_nodup_per_row := fun r i j hi₁ hi₂ hj₁ hj₂ hd ↦ by
    have hri : C.rowOfIdx i = r := (C.rowOfIdx_eq_iff i r).mpr ⟨hi₁, hi₂⟩
    have hrj : C.rowOfIdx j = r := (C.rowOfIdx_eq_iff j r).mpr ⟨hj₁, hj₂⟩
    rw [hri, hrj] at hd
    exact C.colids_nodup_per_row r i j hi₁ hi₂ hj₁ hj₂ (Fin.ext (by omega))

/-- Definitional characterization of `CSR.toDACSR`. -/
theorem CSR.toDACSR_def (C : CSR m n nnz R) :
    (CSR.toDACSR C).rowptr = C.rowptr ∧
    (∀ i : Fin nnz, (CSR.toDACSR C).dcolids i = (C.colids i : ℤ) - (C.rowOfIdx i : ℤ)) ∧
    (CSR.toDACSR C).values = C.values :=
  ⟨rfl, fun _ ↦ rfl, rfl⟩

@[simp, grind =] theorem CSR.toDACSR_rowptr (C : CSR m n nnz R) :
    (CSR.toDACSR C).rowptr = C.rowptr := rfl

@[simp, grind =] theorem CSR.toDACSR_dcolids (C : CSR m n nnz R) (i : Fin nnz) :
    (CSR.toDACSR C).dcolids i = (C.colids i : ℤ) - (C.rowOfIdx i : ℤ) := rfl

@[simp, grind =] theorem CSR.toDACSR_values (C : CSR m n nnz R) :
    (CSR.toDACSR C).values = C.values := rfl

/-- Convert a DA-CSR representation `D` back into standard CSR by recovering absolute column
indices `D.absColIdx`. -/
def DACSR.toCSR (D : DACSR m n nnz R) : CSR m n nnz R where
  rowptr := D.rowptr
  colids := D.absColIdx
  values := D.values
  rowptr_zero := D.rowptr_zero
  rowptr_last := D.rowptr_last
  rowptr_mono := D.rowptr_mono
  colids_nodup_per_row := fun r i j hi₁ hi₂ hj₁ hj₂ hc ↦ by
    have hri : D.rowOfIdx i = r := (D.rowOfIdx_eq_iff i r).mpr ⟨hi₁, hi₂⟩
    have hrj : D.rowOfIdx j = r := (D.rowOfIdx_eq_iff j r).mpr ⟨hj₁, hj₂⟩
    have hci : (D.absColIdx i : ℤ) = (D.absColIdx j : ℤ) := by rw [hc]
    rw [D.coe_absColIdx i, D.coe_absColIdx j, hri, hrj] at hci
    exact D.dcolids_nodup_per_row r i j hi₁ hi₂ hj₁ hj₂ (by omega)

/-- Definitional characterization of `DACSR.toCSR`. -/
theorem DACSR.toCSR_def (D : DACSR m n nnz R) :
    D.toCSR.rowptr = D.rowptr ∧ D.toCSR.colids = D.absColIdx ∧ D.toCSR.values = D.values :=
  ⟨rfl, rfl, rfl⟩

@[simp, grind =] theorem DACSR.toCSR_rowptr (D : DACSR m n nnz R) : D.toCSR.rowptr = D.rowptr := rfl
@[simp, grind =] theorem DACSR.toCSR_colids (D : DACSR m n nnz R) : D.toCSR.colids = D.absColIdx :=
  rfl
@[simp, grind =] theorem DACSR.toCSR_values (D : DACSR m n nnz R) : D.toCSR.values = D.values := rfl

@[simp, grind =] theorem CSR.rowSlice_toDACSR (C : CSR m n nnz R) (r : Fin m) :
    (CSR.toDACSR C).rowSlice r = C.rowSlice r := by
  ext i; rw [DACSR.mem_rowSlice_iff, Matrix.CSR.mem_rowSlice_iff, CSR.toDACSR_rowptr]

@[simp, grind =] theorem DACSR.rowSlice_toCSR (D : DACSR m n nnz R) (r : Fin m) :
    D.toCSR.rowSlice r = D.rowSlice r := by
  ext i; rw [Matrix.CSR.mem_rowSlice_iff, DACSR.mem_rowSlice_iff, DACSR.toCSR_rowptr]

@[simp, grind =] theorem CSR.rowOfIdx_toDACSR (C : CSR m n nnz R) (i : Fin nnz) :
    (CSR.toDACSR C).rowOfIdx i = C.rowOfIdx i := by
  rw [DACSR.rowOfIdx_eq_iff, CSR.toDACSR_rowptr]
  exact ⟨C.rowptr_castSucc_le_rowOfIdx i, C.lt_rowptr_succ_rowOfIdx i⟩

@[simp, grind =] theorem DACSR.rowOfIdx_toCSR (D : DACSR m n nnz R) (i : Fin nnz) :
    D.toCSR.rowOfIdx i = D.rowOfIdx i := by
  rw [Matrix.CSR.rowOfIdx_eq_iff, DACSR.toCSR_rowptr]
  exact ⟨D.rowptr_castSucc_le_rowOfIdx i, D.lt_rowptr_succ_rowOfIdx i⟩

@[simp, grind =] theorem CSR.absColIdx_toDACSR (C : CSR m n nnz R) (i : Fin nnz) :
    (CSR.toDACSR C).absColIdx i = C.colids i := by
  apply Fin.ext
  have h : ((CSR.toDACSR C).absColIdx i : ℤ) = (C.colids i : ℤ) := by
    rw [DACSR.coe_absColIdx, CSR.rowOfIdx_toDACSR, CSR.toDACSR_dcolids, add_sub_cancel]
  exact Int.ofNat.inj h

/-- Converting `CSR` to `DACSR` and back is the identity ("at no loss of information"). -/
@[simp]
theorem CSR.toDACSR_toCSR (C : CSR m n nnz R) : (CSR.toDACSR C).toCSR = C :=
  Matrix.CSR.ext rfl (funext (CSR.absColIdx_toDACSR C)) rfl

/-- Converting `DACSR` to `CSR` and back is the identity. -/
@[simp]
theorem DACSR.toCSR_toDACSR (D : DACSR m n nnz R) : CSR.toDACSR D.toCSR = D := by
  refine DACSR.ext rfl (funext fun i ↦ ?_) rfl
  rw [CSR.toDACSR_dcolids, DACSR.toCSR_colids, DACSR.rowOfIdx_toCSR, DACSR.coe_absColIdx,
    add_sub_cancel_left]

end CSRConversion

/-- Explicit lossless equivalence between CSR and DA-CSR representations of shape `m × n` and slot
count `nnz`. -/
def CSR.equivDACSR (m n nnz : ℕ) (R : Type*) : CSR m n nnz R ≃ DACSR m n nnz R where
  toFun := CSR.toDACSR
  invFun := DACSR.toCSR
  left_inv := CSR.toDACSR_toCSR
  right_inv := DACSR.toCSR_toDACSR

@[simp] theorem CSR.equivDACSR_apply (m n nnz : ℕ) (R : Type*) (C : CSR m n nnz R) :
    CSR.equivDACSR m n nnz R C = CSR.toDACSR C := rfl

@[simp] theorem CSR.equivDACSR_symm_apply (m n nnz : ℕ) (R : Type*) (D : DACSR m n nnz R) :
    (CSR.equivDACSR m n nnz R).symm D = D.toCSR := rfl

namespace DACSR

section MatrixAndStrictness

variable {m n nnz : ℕ} {R : Type*}

/-- A DA-CSR row pointer `D.rowptr r` is strictly less than `nnz` if and only if some row `r' ≥ r`
contains at least one stored slot. -/
theorem rowptr_lt_nnz_iff (D : DACSR m n nnz R) (r : Fin (m + 1)) :
    D.rowptr r < nnz ↔
      ∃ r' : Fin m, r ≤ r'.castSucc ∧ D.rowptr r'.castSucc < D.rowptr r'.succ := by
  simpa only [D.toCSR_rowptr] using D.toCSR.rowptr_lt_nnz_iff r

@[simp] theorem card_rowSlice (D : DACSR m n nnz R) (r : Fin m) :
    (D.rowSlice r).card = D.rowptr r.succ - D.rowptr r.castSucc := by
  simpa only [D.rowSlice_toCSR, D.toCSR_rowptr] using D.toCSR.card_rowSlice r

/-- Distinct rows have disjoint DA-CSR row slices. -/
theorem disjoint_rowSlice (D : DACSR m n nnz R) {r₁ r₂ : Fin m} (h : r₁ ≠ r₂) :
    Disjoint (D.rowSlice r₁) (D.rowSlice r₂) := by
  simpa only [D.rowSlice_toCSR] using D.toCSR.disjoint_rowSlice h

@[simp] theorem biUnion_rowSlice (D : DACSR m n nnz R) :
    Finset.univ.biUnion D.rowSlice = Finset.univ := by
  simpa only [Finset.biUnion_congr rfl fun r _ ↦ D.rowSlice_toCSR r] using D.toCSR.biUnion_rowSlice

/-- The DA-CSR row-slice cardinalities sum to `nnz`. -/
theorem sum_card_rowSlice (D : DACSR m n nnz R) : ∑ r : Fin m, (D.rowSlice r).card = nnz := by
  simpa only [D.rowSlice_toCSR] using D.toCSR.sum_card_rowSlice

/-- Matrix reconstructed from a DA-CSR representation over any additive commutative monoid. -/
def toMatrix [AddCommMonoid R] (D : DACSR m n nnz R) : Matrix (Fin m) (Fin n) R :=
  D.toCSR.toMatrix

/-- Definitional unfolding of `DACSR.toMatrix`. -/
theorem toMatrix_def [AddCommMonoid R] (D : DACSR m n nnz R) : D.toMatrix = D.toCSR.toMatrix := rfl

@[simp, grind =] theorem toMatrix_toCSR [AddCommMonoid R] (D : DACSR m n nnz R) :
    D.toCSR.toMatrix = D.toMatrix := rfl

/-- Entrywise formula for `DACSR.toMatrix`. -/
theorem toMatrix_apply [AddCommMonoid R] (D : DACSR m n nnz R) (r : Fin m) (c : Fin n) :
    D.toMatrix r c = ∑ i ∈ D.rowSlice r, if D.absColIdx i = c then D.values i else 0 := by
  rw [toMatrix_def, Matrix.CSR.toMatrix_apply, D.rowSlice_toCSR, D.toCSR_colids, D.toCSR_values]

@[simp, grind =] theorem toMatrix_apply_absColIdx_of_mem_rowSlice [AddCommMonoid R]
    (D : DACSR m n nnz R) {r : Fin m} {i : Fin nnz} (hi : i ∈ D.rowSlice r) :
    D.toMatrix r (D.absColIdx i) = D.values i := by
  have hi' : i ∈ D.toCSR.rowSlice r := by rwa [D.rowSlice_toCSR]
  simpa only [D.toMatrix_toCSR, D.toCSR_colids, D.toCSR_values] using
    D.toCSR.toMatrix_apply_colids_of_mem_rowSlice hi'

/-- Evaluating `D.toMatrix` at `(D.rowOfIdx i, D.absColIdx i)` recovers `D.values i`. -/
theorem toMatrix_rowOfIdx_absColIdx [AddCommMonoid R] (D : DACSR m n nnz R) (i : Fin nnz) :
    D.toMatrix (D.rowOfIdx i) (D.absColIdx i) = D.values i :=
  D.toMatrix_apply_absColIdx_of_mem_rowSlice (D.mem_rowSlice_rowOfIdx i)

/-- If column `c` does not appear as `D.absColIdx i` for any `i ∈ D.rowSlice r`, then
`D.toMatrix r c = 0`. -/
theorem toMatrix_apply_eq_zero_of_forall_absColIdx_ne [AddCommMonoid R] (D : DACSR m n nnz R)
    {r : Fin m} {c : Fin n} (hc : ∀ i ∈ D.rowSlice r, D.absColIdx i ≠ c) :
    D.toMatrix r c = 0 := by
  rw [toMatrix_def]
  refine D.toCSR.toMatrix_apply_eq_zero_of_forall_colids_ne fun i hi ↦ ?_
  rw [D.rowSlice_toCSR] at hi; rw [D.toCSR_colids]; exact hc i hi

/-- The number of nonzero entries in `D.toMatrix` is at most the slot count `nnz`. -/
theorem nnz_toMatrix_le [AddCommMonoid R] (D : DACSR m n nnz R) : D.toMatrix.nnz ≤ nnz := by
  rw [toMatrix_def]; exact D.toCSR.nnz_toMatrix_le

/-- A DA-CSR representation is *strict* (zero-free) if every stored value is nonzero. -/
def IsStrict [Zero R] (D : DACSR m n nnz R) : Prop := ∀ i : Fin nnz, D.values i ≠ 0

/-- Definitional unfolding of `DACSR.IsStrict`. -/
theorem isStrict_def [Zero R] (D : DACSR m n nnz R) : D.IsStrict ↔ ∀ i : Fin nnz, D.values i ≠ 0 :=
  Iff.rfl

@[simp, grind =] theorem isStrict_toCSR_iff [Zero R] (D : DACSR m n nnz R) :
    D.toCSR.IsStrict ↔ D.IsStrict := by
  rw [Matrix.CSR.isStrict_def, isStrict_def, D.toCSR_values]

/-- A DA-CSR representation is strict if and only if `D.toMatrix.nnz = nnz`. -/
theorem isStrict_iff_nnz_toMatrix_eq [AddCommMonoid R] (D : DACSR m n nnz R) :
    D.IsStrict ↔ D.toMatrix.nnz = nnz := by
  rw [← D.isStrict_toCSR_iff, D.toCSR.isStrict_iff_nnz_toMatrix_eq, D.toMatrix_toCSR]

/-- A DA-CSR representation is *row-sorted* if diagonal offsets strictly increase inside each
row. -/
def IsRowSorted (D : DACSR m n nnz R) : Prop :=
  ∀ (r : Fin m) (i j : Fin nnz),
    D.rowptr r.castSucc ≤ i.val → i.val < j.val → j.val < D.rowptr r.succ →
    D.dcolids i < D.dcolids j

/-- Definitional unfolding of `DACSR.IsRowSorted`. -/
theorem isRowSorted_def (D : DACSR m n nnz R) :
    D.IsRowSorted ↔
      ∀ (r : Fin m) (i j : Fin nnz),
        D.rowptr r.castSucc ≤ i.val → i.val < j.val → j.val < D.rowptr r.succ →
        D.dcolids i < D.dcolids j := Iff.rfl

/-- Diagonal offsets strictly increase within each row slice if and only if absolute column indices
strictly increase within each row slice. -/
@[simp, grind =]
theorem isRowSorted_toCSR_iff (D : DACSR m n nnz R) : D.toCSR.IsRowSorted ↔ D.IsRowSorted := by
  rw [Matrix.CSR.isRowSorted_def, isRowSorted_def]
  simp only [D.toCSR_rowptr, D.toCSR_colids]
  refine ⟨fun h r i j hi₁ hij hj₂ ↦ ?_, fun h r i j hi₁ hij hj₂ ↦ ?_⟩
  · have hlt : ((D.absColIdx i : ℕ) : ℤ) < ((D.absColIdx j : ℕ) : ℤ) :=
      Int.ofNat_lt.mpr (h r i j hi₁ hij hj₂)
    have hri : D.rowOfIdx i = r := (D.rowOfIdx_eq_iff i r).mpr ⟨hi₁, lt_trans hij hj₂⟩
    have hrj : D.rowOfIdx j = r := (D.rowOfIdx_eq_iff j r).mpr ⟨le_trans hi₁ hij.le, hj₂⟩
    rw [D.coe_absColIdx i, D.coe_absColIdx j, hri, hrj] at hlt; omega
  · have hri : D.rowOfIdx i = r := (D.rowOfIdx_eq_iff i r).mpr ⟨hi₁, lt_trans hij hj₂⟩
    have hrj : D.rowOfIdx j = r := (D.rowOfIdx_eq_iff j r).mpr ⟨le_trans hi₁ hij.le, hj₂⟩
    have hlt : ((D.absColIdx i : ℕ) : ℤ) < ((D.absColIdx j : ℕ) : ℤ) := by
      rw [D.coe_absColIdx i, D.coe_absColIdx j, hri, hrj]
      have hd := h r i j hi₁ hij hj₂; omega
    exact Int.ofNat_lt.mp hlt

end MatrixAndStrictness

end DACSR

section CSRStrictnessBridge

variable {m n nnz : ℕ} {R : Type*}

@[simp, grind =] theorem CSR.toMatrix_toDACSR [AddCommMonoid R] (C : CSR m n nnz R) :
    (CSR.toDACSR C).toMatrix = C.toMatrix := by rw [DACSR.toMatrix_def, CSR.toDACSR_toCSR]

@[simp, grind =] theorem CSR.isStrict_toDACSR_iff [Zero R] (C : CSR m n nnz R) :
    (CSR.toDACSR C).IsStrict ↔ C.IsStrict := by
  rw [DACSR.isStrict_def, Matrix.CSR.isStrict_def, CSR.toDACSR_values]

@[simp, grind =] theorem CSR.isRowSorted_toDACSR_iff (C : CSR m n nnz R) :
    (CSR.toDACSR C).IsRowSorted ↔ C.IsRowSorted := by
  rw [← (CSR.toDACSR C).isRowSorted_toCSR_iff, CSR.toDACSR_toCSR]

end CSRStrictnessBridge

/-- Canonical strict, row-sorted DA-CSR representation of an `m × n` matrix over `R`. -/
@[ext]
structure StrictDACSR (m n : ℕ) (R : Type*) [Zero R] where
  /-- Exact number of nonzero entries stored in the DA-CSR representation. -/
  nnz : ℕ
  /-- Underlying DA-CSR arrays of shape `m × n` and slot count `nnz`. -/
  dacsr : DACSR m n nnz R
  /-- Every stored entry is nonzero. -/
  is_strict : dacsr.IsStrict
  /-- Diagonal offsets are strictly increasing within every row slice. -/
  is_row_sorted : dacsr.IsRowSorted

section StrictConversion

variable {m n : ℕ} {R : Type*}

/-- Convert a canonical strict DA-CSR representation into a canonical strict CSR representation. -/
def StrictDACSR.toStrictCSR [Zero R] (S : StrictDACSR m n R) : StrictCSR m n R where
  nnz := S.nnz
  csr := S.dacsr.toCSR
  is_strict := S.dacsr.isStrict_toCSR_iff.mpr S.is_strict
  is_row_sorted := S.dacsr.isRowSorted_toCSR_iff.mpr S.is_row_sorted

/-- Definitional characterization of `StrictDACSR.toStrictCSR`. -/
theorem StrictDACSR.toStrictCSR_def [Zero R] (S : StrictDACSR m n R) :
    S.toStrictCSR.nnz = S.nnz ∧ S.toStrictCSR.csr = S.dacsr.toCSR := ⟨rfl, rfl⟩

/-- Convert a canonical strict CSR representation into a canonical strict DA-CSR representation. -/
def StrictCSR.toStrictDACSR [Zero R] (S : StrictCSR m n R) : StrictDACSR m n R where
  nnz := S.nnz
  dacsr := CSR.toDACSR S.csr
  is_strict := (CSR.isStrict_toDACSR_iff S.csr).mpr S.is_strict
  is_row_sorted := (CSR.isRowSorted_toDACSR_iff S.csr).mpr S.is_row_sorted

/-- Definitional characterization of `StrictCSR.toStrictDACSR`. -/
theorem StrictCSR.toStrictDACSR_def [Zero R] (S : StrictCSR m n R) :
    (StrictCSR.toStrictDACSR S).nnz = S.nnz ∧
      (StrictCSR.toStrictDACSR S).dacsr = CSR.toDACSR S.csr := ⟨rfl, rfl⟩

@[simp] theorem StrictDACSR.toStrictCSR_toStrictDACSR [Zero R] (S : StrictDACSR m n R) :
    StrictCSR.toStrictDACSR S.toStrictCSR = S := by
  cases S; simp [StrictDACSR.toStrictCSR, StrictCSR.toStrictDACSR]

@[simp] theorem StrictCSR.toStrictDACSR_toStrictCSR [Zero R] (S : StrictCSR m n R) :
    (StrictCSR.toStrictDACSR S).toStrictCSR = S := by
  cases S; simp [StrictDACSR.toStrictCSR, StrictCSR.toStrictDACSR]

end StrictConversion

/-- Computable lossless equivalence between canonical strict DA-CSR and strict CSR formats. -/
def StrictDACSR.equivStrictCSR (m n : ℕ) (R : Type*) [Zero R] :
    StrictDACSR m n R ≃ StrictCSR m n R where
  toFun := StrictDACSR.toStrictCSR
  invFun := StrictCSR.toStrictDACSR
  left_inv := StrictDACSR.toStrictCSR_toStrictDACSR
  right_inv := StrictCSR.toStrictDACSR_toStrictCSR

@[simp] theorem StrictDACSR.equivStrictCSR_apply (m n : ℕ) (R : Type*) [Zero R]
    (S : StrictDACSR m n R) : StrictDACSR.equivStrictCSR m n R S = S.toStrictCSR := rfl

@[simp] theorem StrictDACSR.equivStrictCSR_symm_apply (m n : ℕ) (R : Type*) [Zero R]
    (S : StrictCSR m n R) :
    (StrictDACSR.equivStrictCSR m n R).symm S = StrictCSR.toStrictDACSR S := rfl

section StrictMatrixBridge

variable {m n : ℕ} {R : Type*}

/-- Matrix reconstructed from a canonical strict DA-CSR representation. -/
def StrictDACSR.toMatrix [AddCommMonoid R] (S : StrictDACSR m n R) : Matrix (Fin m) (Fin n) R :=
  S.dacsr.toMatrix

/-- Definitional unfolding of `StrictDACSR.toMatrix`. -/
theorem StrictDACSR.toMatrix_def [AddCommMonoid R] (S : StrictDACSR m n R) :
    S.toMatrix = S.dacsr.toMatrix := rfl

@[simp, grind =] theorem StrictDACSR.toMatrix_toStrictCSR [AddCommMonoid R]
    (S : StrictDACSR m n R) : S.toStrictCSR.toMatrix = S.toMatrix := rfl

@[simp, grind =] theorem StrictCSR.toMatrix_toStrictDACSR [AddCommMonoid R]
    (S : StrictCSR m n R) : (StrictCSR.toStrictDACSR S).toMatrix = S.toMatrix := by
  cases S; simp [StrictCSR.toStrictDACSR, StrictDACSR.toMatrix_def, Matrix.StrictCSR.toMatrix_def]

/-- Canonical matrix reconstruction `StrictDACSR.toMatrix` is injective. -/
theorem StrictDACSR.toMatrix_injective [AddCommMonoid R] :
    Function.Injective (StrictDACSR.toMatrix : StrictDACSR m n R → Matrix (Fin m) (Fin n) R) := by
  intro S₁ S₂ h
  apply (StrictDACSR.equivStrictCSR m n R).injective
  apply Matrix.StrictCSR.toMatrix_injective
  simpa only [StrictDACSR.equivStrictCSR_apply, StrictDACSR.toMatrix_toStrictCSR] using h

/-- Canonical strict row-sorted DA-CSR representation of a matrix `A : Matrix (Fin m) (Fin n) R`. -/
noncomputable def toStrictDACSR [Zero R] (A : Matrix (Fin m) (Fin n) R) : StrictDACSR m n R :=
  StrictCSR.toStrictDACSR A.toStrictCSR

/-- Definitional unfolding of `Matrix.toStrictDACSR`. -/
theorem toStrictDACSR_def [Zero R] (A : Matrix (Fin m) (Fin n) R) :
    toStrictDACSR A = StrictCSR.toStrictDACSR A.toStrictCSR := rfl

@[simp] theorem toStrictDACSR_nnz [Zero R] (A : Matrix (Fin m) (Fin n) R) :
    (toStrictDACSR A).nnz = A.nnz := by
  rw [toStrictDACSR_def, (StrictCSR.toStrictDACSR_def A.toStrictCSR).1, toStrictCSR_nnz]

@[simp] theorem toStrictDACSR_toMatrix [AddCommMonoid R] (A : Matrix (Fin m) (Fin n) R) :
    (toStrictDACSR A).toMatrix = A := by
  rw [toStrictDACSR_def, StrictCSR.toMatrix_toStrictDACSR, toStrictCSR_toMatrix]

end StrictMatrixBridge

/-- Canonical bijection between strict row-sorted DA-CSR representations of shape `m × n` over `R`
and `Matrix (Fin m) (Fin n) R`. -/
noncomputable def StrictDACSR.equivMatrix (m n : ℕ) (R : Type*) [AddCommMonoid R] :
    StrictDACSR m n R ≃ Matrix (Fin m) (Fin n) R where
  toFun := StrictDACSR.toMatrix
  invFun := toStrictDACSR
  left_inv S := StrictDACSR.toMatrix_injective (toStrictDACSR_toMatrix S.toMatrix)
  right_inv A := toStrictDACSR_toMatrix A

@[simp] theorem StrictDACSR.equivMatrix_apply (m n : ℕ) (R : Type*) [AddCommMonoid R]
    (S : StrictDACSR m n R) : StrictDACSR.equivMatrix m n R S = S.toMatrix := rfl

@[simp] theorem StrictDACSR.equivMatrix_symm_apply (m n : ℕ) (R : Type*) [AddCommMonoid R]
    (A : Matrix (Fin m) (Fin n) R) :
    (StrictDACSR.equivMatrix m n R).symm A = toStrictDACSR A := rfl

/-! ### 2. Diagonal Offset Range, Bandwidth, and Signed Two's-Complement Bit-Width -/

section PatternBandwidth

variable {m n nnz : ℕ} {R : Type*}

/-- Pattern bandwidth of a DA-CSR representation `D`: the maximum of `|D.dcolids i|` over all
stored pattern slots `i : Fin nnz` (defaulting to `0` when `nnz = 0`). -/
def DACSR.patternBandwidth (D : DACSR m n nnz R) : ℕ :=
  Finset.univ.sup fun i : Fin nnz ↦ Int.natAbs (D.dcolids i)

/-- Definitional unfolding of `DACSR.patternBandwidth`. -/
theorem DACSR.patternBandwidth_def (D : DACSR m n nnz R) :
    D.patternBandwidth = Finset.univ.sup fun i : Fin nnz ↦ Int.natAbs (D.dcolids i) := rfl

/-- Every stored offset in `D` has `Int.natAbs (D.dcolids i) ≤ D.patternBandwidth`. -/
theorem DACSR.natAbs_dcolids_le_patternBandwidth (D : DACSR m n nnz R) (i : Fin nnz) :
    Int.natAbs (D.dcolids i) ≤ D.patternBandwidth :=
  Finset.le_sup (f := fun j : Fin nnz ↦ Int.natAbs (D.dcolids j)) (Finset.mem_univ i)

/-- Unconditional pattern offset bound: every stored offset in `D` lies in
`[-D.patternBandwidth, D.patternBandwidth]`. -/
theorem DACSR.dcolids_mem_Icc_patternBandwidth (D : DACSR m n nnz R) (i : Fin nnz) :
    -(D.patternBandwidth : ℤ) ≤ D.dcolids i ∧ D.dcolids i ≤ (D.patternBandwidth : ℤ) := by
  have hle := D.natAbs_dcolids_le_patternBandwidth i; omega

/-- The numerical rectangular bandwidth of `D.toMatrix` never exceeds `D.patternBandwidth`. -/
theorem DACSR.rectBandwidth_toMatrix_le_patternBandwidth [AddCommMonoid R]
    (D : DACSR m n nnz R) : D.toMatrix.rectBandwidth ≤ D.patternBandwidth := by
  rw [← hasRectBandwidth_iff_rectBandwidth_le, hasRectBandwidth_iff]
  intro r c hrc
  obtain ⟨i, hi, hcol⟩ : ∃ i ∈ D.rowSlice r, D.absColIdx i = c := by
    by_contra hnone; push Not at hnone
    exact hrc (D.toMatrix_apply_eq_zero_of_forall_absColIdx_ne hnone)
  have hsub : (c : ℤ) - (r : ℤ) = D.dcolids i := by
    rw [← hcol, D.coe_absColIdx_of_mem_rowSlice hi, add_sub_cancel_left]
  rw [hsub]; exact D.natAbs_dcolids_le_patternBandwidth i

/-- For any strict (zero-free) DA-CSR representation `D`, the pattern bandwidth coincides with the
exact rectangular matrix bandwidth `D.toMatrix.rectBandwidth`. -/
theorem DACSR.IsStrict.patternBandwidth_eq_rectBandwidth [AddCommMonoid R]
    {D : DACSR m n nnz R} (hD : D.IsStrict) :
    D.patternBandwidth = D.toMatrix.rectBandwidth := by
  have hC : D.toCSR.IsStrict := D.isStrict_toCSR_iff.mpr hD
  rw [DACSR.toMatrix_def, hC.rectBandwidth_toMatrix, DACSR.patternBandwidth_def]
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [D.toCSR_colids, D.rowOfIdx_toCSR, D.coe_absColIdx i, add_sub_cancel_left]

/-- For any strict DA-CSR representation `D`, every stored diagonal offset `D.dcolids i` lies in
`[-w(D.toMatrix), w(D.toMatrix)]`. -/
theorem DACSR.IsStrict.dcolids_mem_Icc_rectBandwidth [AddCommMonoid R]
    {D : DACSR m n nnz R} (hD : D.IsStrict) (i : Fin nnz) :
    -(D.toMatrix.rectBandwidth : ℤ) ≤ D.dcolids i ∧
      D.dcolids i ≤ (D.toMatrix.rectBandwidth : ℤ) := by
  rw [← hD.patternBandwidth_eq_rectBandwidth]; exact D.dcolids_mem_Icc_patternBandwidth i

end PatternBandwidth

section StrictPatternBandwidth

variable {m n : ℕ} {R : Type*} [AddCommMonoid R]

@[simp] theorem StrictDACSR.patternBandwidth_dacsr (S : StrictDACSR m n R) :
    S.dacsr.patternBandwidth = S.toMatrix.rectBandwidth := by
  rw [StrictDACSR.toMatrix_def, S.is_strict.patternBandwidth_eq_rectBandwidth]

/-- Every stored offset of `toStrictDACSR A` lies in `[-A.rectBandwidth, A.rectBandwidth]`. -/
theorem toStrictDACSR_dcolids_mem_Icc_rectBandwidth (A : Matrix (Fin m) (Fin n) R)
    (i : Fin (toStrictDACSR A).nnz) :
    -(A.rectBandwidth : ℤ) ≤ (toStrictDACSR A).dacsr.dcolids i ∧
      (toStrictDACSR A).dacsr.dcolids i ≤ (A.rectBandwidth : ℤ) := by
  have h := (toStrictDACSR A).is_strict.dcolids_mem_Icc_rectBandwidth i
  rwa [← StrictDACSR.toMatrix_def, toStrictDACSR_toMatrix] at h

end StrictPatternBandwidth

section TwosComplement

/-- Signed $b$-bit two's-complement integer representability: `1 ≤ b` and
`-2^{b - 1} ≤ z < 2^{b - 1}`. -/
def MemSignedTwosComp (b : ℕ) (z : ℤ) : Prop :=
  1 ≤ b ∧ -(2 ^ (b - 1) : ℤ) ≤ z ∧ z < (2 ^ (b - 1) : ℤ)

/-- Definitional unfolding of `Matrix.MemSignedTwosComp`. -/
theorem memSignedTwosComp_def (b : ℕ) (z : ℤ) :
    MemSignedTwosComp b z ↔ 1 ≤ b ∧ -(2 ^ (b - 1) : ℤ) ≤ z ∧ z < (2 ^ (b - 1) : ℤ) := Iff.rfl

@[simp] theorem not_memSignedTwosComp_zero (z : ℤ) : ¬ MemSignedTwosComp 0 z := by
  rw [memSignedTwosComp_def]; omega

@[simp, grind =] theorem memSignedTwosComp_sixteen_iff (z : ℤ) :
    MemSignedTwosComp 16 z ↔ -32768 ≤ z ∧ z < 32768 := by rw [memSignedTwosComp_def]; norm_num

@[simp, grind =] theorem memSignedTwosComp_thirtyTwo_iff (z : ℤ) :
    MemSignedTwosComp 32 z ↔ -2147483648 ≤ z ∧ z < 2147483648 := by
  rw [memSignedTwosComp_def]; norm_num

/-- Monotonicity of signed two's-complement representability in the bit-width `b`. -/
theorem MemSignedTwosComp.mono {b₁ b₂ : ℕ} {z : ℤ} (hz : MemSignedTwosComp b₁ z)
    (hle : b₁ ≤ b₂) : MemSignedTwosComp b₂ z := by
  rw [memSignedTwosComp_def] at hz ⊢
  have hpow : ((2 : ℤ) ^ (b₁ - 1)) ≤ (2 : ℤ) ^ (b₂ - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact ⟨le_trans hz.1 hle, by omega, by omega⟩

/-- Sharp bandwidth-to-bitwidth criterion: for `1 ≤ b`, the entire symmetric offset interval
`[-w, w]` fits in signed $b$-bit two's-complement if and only if `w < 2 ^ (b - 1)` (the boundary
`w = 2 ^ (b - 1)` overflows at `+w`). -/
theorem forall_Icc_memSignedTwosComp_iff_lt {b : ℕ} (hb : 1 ≤ b) (w : ℕ) :
    (∀ z : ℤ, -(w : ℤ) ≤ z ∧ z ≤ (w : ℤ) → MemSignedTwosComp b z) ↔ w < 2 ^ (b - 1) := by
  constructor
  · intro h
    have hw := (memSignedTwosComp_def b (w : ℤ)).mp (h (w : ℤ) ⟨by omega, le_rfl⟩)
    exact Int.ofNat_lt.mp (by simpa using hw.2.2 : (w : ℤ) < ((2 ^ (b - 1) : ℕ) : ℤ))
  · intro hw z hz
    rw [memSignedTwosComp_def]
    have hlt : (w : ℤ) < (2 ^ (b - 1) : ℤ) := by exact_mod_cast hw
    exact ⟨hb, by omega, by omega⟩

/-- If `D.patternBandwidth < 2 ^ (b - 1)` (`1 ≤ b`), every stored offset of `D` fits in signed
$b$-bit two's-complement. -/
theorem DACSR.dcolids_memSignedTwosComp_of_patternBandwidth_lt {m n nnz b : ℕ} {R : Type*}
    {D : DACSR m n nnz R} (hb : 1 ≤ b) (hw : D.patternBandwidth < 2 ^ (b - 1)) (i : Fin nnz) :
    MemSignedTwosComp b (D.dcolids i) :=
  (forall_Icc_memSignedTwosComp_iff_lt hb D.patternBandwidth).mpr hw
    (D.dcolids i) (D.dcolids_mem_Icc_patternBandwidth i)

/-- For strict DA-CSR `D`, if `D.toMatrix.rectBandwidth < 2 ^ (b - 1)` (`1 ≤ b`), every stored
offset fits in signed $b$-bit two's-complement (regardless of how large the matrix dimension `n`
is). -/
theorem DACSR.IsStrict.dcolids_memSignedTwosComp_of_rectBandwidth_lt {m n nnz b : ℕ} {R : Type*}
    [AddCommMonoid R] {D : DACSR m n nnz R} (hD : D.IsStrict) (hb : 1 ≤ b)
    (hw : D.toMatrix.rectBandwidth < 2 ^ (b - 1)) (i : Fin nnz) :
    MemSignedTwosComp b (D.dcolids i) := by
  refine D.dcolids_memSignedTwosComp_of_patternBandwidth_lt hb ?_ i
  rwa [hD.patternBandwidth_eq_rectBandwidth]

/-- Specialization of `DACSR.IsStrict.dcolids_memSignedTwosComp_of_rectBandwidth_lt` to signed
16-bit offsets (`int16_t`): `w < 32768` suffices for all offsets to fit in 16 bits. -/
theorem DACSR.IsStrict.dcolids_memSignedTwosComp_sixteen_of_rectBandwidth_lt {m n nnz : ℕ}
    {R : Type*} [AddCommMonoid R] {D : DACSR m n nnz R} (hD : D.IsStrict)
    (hw : D.toMatrix.rectBandwidth < 32768) (i : Fin nnz) :
    MemSignedTwosComp 16 (D.dcolids i) :=
  hD.dcolids_memSignedTwosComp_of_rectBandwidth_lt (by norm_num) (by simpa using hw) i

/-- If `A.rectBandwidth < 2 ^ (b - 1)` (`1 ≤ b`), every stored offset of `toStrictDACSR A` fits in
signed $b$-bit two's-complement. -/
theorem toStrictDACSR_dcolids_memSignedTwosComp_of_rectBandwidth_lt {m n b : ℕ} {R : Type*}
    [AddCommMonoid R] {A : Matrix (Fin m) (Fin n) R} (hb : 1 ≤ b)
    (hw : A.rectBandwidth < 2 ^ (b - 1)) (i : Fin (toStrictDACSR A).nnz) :
    MemSignedTwosComp b ((toStrictDACSR A).dacsr.dcolids i) := by
  refine (toStrictDACSR A).is_strict.dcolids_memSignedTwosComp_of_rectBandwidth_lt hb ?_ i
  simpa only [← StrictDACSR.toMatrix_def, toStrictDACSR_toMatrix] using hw

private lemma exists_toStrictDACSR_slot_of_ne_zero {m n : ℕ} {R : Type*} [AddCommMonoid R]
    {A : Matrix (Fin m) (Fin n) R} {r : Fin m} {c : Fin n} (hrc : A r c ≠ 0) :
    ∃ i : Fin (toStrictDACSR A).nnz, (toStrictDACSR A).dacsr.dcolids i = (c : ℤ) - (r : ℤ) := by
  have hmat : (toStrictDACSR A).dacsr.toMatrix r c ≠ 0 := by
    rwa [← StrictDACSR.toMatrix_def, toStrictDACSR_toMatrix]
  obtain ⟨i, hi, hcol⟩ :
      ∃ i ∈ (toStrictDACSR A).dacsr.rowSlice r, (toStrictDACSR A).dacsr.absColIdx i = c := by
    by_contra hnone; push Not at hnone
    exact hmat ((toStrictDACSR A).dacsr.toMatrix_apply_eq_zero_of_forall_absColIdx_ne hnone)
  refine ⟨i, ?_⟩
  rw [(toStrictDACSR A).dacsr.dcolids_eq_sub_absColIdx i, hcol,
    (toStrictDACSR A).dacsr.rowOfIdx_eq_of_mem_rowSlice hi]

/-- For any symmetric matrix `A : Matrix (Fin n) (Fin n) R` and `1 ≤ b`, every offset of
`toStrictDACSR A` fits in signed $b$-bit two's-complement if and only if
`A.rectBandwidth < 2 ^ (b - 1)`. -/
theorem IsSymm.forall_toStrictDACSR_dcolids_memSignedTwosComp_iff {n b : ℕ} {R : Type*}
    [AddCommMonoid R] {A : Matrix (Fin n) (Fin n) R} (hSymm : A.IsSymm) (hb : 1 ≤ b) :
    (∀ i : Fin (toStrictDACSR A).nnz,
        MemSignedTwosComp b ((toStrictDACSR A).dacsr.dcolids i)) ↔
      A.rectBandwidth < 2 ^ (b - 1) := by
  refine ⟨fun hall ↦ ?_, fun hw i ↦
    toStrictDACSR_dcolids_memSignedTwosComp_of_rectBandwidth_lt hb hw i⟩
  by_cases hA : A = 0
  · subst hA; rw [rectBandwidth_zero]; exact Nat.two_pow_pos (b - 1)
  · obtain ⟨r, c, hrc, hbw⟩ := exists_ne_zero_natAbs_sub_eq_rectBandwidth hA
    obtain ⟨r', c', hne, hpos⟩ :
        ∃ r' c' : Fin n, A r' c' ≠ 0 ∧ ((A.rectBandwidth : ℕ) : ℤ) = (c' : ℤ) - (r' : ℤ) := by
      by_cases hle : (r : ℤ) ≤ (c : ℤ)
      · exact ⟨r, c, hrc, by omega⟩
      · exact ⟨c, r, by rwa [← hSymm.apply c r], by omega⟩
    obtain ⟨i, hd⟩ := exists_toStrictDACSR_slot_of_ne_zero hne
    have hi := (memSignedTwosComp_def b _).mp (hall i)
    exact Int.ofNat_lt.mp (by rw [hpos, ← hd]; simpa using hi.2.2 :
      ((A.rectBandwidth : ℕ) : ℤ) < ((2 ^ (b - 1) : ℕ) : ℤ))

/-- Plain CSR column-index bit-width criterion: for `1 ≤ b`, every column index `c : Fin n` fits in
signed $b$-bit two's-complement if and only if `n ≤ 2 ^ (b - 1)`. -/
theorem forall_fin_memSignedTwosComp_iff_le {n b : ℕ} (hb : 1 ≤ b) :
    (∀ c : Fin n, MemSignedTwosComp b (c : ℤ)) ↔ n ≤ 2 ^ (b - 1) := by
  constructor
  · intro hall
    by_cases hn : n = 0
    · subst hn; exact Nat.zero_le _
    · let c : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) zero_lt_one⟩
      have hc := (memSignedTwosComp_def b (c : ℤ)).mp (hall c)
      have hlt : n - 1 < 2 ^ (b - 1) :=
        Int.ofNat_lt.mp (by simpa [c] using hc.2.2 : ((n - 1 : ℕ) : ℤ) < ((2 ^ (b - 1) : ℕ) : ℤ))
      omega
  · intro hle c
    rw [memSignedTwosComp_def]
    have hc' : (c : ℤ) < (2 ^ (b - 1) : ℤ) := by exact_mod_cast lt_of_lt_of_le c.isLt hle
    have hpow : (0 : ℤ) ≤ (2 ^ (b - 1) : ℤ) := by positivity
    exact ⟨hb, by omega, hc'⟩

/-- If `n < 2 ^ (b - 1)` (`1 ≤ b`), every column index `c : Fin n` fits in signed $b$-bit
two's-complement. -/
theorem fin_memSignedTwosComp_of_lt {n b : ℕ} (hb : 1 ≤ b) (hn : n < 2 ^ (b - 1)) (c : Fin n) :
    MemSignedTwosComp b (c : ℤ) :=
  (forall_fin_memSignedTwosComp_iff_le hb).mpr (le_of_lt hn) c

/-- For any square matrix `A : Matrix (Fin n) (Fin n) R` with full structural rank and `1 ≤ b`,
every stored column index of `A.toStrictCSR` fits in signed $b$-bit two's-complement if and only if
`n ≤ 2 ^ (b - 1)` (full structural rank ensures column `n - 1` is non-empty when `n > 0`). -/
theorem HasFullStructuralRank.forall_toStrictCSR_colids_memSignedTwosComp_iff {n b : ℕ}
    {R : Type*} [AddCommMonoid R] {A : Matrix (Fin n) (Fin n) R}
    (hRank : A.HasFullStructuralRank) (hb : 1 ≤ b) :
    (∀ i : Fin A.toStrictCSR.nnz, MemSignedTwosComp b (A.toStrictCSR.csr.colids i : ℤ)) ↔
      n ≤ 2 ^ (b - 1) := by
  rw [← forall_fin_memSignedTwosComp_iff_le hb]
  refine ⟨fun hall c ↦ ?_, fun hall i ↦ hall (A.toStrictCSR.csr.colids i)⟩
  rw [hasFullStructuralRank_def] at hRank
  obtain ⟨σ, hσ⟩ := hRank
  have hne : A.toStrictCSR.csr.toMatrix (σ.symm c) c ≠ 0 := by
    rw [← StrictCSR.toMatrix_def, toStrictCSR_toMatrix]
    simpa only [Equiv.apply_symm_apply] using hσ (σ.symm c)
  obtain ⟨i, -, hcol⟩ :
      ∃ i ∈ A.toStrictCSR.csr.rowSlice (σ.symm c), A.toStrictCSR.csr.colids i = c := by
    by_contra hnone; push Not at hnone
    exact hne (A.toStrictCSR.csr.toMatrix_apply_eq_zero_of_forall_colids_ne hnone)
  rw [← hcol]; exact hall i

end TwosComplement

/-! ### 3. Comparison with Diagonal (DIA) Storage -/

section DiagonalStorageComparison

variable {R : Type*} [Zero R] {n : ℕ}

/-- Scalar slot capacity allocated by unclipped dense-diagonal DIA storage on a square `n × n`
matrix `A`: each active diagonal `d ∈ A.nonzeroDiagSet` is padded to length `n`. -/
noncomputable def diaScalarSlots (A : Matrix (Fin n) (Fin n) R) : ℕ :=
  A.nonzeroDiagSet.card * n

/-- Definitional unfolding of `diaScalarSlots`. -/
theorem diaScalarSlots_def (A : Matrix (Fin n) (Fin n) R) :
    diaScalarSlots A = A.nonzeroDiagSet.card * n := rfl

@[simp] theorem diaScalarSlots_zero (n : ℕ) :
    diaScalarSlots (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  rw [diaScalarSlots_def, nonzeroDiagSet_zero, Finset.card_empty, zero_mul]

private noncomputable def diagNonzeros (A : Matrix (Fin n) (Fin n) R)
    (d : ℤ) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun p : Fin n × Fin n ↦ (p.2 : ℤ) - (p.1 : ℤ) = d ∧ A p.1 p.2 ≠ 0

private lemma nnz_eq_sum_card_diagNonzeros (A : Matrix (Fin n) (Fin n) R) :
    A.nnz = ∑ d ∈ A.nonzeroDiagSet, (diagNonzeros A d).card := by
  classical
  let supp : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 ≠ 0
  have hsupp_coe : (supp : Set (Fin n × Fin n)) = A.supportPattern := by
    ext ⟨i, j⟩; simp [supp, mem_supportPattern_iff]
  rw [nnz_def, ← hsupp_coe, Set.ncard_coe_finset]
  have hbi : supp = A.nonzeroDiagSet.biUnion (diagNonzeros A) := by
    ext ⟨i, j⟩
    simp only [supp, diagNonzeros, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, mem_nonzeroDiagSet_iff]
    exact ⟨fun hij ↦ ⟨(j : ℤ) - (i : ℤ), ⟨i, j, rfl, hij⟩, rfl, hij⟩, fun ⟨_, _, _, hij⟩ ↦ hij⟩
  rw [hbi, Finset.card_biUnion]
  intro d₁ _ d₂ _ hne
  dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  rintro ⟨i, j⟩ h₁ h₂
  simp only [diagNonzeros, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  exact hne (h₁.1.symm.trans h₂.1)

private lemma card_diagNonzeros_eq_card_image_fst (A : Matrix (Fin n) (Fin n) R) (d : ℤ) :
    (diagNonzeros A d).card = ((diagNonzeros A d).image Prod.fst).card := by
  refine (Finset.card_image_of_injOn ?_).symm
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ (hf : i₁ = i₂)
  subst hf; classical
  simp only [diagNonzeros, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  have hsub₁ : (j₁ : ℤ) - (i₁ : ℤ) = d := h₁.1
  have hsub₂ : (j₂ : ℤ) - (i₁ : ℤ) = d := h₂.1
  exact Prod.ext rfl (Fin.ext (Int.ofNat.inj (by omega : (j₁ : ℤ) = (j₂ : ℤ))))

private lemma card_diagNonzeros_le (A : Matrix (Fin n) (Fin n) R) (d : ℤ) :
    (diagNonzeros A d).card ≤ n := by
  rw [card_diagNonzeros_eq_card_image_fst]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

private lemma card_diagNonzeros_lt_of_ne_zero (A : Matrix (Fin n) (Fin n) R) {d : ℤ} (hd : d ≠ 0)
    (hn : 0 < n) : (diagNonzeros A d).card < n := by
  rw [card_diagNonzeros_eq_card_image_fst]
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hnot : (⟨0, hn⟩ : Fin n) ∉ (diagNonzeros A d).image Prod.fst := by
      classical
      rintro hmem
      rcases Finset.mem_image.mp hmem with ⟨⟨i, j⟩, hij, hi0⟩
      dsimp only at hi0; subst hi0
      simp only [diagNonzeros, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      have hsub : (j : ℤ) - 0 = d := hij.1; omega
    exact (Finset.card_lt_card
      ⟨Finset.subset_univ _, fun hall ↦ hnot (hall (Finset.mem_univ _))⟩).trans_eq
      (Fintype.card_fin n)
  · let rLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    have hnot : rLast ∉ (diagNonzeros A d).image Prod.fst := by
      classical
      rintro hmem
      rcases Finset.mem_image.mp hmem with ⟨⟨i, j⟩, hij, hiL⟩
      dsimp only at hiL; subst hiL
      simp only [diagNonzeros, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      have hj : j.val < n := j.isLt
      have hr : (rLast : ℤ) = (n - 1 : ℤ) := by simp [rLast]; omega
      omega
    exact (Finset.card_lt_card
      ⟨Finset.subset_univ _, fun hall ↦ hnot (hall (Finset.mem_univ _))⟩).trans_eq
      (Fintype.card_fin n)

/-- Strict CSR / DA-CSR scalar count `A.nnz` never exceeds the dense-diagonal DIA scalar slot
count `A.diaScalarSlots`. -/
theorem nnz_le_diaScalarSlots (A : Matrix (Fin n) (Fin n) R) : A.nnz ≤ diaScalarSlots A := by
  have hconst : ∑ _d ∈ A.nonzeroDiagSet, n = A.nonzeroDiagSet.card * n := by simp
  rw [nnz_eq_sum_card_diagNonzeros, diaScalarSlots_def, ← hconst]
  exact Finset.sum_le_sum fun d _ ↦ card_diagNonzeros_le A d

/-- Every square matrix having at least one nonzero off-diagonal entry satisfies the strict scalar
storage inequality `A.nnz < diaScalarSlots A` (every off-diagonal has at most `n - |d| < n`
entries, forcing padding zeros in DIA format). -/
theorem nnz_lt_diaScalarSlots_of_exists_offDiag_ne_zero {A : Matrix (Fin n) (Fin n) R}
    (h : ∃ i j : Fin n, i ≠ j ∧ A i j ≠ 0) : A.nnz < diaScalarSlots A := by
  rcases h with ⟨i, j, hij, hne⟩
  have hd_mem : (j : ℤ) - (i : ℤ) ∈ A.nonzeroDiagSet := sub_mem_nonzeroDiagSet_of_ne_zero hne
  have hd_ne : (j : ℤ) - (i : ℤ) ≠ 0 := fun h0 ↦ hij (Fin.ext (by omega))
  have hconst : ∑ _d ∈ A.nonzeroDiagSet, n = A.nonzeroDiagSet.card * n := by simp
  rw [nnz_eq_sum_card_diagNonzeros, diaScalarSlots_def, ← hconst]
  exact Finset.sum_lt_sum (fun d _ ↦ card_diagNonzeros_le A d)
    ⟨(j : ℤ) - (i : ℤ), hd_mem, card_diagNonzeros_lt_of_ne_zero A hd_ne i.pos⟩

private lemma nonzeroDiagSet_eq_singleton_zero_of_isDiag {A : Matrix (Fin n) (Fin n) R}
    (hdiag : A.IsDiag) {i₀ : Fin n} (hi₀ : A i₀ i₀ ≠ 0) : A.nonzeroDiagSet = {0} := by
  ext d
  rw [mem_nonzeroDiagSet_iff, Finset.mem_singleton]
  refine ⟨?_, fun hd ↦ hd ▸ ⟨i₀, i₀, sub_self _, hi₀⟩⟩
  rintro ⟨a, b, rfl, hab⟩
  have hab_eq : a = b := by_contra fun h ↦ hab (hdiag h)
  subst hab_eq; ring

/-- Exact equality characterization between `A.nnz` and `A.diaScalarSlots`: dense-diagonal DIA
incurs zero scalar padding overhead if and only if either `A = 0` or `A` is a diagonal matrix with
every diagonal entry nonzero. -/
theorem nnz_eq_diaScalarSlots_iff (A : Matrix (Fin n) (Fin n) R) :
    A.nnz = diaScalarSlots A ↔ A = 0 ∨ (A.IsDiag ∧ ∀ i : Fin n, A i i ≠ 0) := by
  constructor
  · intro heq
    by_cases hA : A = 0
    · exact Or.inl hA
    · right
      have hdiag : A.IsDiag := fun i j hij ↦ by_contra fun hne ↦
        (ne_of_lt (nnz_lt_diaScalarSlots_of_exists_offDiag_ne_zero ⟨i, j, hij, hne⟩)) heq
      have hex : ∃ a b : Fin n, A a b ≠ 0 := by
        by_contra hall; push Not at hall; exact hA (Matrix.ext hall)
      rcases hex with ⟨i₀, j₀, hij₀⟩
      have hij_eq : i₀ = j₀ := by_contra fun h ↦ hij₀ (hdiag h)
      subst hij_eq
      have hnd := nonzeroDiagSet_eq_singleton_zero_of_isDiag hdiag hij₀
      refine ⟨hdiag, fun i ↦ ?_⟩
      have hsum : A.nnz = (diagNonzeros A 0).card := by
        rw [nnz_eq_sum_card_diagNonzeros, hnd, Finset.sum_singleton]
      have hcard : ((diagNonzeros A 0).image Prod.fst).card = n := by
        rw [← card_diagNonzeros_eq_card_image_fst, ← hsum, heq, diaScalarSlots_def, hnd,
          Finset.card_singleton, one_mul]
      have himg : (diagNonzeros A 0).image Prod.fst = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [hcard, Finset.card_univ, Fintype.card_fin])
      have hi_mem : i ∈ (diagNonzeros A 0).image Prod.fst := by rw [himg]; exact Finset.mem_univ i
      classical
      rcases Finset.mem_image.mp hi_mem with ⟨⟨a, b⟩, hab, ha⟩
      dsimp only at ha
      simp only [diagNonzeros, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      have hsub : (b : ℤ) - (a : ℤ) = 0 := hab.1
      have hab_eq : a = b := Fin.ext (Int.ofNat.inj (by omega : (a : ℤ) = (b : ℤ)))
      have hab2 : A a b ≠ 0 := hab.2
      rwa [← hab_eq, ha] at hab2
  · rintro (rfl | ⟨hdiag, hne⟩)
    · rw [nnz_zero, diaScalarSlots_zero]
    · by_cases hn : n = 0
      · subst hn; rw [Subsingleton.elim A 0, nnz_zero, diaScalarSlots_zero]
      · have hnd := nonzeroDiagSet_eq_singleton_zero_of_isDiag hdiag
          (hne ⟨0, Nat.pos_of_ne_zero hn⟩)
        rw [nnz_eq_sum_card_diagNonzeros, hnd, Finset.sum_singleton, diaScalarSlots_def, hnd,
          Finset.card_singleton, one_mul, card_diagNonzeros_eq_card_image_fst]
        have himg : (diagNonzeros A 0).image Prod.fst = Finset.univ := by
          ext i; simp only [Finset.mem_univ, iff_true]; classical
          exact Finset.mem_image.mpr ⟨(i, i),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_self _, hne i⟩, rfl⟩
        rw [himg, Finset.card_univ, Fintype.card_fin]

end DiagonalStorageComparison

/-! ### 4. Source Discrepancy Disproofs -/

section SourceErrata

/-- The strict bound `rowptr r < nnz` for all `r : Fin (m + 1)` fails universally on every CSR
representation at `r = Fin.last m` because `rowptr (Fin.last m) = nnz`. -/
theorem CSR.erratum_not_forall_rowptr_lt_nnz {m n nnz : ℕ} {R : Type*} (C : CSR m n nnz R) :
    ¬ (∀ r : Fin (m + 1), C.rowptr r < nnz) := fun hall ↦ by
  have h := hall (Fin.last m); rw [C.rowptr_last] at h; exact lt_irrefl nnz h

/-- The strict bound `rowptr r < nnz` for all `r : Fin (m + 1)` fails universally on every DA-CSR
representation at `r = Fin.last m` because `rowptr (Fin.last m) = nnz`. -/
theorem DACSR.erratum_not_forall_rowptr_lt_nnz {m n nnz : ℕ} {R : Type*} (D : DACSR m n nnz R) :
    ¬ (∀ r : Fin (m + 1), D.rowptr r < nnz) := fun hall ↦ by
  have h := hall (Fin.last m); rw [D.rowptr_last] at h; exact lt_irrefl nnz h

/-- Even restricting `r` to row indices `r.castSucc` (`r : Fin 2`), there exists a strict,
row-sorted `2 × 2` CSR matrix with `nnz = 1` (nonzero at `(0, 0)` and empty row `1`, so
`rowptr = (0, 1, 1)`) where `rowptr (1 : Fin 2).castSucc = 1 = nnz`. -/
theorem CSR.erratum_exists_strict_csr_rowptr_castSucc_eq_nnz :
    ∃ C : CSR 2 2 1 ℤ,
      C.IsStrict ∧ C.IsRowSorted ∧ ¬ (∀ r : Fin 2, C.rowptr r.castSucc < 1) := by
  let C : CSR 2 2 1 ℤ :=
    { rowptr := ![0, 1, 1]
      colids := ![0]
      values := ![1]
      rowptr_zero := rfl
      rowptr_last := rfl
      rowptr_mono := fun a b hab ↦ by revert a b hab; decide
      colids_nodup_per_row := fun r i j hi₁ hi₂ hj₁ hj₂ hc ↦ by
        revert r i j hi₁ hi₂ hj₁ hj₂ hc; decide }
  refine ⟨C, ?_, ?_, fun hall ↦ absurd (hall 1) (by decide)⟩
  · rw [Matrix.CSR.isStrict_def]; intro i; fin_cases i; decide
  · rw [Matrix.CSR.isRowSorted_def]; intro r i j hi₁ hij hj₂; revert r i j hi₁ hij hj₂; decide

/-- When a row-sorted pattern DA-CSR representation stores an explicit off-diagonal zero
(`diag(1, 0)` with pattern entries at `(0, 0)` and `(0, 1)`), the numerical matrix bandwidth
`w = max { |c - r| : a_{rc} ≠ 0 }` equals `0`, whereas `dcolids 1 = 1 ∉ [-0, 0]`, showing that
`DACSR.IsStrict` is essential for `[-w, w]` containment. -/
theorem DACSR.erratum_exists_pattern_offset_not_mem_Icc_rectBandwidth :
    ∃ D : DACSR 2 2 2 ℤ,
      D.IsRowSorted ∧
      ¬ (∀ i : Fin 2,
          -(D.toMatrix.rectBandwidth : ℤ) ≤ D.dcolids i ∧
            D.dcolids i ≤ (D.toMatrix.rectBandwidth : ℤ)) := by
  let D : DACSR 2 2 2 ℤ :=
    { rowptr := ![0, 2, 2]
      dcolids := ![0, 1]
      values := ![1, 0]
      rowptr_zero := rfl
      rowptr_last := rfl
      rowptr_mono := fun a b hab ↦ by revert a b hab; decide
      dcolids_bounds := fun r i hi₁ hi₂ ↦ by revert r i hi₁ hi₂; decide
      dcolids_nodup_per_row := fun r i j hi₁ hi₂ hj₁ hj₂ hd ↦ by
        revert r i j hi₁ hi₂ hj₁ hj₂ hd; decide }
  have hsorted : D.IsRowSorted := by
    rw [DACSR.isRowSorted_def]; intro r i j hi₁ hij hj₂; revert r i j hi₁ hij hj₂; decide
  have hmat : D.toMatrix = diagonal ![1, 0] := by
    ext r c; rw [DACSR.toMatrix_apply]
    have h0 : D.absColIdx 0 = 0 := by
      have h : (D.absColIdx 0 : ℤ) = 0 := by
        rw [D.coe_absColIdx 0, (D.rowOfIdx_eq_iff 0 0).mpr (by decide)]; rfl
      exact Fin.ext (Int.ofNat.inj h)
    have h1 : D.absColIdx 1 = 1 := by
      have h : (D.absColIdx 1 : ℤ) = 1 := by
        rw [D.coe_absColIdx 1, (D.rowOfIdx_eq_iff 1 0).mpr (by decide)]; rfl
      exact Fin.ext (Int.ofNat.inj h)
    fin_cases r <;> fin_cases c <;>
      simp [DACSR.rowSlice_def, Finset.sum_filter, Fin.sum_univ_two, h0, h1, D]
  refine ⟨D, hsorted, fun hall ↦ ?_⟩
  have h1 := hall 1
  rw [hmat, rectBandwidth_diagonal] at h1
  exact absurd h1.2 (by decide)

end SourceErrata

/-! ### 5. Examples, Permutation Bandwidth Reduction, and SuiteSparse Thresholds -/

section ExamplesAndPermutationReduction

/-- The `4 × 4` banded sparse matrix with `nnz = 5`, `rowptr = (0, 1, 2, 4, 5)`, and CSR
`colids = (0, 2, 1, 3, 3)` has rectangular bandwidth `w = 1`, transforms to DA-CSR
`dcolids = (0, 1, -1, 1, 0)`, and its index arrays surjectively cover the full CSR range `[0, 3]`
(`Finset.univ : Finset (Fin 4)`) and the full DA-CSR range `[-1, 1]`. -/
theorem exists_example_one_rainbow_dacsr :
    ∃ C : CSR 4 4 5 ℤ,
      C.IsStrict ∧
      C.IsRowSorted ∧
      C.rowptr = ![0, 1, 2, 4, 5] ∧
      C.colids = ![0, 2, 1, 3, 3] ∧
      (CSR.toDACSR C).dcolids = ![0, 1, -1, 1, 0] ∧
      C.toMatrix.rectBandwidth = 1 ∧
      Finset.univ.image C.colids = Finset.univ ∧
      Finset.univ.image (CSR.toDACSR C).dcolids = Finset.Icc (-1) 1 := by
  let C : CSR 4 4 5 ℤ :=
    { rowptr := ![0, 1, 2, 4, 5]
      colids := ![0, 2, 1, 3, 3]
      values := ![1, 1, 1, 1, 1]
      rowptr_zero := rfl
      rowptr_last := rfl
      rowptr_mono := fun a b hab ↦ by revert a b hab; decide
      colids_nodup_per_row := fun r i j hi₁ hi₂ hj₁ hj₂ hc ↦ by
        revert r i j hi₁ hi₂ hj₁ hj₂ hc; decide }
  have hstrict : C.IsStrict := by rw [Matrix.CSR.isStrict_def]; intro i; fin_cases i <;> decide
  have hsorted : C.IsRowSorted := by
    rw [Matrix.CSR.isRowSorted_def]; intro r i j hi₁ hij hj₂; revert r i j hi₁ hij hj₂; decide
  have hr0 : C.rowOfIdx 0 = 0 := (C.rowOfIdx_eq_iff 0 0).mpr (by decide)
  have hr1 : C.rowOfIdx 1 = 1 := (C.rowOfIdx_eq_iff 1 1).mpr (by decide)
  have hr2 : C.rowOfIdx 2 = 2 := (C.rowOfIdx_eq_iff 2 2).mpr (by decide)
  have hr3 : C.rowOfIdx 3 = 2 := (C.rowOfIdx_eq_iff 3 2).mpr (by decide)
  have hr4 : C.rowOfIdx 4 = 3 := (C.rowOfIdx_eq_iff 4 3).mpr (by decide)
  have hdcol : (CSR.toDACSR C).dcolids = ![0, 1, -1, 1, 0] := by
    ext i; rw [CSR.toDACSR_dcolids]; fin_cases i <;> simp [hr0, hr1, hr2, hr3, hr4, C]
  have hbw : C.toMatrix.rectBandwidth = 1 := by
    have hstrictD : (CSR.toDACSR C).IsStrict := (CSR.isStrict_toDACSR_iff C).mpr hstrict
    rw [← CSR.toMatrix_toDACSR, ← hstrictD.patternBandwidth_eq_rectBandwidth,
      DACSR.patternBandwidth_def, hdcol]
    decide
  exact ⟨C, hstrict, hsorted, rfl, rfl, hdcol, hbw, by decide, by rw [hdcol]; decide⟩

/-- Symmetric permutation bandwidth reduction: for any `n × n` matrix `A` over an arbitrary
semiring `R` and any symmetric permutation `σ`, if the reordered matrix `A' = A.submatrix σ σ` has
rectangular bandwidth `w(A') < 2 ^ (b - 1)` (`1 ≤ b`), then `A'` preserves `nnz`, preserves
`HasFullStructuralRank`, is algebraically equivalent to `A` on all linear systems `A *ᵥ x = rhs`,
and stores every offset of `toStrictDACSR A'` in signed $b$-bit two's-complement. -/
theorem perm_preserves_nnz_structuralRank_and_reduces_dacsr_bitwidth
    {R : Type*} [Semiring R] {n b : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (σ : Equiv.Perm (Fin n)) (hb : 1 ≤ b)
    (hbw : (A.submatrix σ σ).rectBandwidth < 2 ^ (b - 1)) :
    (A.submatrix σ σ).nnz = A.nnz ∧
    ((A.submatrix σ σ).HasFullStructuralRank ↔ A.HasFullStructuralRank) ∧
    (∀ x rhs : Fin n → R,
      (A.submatrix σ σ) *ᵥ (x ∘ σ) = rhs ∘ σ ↔ A *ᵥ x = rhs) ∧
    (∀ i : Fin (toStrictDACSR (A.submatrix σ σ)).nnz,
      MemSignedTwosComp b ((toStrictDACSR (A.submatrix σ σ)).dacsr.dcolids i)) :=
  ⟨nnz_submatrix_equiv A σ σ,
    hasFullStructuralRank_submatrix_perm_iff A σ σ,
    fun x rhs ↦ submatrix_perm_mulVec_eq_iff A σ x rhs,
    toStrictDACSR_dcolids_memSignedTwosComp_of_rectBandwidth_lt hb hbw⟩

/-- Finite-scale non-vacuous witness (`Fin 4`, signed 2-bit offsets): there exists a symmetric
`4 × 4` integer matrix `A` with full structural rank and a permutation `σ` such that:
1. Plain CSR column indices exceed signed 2-bit two's-complement both before and after `σ`,
2. Unpermuted `toStrictDACSR A` (`w(A) = 3 ≥ 2`) overflows signed 2-bit two's-complement, and
3. Reordered `toStrictDACSR (A.submatrix σ σ)` (`w(A') = 1 < 2`) fits every offset in signed 2-bit
   two's-complement. -/
theorem exists_large_bw_perm_fits_signed_bits :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (σ : Equiv.Perm (Fin 4)),
      A.IsSymm ∧
      A.HasFullStructuralRank ∧
      A.rectBandwidth = 3 ∧
      (A.submatrix σ σ).rectBandwidth = 1 ∧
      ¬ (∀ i : Fin A.toStrictCSR.nnz,
          MemSignedTwosComp 2 (A.toStrictCSR.csr.colids i : ℤ)) ∧
      ¬ (∀ i : Fin (A.submatrix σ σ).toStrictCSR.nnz,
          MemSignedTwosComp 2 ((A.submatrix σ σ).toStrictCSR.csr.colids i : ℤ)) ∧
      ¬ (∀ i : Fin (toStrictDACSR A).nnz,
          MemSignedTwosComp 2 ((toStrictDACSR A).dacsr.dcolids i)) ∧
      (∀ i : Fin (toStrictDACSR (A.submatrix σ σ)).nnz,
          MemSignedTwosComp 2 ((toStrictDACSR (A.submatrix σ σ)).dacsr.dcolids i)) := by
  let A : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of fun i j ↦ if i = j ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 1 else 0
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  have hsymm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hrank : A.HasFullStructuralRank := by
    rw [hasFullStructuralRank_def]; exact ⟨1, fun i ↦ by fin_cases i <;> decide⟩
  have hrank' : (A.submatrix σ σ).HasFullStructuralRank :=
    (hasFullStructuralRank_submatrix_perm_iff A σ σ).mpr hrank
  have hbwA : A.rectBandwidth = 3 := by
    refine le_antisymm (le_trans (rectBandwidth_le_max_pred A) (by decide)) ?_
    simpa using natAbs_sub_le_rectBandwidth_of_ne_zero (by decide : A 0 3 ≠ 0)
  have hbwA' : (A.submatrix σ σ).rectBandwidth = 1 := by
    refine le_antisymm ?_ ?_
    · rw [← hasRectBandwidth_iff_rectBandwidth_le, hasRectBandwidth_def]
      intro r c hrc
      simp only [A, σ, submatrix_apply, Matrix.of_apply, Equiv.swap_apply_def]
      revert r c hrc; decide
    · simpa using natAbs_sub_le_rectBandwidth_of_ne_zero (by decide : (A.submatrix σ σ) 2 3 ≠ 0)
  refine ⟨A, σ, hsymm, hrank, hbwA, hbwA', ?_, ?_, ?_, ?_⟩
  · rw [HasFullStructuralRank.forall_toStrictCSR_colids_memSignedTwosComp_iff hrank (by norm_num)]
    norm_num
  · rw [HasFullStructuralRank.forall_toStrictCSR_colids_memSignedTwosComp_iff hrank' (by norm_num)]
    norm_num
  · rw [IsSymm.forall_toStrictDACSR_dcolids_memSignedTwosComp_iff hsymm (by norm_num), hbwA]
    norm_num
  · exact toStrictDACSR_dcolids_memSignedTwosComp_of_rectBandwidth_lt (by norm_num)
      (by rw [hbwA']; norm_num)

/-- Signed 16-bit vs 32-bit two's-complement thresholds for `GHS_posdef/ldoor` and
`Janna/Bump_2911`:
- `ldoor` (`n = 952203`, `w = 686979`, RCM `w' = 9120`, SuiteSparse `9134`): both `Fin 952203`
  column indices and unpermuted `[-686979, 686979]` offsets overflow signed 16-bit and fit signed
  32-bit, whereas RCM-reordered `[-9120, 9120]` and `[-9134, 9134]` fit signed 16-bit and lie
  strictly below `1%` of `952203`.
- `Bump_2911` (`n = 2911419`, `w = 31343`): `Fin 2911419` column indices overflow signed 16-bit and
  fit signed 32-bit, whereas `[-31343, 31343]` fits signed 16-bit directly without reordering. -/
theorem ldoor_and_bump_bitwidth_thresholds :
    ¬ (∀ c : Fin 952203, MemSignedTwosComp 16 (c : ℤ)) ∧
    (∀ c : Fin 952203, MemSignedTwosComp 32 (c : ℤ)) ∧
    ¬ (∀ z : ℤ, -686979 ≤ z ∧ z ≤ 686979 → MemSignedTwosComp 16 z) ∧
    (∀ z : ℤ, -686979 ≤ z ∧ z ≤ 686979 → MemSignedTwosComp 32 z) ∧
    (∀ z : ℤ, -9120 ≤ z ∧ z ≤ 9120 → MemSignedTwosComp 16 z) ∧
    (∀ z : ℤ, -9134 ≤ z ∧ z ≤ 9134 → MemSignedTwosComp 16 z) ∧
    9120 * 100 < 952203 ∧ 9134 * 100 < 952203 ∧
    ¬ (∀ c : Fin 2911419, MemSignedTwosComp 16 (c : ℤ)) ∧
    (∀ c : Fin 2911419, MemSignedTwosComp 32 (c : ℤ)) ∧
    (∀ z : ℤ, -31343 ≤ z ∧ z ≤ 31343 → MemSignedTwosComp 16 z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [forall_fin_memSignedTwosComp_iff_le (by norm_num)]; norm_num
  · rw [forall_fin_memSignedTwosComp_iff_le (by norm_num)]; norm_num
  · simpa using (forall_Icc_memSignedTwosComp_iff_lt (b := 16) (by norm_num) 686979).not.mpr
      (by norm_num)
  · simpa using (forall_Icc_memSignedTwosComp_iff_lt (b := 32) (by norm_num) 686979).mpr
      (by norm_num)
  · simpa using (forall_Icc_memSignedTwosComp_iff_lt (b := 16) (by norm_num) 9120).mpr
      (by norm_num)
  · simpa using (forall_Icc_memSignedTwosComp_iff_lt (b := 16) (by norm_num) 9134).mpr
      (by norm_num)
  · rw [forall_fin_memSignedTwosComp_iff_le (by norm_num)]; norm_num
  · rw [forall_fin_memSignedTwosComp_iff_le (by norm_num)]; norm_num
  · simpa using (forall_Icc_memSignedTwosComp_iff_lt (b := 16) (by norm_num) 31343).mpr
      (by norm_num)

/-- SuiteSparse selection ratios among `1367` full-structural-rank square matrices fitting signed
32-bit CSR:
- `993 / 1367` (`72.6%`, to nearest `0.1%`) have dimension `< 2 ^ 15 = 32768`,
- `1302 / 1367` (`95.2%`, strictly exceeding `95%`) admit a bandwidth-reducing permutation with
  `w < 2 ^ 15` (`MemSignedTwosComp 16`), and
- `1300 / 1367` (`95.1%`, also `> 95%`) achieve `w < 2 ^ 15` under RCM reordering
  (`1302 - 2 = 1300`). -/
theorem suitesparse_selection_ratios :
    |(993 : ℚ) / 1367 - 726 / 1000| < 1 / 2000 ∧
    |(1302 : ℚ) / 1367 - 952 / 1000| < 1 / 2000 ∧
    |(1300 : ℚ) / 1367 - 951 / 1000| < 1 / 2000 ∧
    (95 : ℚ) / 100 < 1300 / 1367 ∧
    (1300 : ℚ) / 1367 < 1302 / 1367 := by
  norm_num

end ExamplesAndPermutationReduction

end Papers.arxiv_2307_06305
