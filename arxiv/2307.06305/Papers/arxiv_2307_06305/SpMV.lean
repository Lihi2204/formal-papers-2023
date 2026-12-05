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

public import Papers.arxiv_2307_06305.Storage
public import Papers.arxiv_2307_06305.Traffic

/-!
# Diagonally-Addressed CSR Sparse Matrix-Vector Multiplication, Shifted-Pointer Safety, and Speedup

Formalization of the algebraic, memory-safety, traffic-parity, errata, and end-to-end Roofline
performance theory for Diagonally-Addressed Compressed Sparse Row (DA-CSR) Sparse Matrix-Vector
Multiplication (SpMV) from Jens Saak and Jonas Schulze, *Diagonally-Addressed Matrix Nicknack: How
to improve SpMV performance* (`arXiv:2307.06305`, `DAMN-SpMV/body.tex` and `snippets/dacsr_spmv.c`):

1. **Algebraic DA-CSR Matrix-Vector Product & Scaled SpMV over Arbitrary Semirings**:
   `DACSR.mulVec`, `DACSR.spmv`, `StrictDACSR.mulVec`, and `StrictDACSR.spmv` over `[Semiring R]`,
   bridges to `CSR` and `Matrix.mulVec`, and a `2 × 2` non-commutative ring witness
   (`exists_noncomm_dacsr_spmv_witness`).
2. **Shifted-Pointer View (`xshift`), Pointer Associativity, Operation Counts, and Tall-Matrix
   Memory Safety**: bounds-checked `derefVec`, `shiftPtr`, `xshiftPtr`, `xshiftDeref`, `xshift[0]`
   validity (`m ≤ n`) vs tall-matrix out-of-bounds (`n < m`), inner-loop safety on every `DACSR`
   row slice, `Option`-propagating `DACSR.rowAccumShifted` / `DACSR.spmvShifted`, address-addition
   reduction (`m < nnz`), and a `5 × 3` tall witness (`exists_tall_dacsr_spmvShifted_witness`).
3. **DA-CSR Byte Traffic, Iso-Type Parity, DIA & `ldoor` Bounds, and Section 3 / Remark 5 Errata**:
   `DACSR` and `StrictDACSR` traffic/work APIs, work equality `W_candidate = W_baseline`, iso-type
   Roofline parity (`CSR.iso_type_dacsr_roofline_parity`), `card_nonzeroDiagSet_le_nnz`,
   `ldoor_avg_nnz_and_relative_bandwidth`, and Errata 3a–3b
   (`erratum_dim_two_pow_fifteen_csr_fits_int16`,
   `HasFullStructuralRank.forall_colids_and_dim_memSignedTwosComp_iff`,
   `erratum_remark_five_933_vs_993`).
4. **End-to-End DA-CSR Bandwidth-to-Roofline Speedup Theorem & `40,000 × 40,000` Real Witness**:
   `dacsr_spmv_roofline_speedup_of_perm_bandwidth_lt` and symbolic joint non-vacuity on the
   `40,000 × 40,000` real tridiagonal matrix (`exists_real_banded_40000_dacsr_roofline_witness`).

## Main declarations

- **Algebraic SpMV**: `DACSR.mulVec`, `DACSR.mulVec_def`, `DACSR.mulVec_apply`,
  `DACSR.mulVec_eq_toCSR_mulVec`, `DACSR.mulVec_eq_toMatrix_mulVec`, `CSR.mulVec_toDACSR`,
  `DACSR.spmv`, `DACSR.spmv_def`, `DACSR.spmv_apply`, `DACSR.spmv_eq_toCSR_spmv`,
  `CSR.spmv_toDACSR`, `DACSR.spmv_eq`, `StrictDACSR.mulVec`, `StrictDACSR.mulVec_def`,
  `StrictDACSR.mulVec_apply`, `StrictDACSR.mulVec_eq_toMatrix_mulVec`, `toStrictDACSR_mulVec`,
  `StrictDACSR.spmv`, `StrictDACSR.spmv_def`, `StrictDACSR.spmv_apply`, `StrictDACSR.spmv_eq`,
  `toStrictDACSR_spmv`, `exists_noncomm_dacsr_spmv_witness`.
- **Shifted-pointer kernel & tall-matrix safety**: `derefVec`, `derefVec_def`, `derefVec_coe_fin`,
  `derefVec_isSome_iff`, `derefVec_eq_none_iff`, `shiftPtr`, `shiftPtr_def`, `shiftPtr_assoc`,
  `xshiftPtr`, `xshiftPtr_def`, `xshiftPtr_eq_coe`, `xshiftDeref`, `xshiftDeref_def`,
  `xshiftDeref_eq_derefVec_add`, `forall_xshiftDeref_zero_isSome_iff`,
  `xshiftDeref_zero_eq_none_of_le`, `exists_xshiftDeref_zero_eq_none_of_lt`,
  `DACSR.xshiftDeref_dcolids_of_mem_rowSlice`, `DACSR.rowAccumShifted`, `DACSR.rowAccumShifted_def`,
  `DACSR.rowAccumShifted_eq_some_mulVec`, `DACSR.rowAccumShifted_eq_some`, `DACSR.spmvShifted`,
  `DACSR.spmvShifted_def`, `DACSR.spmvShifted_eq_some_spmv`, `DACSR.spmvShifted_apply_eq_some`,
  `DACSR.spmvShifted_eq`, `DACSR.naiveIndexAdditions`, `DACSR.naiveIndexAdditions_def`,
  `DACSR.naiveIndexAdditions_eq`, `DACSR.shiftedPtrAdditions`, `DACSR.shiftedPtrAdditions_def`,
  `DACSR.shiftedPtrAdditions_eq`, `DACSR.shiftedPtrAdditions_lt_naiveIndexAdditions_iff`,
  `exists_tall_dacsr_spmvShifted_witness`.
- **Traffic, iso-type parity, DIA / `ldoor`, errata, & Roofline speedup**: `DACSR.byteTraffic`,
  `DACSR.byteTraffic_def`, `DACSR.byteTraffic_eq_matrixTraffic`, `DACSR.spmvWork`,
  `DACSR.spmvWork_def`, `DACSR.spmvWork_eq`, `DACSR.spmvTotalTraffic`, `DACSR.spmvTotalTraffic_def`,
  `DACSR.spmvTotalTraffic_eq`, `DACSR.spmvTotalTrafficRW`, `DACSR.spmvTotalTrafficRW_def`,
  `DACSR.spmvTotalTrafficRW_eq`, `StrictDACSR.nnz_toMatrix`, `StrictDACSR.byteTraffic`,
  `StrictDACSR.byteTraffic_def`, `StrictDACSR.byteTraffic_eq_matrixTraffic`, `StrictDACSR.spmvWork`,
  `StrictDACSR.spmvWork_def`, `StrictDACSR.spmvWork_eq`, `StrictDACSR.spmvTotalTraffic`,
  `StrictDACSR.spmvTotalTraffic_def`, `StrictDACSR.spmvTotalTraffic_eq`,
  `StrictDACSR.spmvTotalTrafficRW`, `StrictDACSR.spmvTotalTrafficRW_def`,
  `StrictDACSR.spmvTotalTrafficRW_eq`, `toStrictDACSR_byteTraffic`,
  `toStrictDACSR_spmvTotalTraffic`, `toStrictDACSR_spmvTotalTrafficRW`, `CSR.spmvWork_toDACSR`,
  `StrictCSR.spmvWork_toStrictDACSR`, `toStrictDACSR_spmvWork_eq_toStrictCSR`,
  `CSR.byteTraffic_toDACSR`, `CSR.spmvTotalTraffic_toDACSR`, `CSR.spmvTotalTrafficRW_toDACSR`,
  `CSR.iso_type_dacsr_roofline_parity`, `card_nonzeroDiagSet_le_nnz`,
  `ldoor_avg_nnz_and_relative_bandwidth`, `erratum_dim_two_pow_fifteen_csr_fits_int16`,
  `HasFullStructuralRank.forall_colids_and_dim_memSignedTwosComp_iff`,
  `erratum_remark_five_933_vs_993`, `HasFullStructuralRank.le_nnz`, `HasFullStructuralRank.nnz_pos`,
  `dacsr_spmv_roofline_speedup_of_perm_bandwidth_lt`,
  `exists_real_banded_40000_dacsr_roofline_witness`.

## Source correspondence

- `DAMN-SpMV/body.tex` and `snippets/dacsr_spmv.c`:
  - Section 1 (`body.tex:55–59`, DIA vs DA-CSR index counts): `Matrix.card_nonzeroDiagSet_le_nnz`.
  - Section 2, Example 2 (`\label{fig:spy:ldoor}`, `body.tex:189–206`):
    `Matrix.ldoor_avg_nnz_and_relative_bandwidth`.
  - Section 4 (`\label{sec:spmv}`, `body.tex:314–346`, SpMV, equal work, and DA-CSR traffic):
    `Matrix.DACSR.mulVec`, `Matrix.DACSR.spmv`, `Matrix.StrictDACSR.spmv`,
    `Matrix.DACSR.byteTraffic`, `Matrix.DACSR.spmvWork`, `Matrix.DACSR.spmvTotalTraffic`,
    `Matrix.DACSR.spmvTotalTrafficRW`, `Matrix.CSR.spmvWork_toDACSR`,
    `Matrix.toStrictDACSR_spmvWork_eq_toStrictCSR`.
  - Section 4.1 & Listing 2 (`\label{snippet:spmv}`, `snippets/dacsr_spmv.c`, `body.tex:349–368,
    390`): `Matrix.derefVec`, `Matrix.shiftPtr`, `Matrix.shiftPtr_assoc`, `Matrix.xshiftPtr`,
    `Matrix.xshiftDeref`, `Matrix.xshiftDeref_eq_derefVec_add`, `Matrix.DACSR.rowAccumShifted`,
    `Matrix.DACSR.spmvShifted`, `Matrix.DACSR.spmvShifted_eq`, `Matrix.DACSR.naiveIndexAdditions`,
    `Matrix.DACSR.shiftedPtrAdditions`,
    `Matrix.DACSR.shiftedPtrAdditions_lt_naiveIndexAdditions_iff`.
  - Section 4.1, Remark 4 (`body.tex:369–377`, tall non-square `nrows > ncols` memory safety):
    `Matrix.forall_xshiftDeref_zero_isSome_iff`, `Matrix.xshiftDeref_zero_eq_none_of_le`,
    `Matrix.exists_xshiftDeref_zero_eq_none_of_lt`,
    `Matrix.DACSR.xshiftDeref_dcolids_of_mem_rowSlice`,
    `Matrix.exists_tall_dacsr_spmvShifted_witness`.
  - Section 4.2, Remark 5 & Section 5 (`\label{sec:conclusion}`, `body.tex:499–502, 519–530`):
    `Matrix.CSR.iso_type_dacsr_roofline_parity`,
    `Matrix.dacsr_spmv_roofline_speedup_of_perm_bandwidth_lt`,
    `Matrix.exists_real_banded_40000_dacsr_roofline_witness`.

-/

@[expose] public section

namespace Papers.arxiv_2307_06305

open Matrix

/-! ### 1. Algebraic DA-CSR Matrix-Vector Product and Scaled SpMV over Arbitrary Semirings -/

namespace DACSR

section AlgebraicSpMV

variable {m n nnz : ℕ} {R : Type*} [Semiring R]

/-- Sparse matrix-vector product `(D.mulVec x) r = ∑ i ∈ D.rowSlice r, D.values i * x (absColIdx i)`
for a DA-CSR representation over any (not necessarily commutative) semiring `R`. -/
def mulVec (D : DACSR m n nnz R) (x : Fin n → R) : Fin m → R :=
  fun r ↦ ∑ i ∈ D.rowSlice r, D.values i * x (D.absColIdx i)

theorem mulVec_def (D : DACSR m n nnz R) (x : Fin n → R) :
    D.mulVec x = fun r ↦ ∑ i ∈ D.rowSlice r, D.values i * x (D.absColIdx i) := rfl

theorem mulVec_apply (D : DACSR m n nnz R) (x : Fin n → R) (r : Fin m) :
    D.mulVec x r = ∑ i ∈ D.rowSlice r, D.values i * x (D.absColIdx i) := rfl

/-- `DACSR.mulVec` agrees identically with `D.toCSR.mulVec` over any semiring. -/
theorem mulVec_eq_toCSR_mulVec (D : DACSR m n nnz R) (x : Fin n → R) :
    D.mulVec x = D.toCSR.mulVec x := by
  ext r
  rw [mulVec_apply, Matrix.CSR.mulVec_apply, D.rowSlice_toCSR, D.toCSR_values, D.toCSR_colids]

@[simp] theorem mulVec_eq_toMatrix_mulVec (D : DACSR m n nnz R) (x : Fin n → R) :
    D.mulVec x = D.toMatrix *ᵥ x := by
  rw [mulVec_eq_toCSR_mulVec, Matrix.CSR.mulVec_eq_toMatrix_mulVec, D.toMatrix_toCSR]

/-- Scaled sparse matrix-vector accumulation `α * (D * x) + β * y` over any semiring `R`. -/
def spmv (D : DACSR m n nnz R) (α : R) (x : Fin n → R) (β : R) (y : Fin m → R) : Fin m → R :=
  fun r ↦ α * D.mulVec x r + β * y r

theorem spmv_def (D : DACSR m n nnz R) (α : R) (x : Fin n → R) (β : R) (y : Fin m → R) :
    D.spmv α x β y = fun r ↦ α * D.mulVec x r + β * y r := rfl

theorem spmv_apply (D : DACSR m n nnz R) (α : R) (x : Fin n → R) (β : R) (y : Fin m → R)
    (r : Fin m) : D.spmv α x β y r = α * D.mulVec x r + β * y r := rfl

/-- `DACSR.spmv` agrees identically with `D.toCSR.spmv` over any semiring. -/
theorem spmv_eq_toCSR_spmv (D : DACSR m n nnz R) (α : R) (x : Fin n → R) (β : R) (y : Fin m → R) :
    D.spmv α x β y = D.toCSR.spmv α x β y := by
  ext r; rw [spmv_apply, Matrix.CSR.spmv_apply, mulVec_eq_toCSR_mulVec]

@[simp] theorem spmv_eq (D : DACSR m n nnz R) (α : R) (x : Fin n → R) (β : R) (y : Fin m → R) :
    D.spmv α x β y = α • (D.toMatrix *ᵥ x) + β • y := by
  rw [spmv_eq_toCSR_spmv, Matrix.CSR.spmv_eq, D.toMatrix_toCSR]

end AlgebraicSpMV

end DACSR

section AlgebraicBridgesAndNoncomm

variable {m n nnz : ℕ} {R : Type*} [Semiring R]

/-- Converting `C : CSR m n nnz R` to DA-CSR preserves `mulVec` over any semiring. -/
theorem CSR.mulVec_toDACSR (C : CSR m n nnz R) (x : Fin n → R) :
    (CSR.toDACSR C).mulVec x = C.mulVec x := by
  rw [DACSR.mulVec_eq_toCSR_mulVec, CSR.toDACSR_toCSR]

/-- Converting `C : CSR m n nnz R` to DA-CSR preserves `spmv` over any semiring. -/
theorem CSR.spmv_toDACSR (C : CSR m n nnz R) (α : R) (x : Fin n → R) (β : R) (y : Fin m → R) :
    (CSR.toDACSR C).spmv α x β y = C.spmv α x β y := by
  rw [DACSR.spmv_eq_toCSR_spmv, CSR.toDACSR_toCSR]

/-- Sparse matrix-vector product of a canonical strict DA-CSR representation over any semiring. -/
def StrictDACSR.mulVec (S : StrictDACSR m n R) (x : Fin n → R) : Fin m → R := S.dacsr.mulVec x

theorem StrictDACSR.mulVec_def (S : StrictDACSR m n R) (x : Fin n → R) :
    S.mulVec x = S.dacsr.mulVec x := rfl

theorem StrictDACSR.mulVec_apply (S : StrictDACSR m n R) (x : Fin n → R) (r : Fin m) :
    S.mulVec x r = ∑ i ∈ S.dacsr.rowSlice r, S.dacsr.values i * x (S.dacsr.absColIdx i) := rfl

@[simp] theorem StrictDACSR.mulVec_eq_toMatrix_mulVec (S : StrictDACSR m n R) (x : Fin n → R) :
    S.mulVec x = S.toMatrix *ᵥ x := by
  rw [StrictDACSR.mulVec_def, DACSR.mulVec_eq_toMatrix_mulVec, StrictDACSR.toMatrix_def]

/-- `(toStrictDACSR A).mulVec x` recovers `A *ᵥ x` over any semiring. -/
theorem toStrictDACSR_mulVec (A : Matrix (Fin m) (Fin n) R) (x : Fin n → R) :
    (toStrictDACSR A).mulVec x = A *ᵥ x := by
  rw [StrictDACSR.mulVec_eq_toMatrix_mulVec, toStrictDACSR_toMatrix]

/-- Scaled sparse matrix-vector accumulation on a canonical strict DA-CSR representation. -/
def StrictDACSR.spmv (S : StrictDACSR m n R) (α : R) (x : Fin n → R) (β : R) (y : Fin m → R) :
    Fin m → R := S.dacsr.spmv α x β y

theorem StrictDACSR.spmv_def (S : StrictDACSR m n R) (α : R) (x : Fin n → R) (β : R)
    (y : Fin m → R) : S.spmv α x β y = S.dacsr.spmv α x β y := rfl

theorem StrictDACSR.spmv_apply (S : StrictDACSR m n R) (α : R) (x : Fin n → R) (β : R)
    (y : Fin m → R) (r : Fin m) : S.spmv α x β y r = α * S.mulVec x r + β * y r := rfl

@[simp] theorem StrictDACSR.spmv_eq (S : StrictDACSR m n R) (α : R) (x : Fin n → R) (β : R)
    (y : Fin m → R) : S.spmv α x β y = α • (S.toMatrix *ᵥ x) + β • y := by
  rw [StrictDACSR.spmv_def, DACSR.spmv_eq, StrictDACSR.toMatrix_def]

/-- `(toStrictDACSR A).spmv α x β y` coincides with `α • (A *ᵥ x) + β • y` over any semiring. -/
theorem toStrictDACSR_spmv (A : Matrix (Fin m) (Fin n) R) (α : R) (x : Fin n → R) (β : R)
    (y : Fin m → R) : (toStrictDACSR A).spmv α x β y = α • (A *ᵥ x) + β • y := by
  rw [StrictDACSR.spmv_eq, toStrictDACSR_toMatrix]

/-- Concrete `2 × 2` strict, row-sorted DA-CSR witness over the non-commutative matrix ring
`Matrix (Fin 2) (Fin 2) ℤ` whose stored entry and input-vector entry do not commute under
multiplication, verifying `D.spmv α x β y = α • (D.toMatrix *ᵥ x) + β • y` without commutativity. -/
theorem exists_noncomm_dacsr_spmv_witness :
    ∃ (D : DACSR 2 2 2 (Matrix (Fin 2) (Fin 2) ℤ))
      (α : Matrix (Fin 2) (Fin 2) ℤ) (x : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ)
      (β : Matrix (Fin 2) (Fin 2) ℤ) (y : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ),
      D.IsStrict ∧ D.IsRowSorted ∧
      (∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A) ∧
      D.values 0 * x (D.absColIdx 0) ≠ x (D.absColIdx 0) * D.values 0 ∧
      D.spmv α x β y = α • (D.toMatrix *ᵥ x) + β • y := by
  let e01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have he01_ne : e01 ≠ 0 := fun h ↦ by have h01 := congrFun (congrFun h 0) 1; simp [e01] at h01
  have he10_ne : e10 ≠ 0 := fun h ↦ by have h10 := congrFun (congrFun h 1) 0; simp [e10] at h10
  have hnoncomm : e01 * e10 ≠ e10 * e01 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [e01, e10, Matrix.mul_apply] at h00
  let D : DACSR 2 2 2 (Matrix (Fin 2) (Fin 2) ℤ) :=
    { rowptr := ![0, 1, 2], dcolids := ![1, -1], values := ![e01, e10]
      rowptr_zero := rfl, rowptr_last := rfl
      rowptr_mono := fun a b hab ↦ by revert a b hab; decide
      dcolids_bounds := fun r i hi₁ hi₂ ↦ by revert r i hi₁ hi₂; decide
      dcolids_nodup_per_row := fun r i j hi₁ hi₂ hj₁ hj₂ hd ↦ by
        revert r i j hi₁ hi₂ hj₁ hj₂ hd; decide }
  have hstrict : D.IsStrict := by
    rw [DACSR.isStrict_def]; intro i; fin_cases i; exacts [he01_ne, he10_ne]
  have hsorted : D.IsRowSorted := by
    rw [DACSR.isRowSorted_def]; intro r i j hi₁ hij hj₂; revert r i j hi₁ hij hj₂; decide
  have hcol0 : D.absColIdx 0 = 1 := by
    have h : (D.absColIdx 0 : ℤ) = 1 := by
      rw [D.coe_absColIdx 0, (D.rowOfIdx_eq_iff 0 0).mpr (by decide)]; rfl
    exact Fin.ext (Int.ofNat.inj h)
  let x : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := ![1, e10]
  let y : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := ![1, 1]
  refine ⟨D, e10, x, e01, y, hstrict, hsorted, ⟨e01, e10, hnoncomm⟩, ?_, D.spmv_eq e10 x e01 y⟩
  rw [hcol0]; exact hnoncomm

end AlgebraicBridgesAndNoncomm

/-! ### 2. Shifted-Pointer View (`xshift`), Pointer Associativity, and Tall-Matrix Memory Safety -/

section ShiftedPointer

/-- Bounds-checked dereference of a vector `x : Fin n → R` at a signed integer offset `p : ℤ`,
returning `some (x ⟨p.toNat, _⟩)` when `0 ≤ p < n` and `none` out of bounds. -/
def derefVec {n : ℕ} {R : Type*} (x : Fin n → R) (p : ℤ) : Option R :=
  if hp : 0 ≤ p ∧ p < (n : ℤ) then some (x ⟨p.toNat, by omega⟩) else none

theorem derefVec_def {n : ℕ} {R : Type*} (x : Fin n → R) (p : ℤ) :
    derefVec x p = if hp : 0 ≤ p ∧ p < (n : ℤ) then some (x ⟨p.toNat, by omega⟩) else none := rfl

@[simp] theorem derefVec_coe_fin {n : ℕ} {R : Type*} (x : Fin n → R) (c : Fin n) :
    derefVec x (c : ℤ) = some (x c) := by
  have hp : 0 ≤ (c : ℤ) ∧ (c : ℤ) < (n : ℤ) :=
    ⟨Int.natCast_nonneg c.val, Int.ofNat_lt.mpr c.isLt⟩
  rw [derefVec_def, dite_eq_left_of_eq_true (eq_true hp)]; congr 1

@[simp, grind =] theorem derefVec_isSome_iff {n : ℕ} {R : Type*} (x : Fin n → R) (p : ℤ) :
    (derefVec x p).isSome ↔ 0 ≤ p ∧ p < (n : ℤ) := by
  rw [derefVec_def]; split_ifs with hp <;> simp [hp]

@[simp, grind =] theorem derefVec_eq_none_iff {n : ℕ} {R : Type*} (x : Fin n → R) (p : ℤ) :
    derefVec x p = none ↔ p < 0 ∨ (n : ℤ) ≤ p := by
  rw [derefVec_def]; split_ifs with hp
  · exact ⟨False.elim, fun h ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩

/-- Signed pointer-offset displacement `base + offset`. -/
def shiftPtr (base offset : ℤ) : ℤ := base + offset

theorem shiftPtr_def (base offset : ℤ) : shiftPtr base offset = base + offset := rfl

/-- Associativity of sequential pointer displacements `(base + r) + col = base + (r + col)`. -/
theorem shiftPtr_assoc (base r col : ℤ) :
    shiftPtr (shiftPtr base r) col = shiftPtr base (r + col) := by
  rw [shiftPtr_def, shiftPtr_def, shiftPtr_def, add_assoc]

/-- Row-shifted pointer offset `0 + row` modeling `xshift = x + row`. -/
def xshiftPtr {m : ℕ} (row : Fin m) : ℤ := shiftPtr 0 (row : ℤ)

theorem xshiftPtr_def {m : ℕ} (row : Fin m) : xshiftPtr row = shiftPtr 0 (row : ℤ) := rfl

@[simp] theorem xshiftPtr_eq_coe {m : ℕ} (row : Fin m) : xshiftPtr row = (row : ℤ) := by
  rw [xshiftPtr_def, shiftPtr_def, zero_add]

/-- Bounds-checked shifted pointer access `xshift[col] = *((x + row) + col)` on `x : Fin n → R`. -/
def xshiftDeref {m n : ℕ} {R : Type*} (x : Fin n → R) (row : Fin m) (col : ℤ) : Option R :=
  derefVec x (shiftPtr (xshiftPtr row) col)

theorem xshiftDeref_def {m n : ℕ} {R : Type*} (x : Fin n → R) (row : Fin m) (col : ℤ) :
    xshiftDeref x row col = derefVec x (shiftPtr (xshiftPtr row) col) := rfl

/-- Pointer-address associativity identity: `xshift[col]` equals `*(x + (row + col))` at every
row `row : Fin m` and signed offset `col : ℤ`, including out-of-bounds offsets. -/
theorem xshiftDeref_eq_derefVec_add {m n : ℕ} {R : Type*} (x : Fin n → R) (row : Fin m)
    (col : ℤ) : xshiftDeref x row col = derefVec x ((row : ℤ) + col) := by
  rw [xshiftDeref_def, xshiftPtr_def, shiftPtr_assoc, shiftPtr_def, zero_add]

/-- Direct dereferencing of the shifted base pointer (`xshift[0] = *(x + row)`) is in bounds for
every row `row : Fin m` if and only if `m ≤ n`. -/
theorem forall_xshiftDeref_zero_isSome_iff {m n : ℕ} {R : Type*} (x : Fin n → R) :
    (∀ row : Fin m, (xshiftDeref x row 0).isSome) ↔ m ≤ n := by
  constructor
  · intro hall
    by_cases hm : m = 0
    · omega
    · let rLast : Fin m := ⟨m - 1, Nat.sub_lt (Nat.pos_of_ne_zero hm) zero_lt_one⟩
      have hmem := hall rLast
      rw [xshiftDeref_eq_derefVec_add, add_zero, derefVec_isSome_iff] at hmem
      have hlt : m - 1 < n := Int.ofNat_lt.mp hmem.2
      omega
  · intro hle row
    rw [xshiftDeref_eq_derefVec_add, add_zero, derefVec_isSome_iff]
    exact ⟨Int.natCast_nonneg row.val, Int.ofNat_lt.mpr (lt_of_lt_of_le row.isLt hle)⟩

/-- Whenever `n ≤ row.val` on a tall matrix, direct dereferencing `xshift[0]` at `row` points
outside `x` and evaluates to `none`. -/
theorem xshiftDeref_zero_eq_none_of_le {m n : ℕ} {R : Type*} (x : Fin n → R) {row : Fin m}
    (h : n ≤ row.val) : xshiftDeref x row 0 = none := by
  rw [xshiftDeref_eq_derefVec_add, add_zero, derefVec_eq_none_iff]
  exact Or.inr (Int.ofNat_le.mpr h)

/-- On any strictly tall matrix (`n < m`), every row with `n ≤ row.val` has `xshiftDeref x row 0 =
none`, and in particular there exists a row where `xshift` cannot be dereferenced at offset `0`. -/
theorem exists_xshiftDeref_zero_eq_none_of_lt {m n : ℕ} {R : Type*} (x : Fin n → R)
    (h : n < m) :
    (∀ row : Fin m, n ≤ row.val → xshiftDeref x row 0 = none) ∧
      ∃ row : Fin m, xshiftDeref x row 0 = none :=
  ⟨fun _ hr ↦ xshiftDeref_zero_eq_none_of_le x hr,
    ⟨⟨n, h⟩, xshiftDeref_zero_eq_none_of_le x le_rfl⟩⟩

/-- Unconditional inner-loop memory safety for DA-CSR: for any `D : DACSR m n nnz R` (including
tall matrices with `m > n`), any `row : Fin m`, and any slot `i ∈ D.rowSlice row`, dereferencing
`xshift` at the stored diagonal offset `D.dcolids i` lands inside `x` and returns
`some (x (D.absColIdx i))`. -/
theorem DACSR.xshiftDeref_dcolids_of_mem_rowSlice {m n nnz : ℕ} {R : Type*}
    (D : DACSR m n nnz R) (x : Fin n → R) {row : Fin m} {i : Fin nnz}
    (hi : i ∈ D.rowSlice row) :
    xshiftDeref x row (D.dcolids i) = some (x (D.absColIdx i)) := by
  rw [xshiftDeref_eq_derefVec_add, ← D.coe_absColIdx_of_mem_rowSlice hi, derefVec_coe_fin]

end ShiftedPointer

namespace DACSR

section ShiftedKernel

variable {m n nnz : ℕ} {R : Type*} [Semiring R]

private lemma foldlM_option_accum_eq_some {α : Type*} (w : α → R) (g : α → Option R) (h : α → R) :
    ∀ (l : List α) (init : R), (∀ a ∈ l, g a = some (h a)) →
      l.foldlM (fun acc a ↦ (g a).map (fun v ↦ acc + w a * v)) init =
        some (init + (l.map (fun a ↦ w a * h a)).sum)
  | [], init, _ => by simp
  | a :: as, init, hall => by
    have ha : g a = some (h a) := hall a List.mem_cons_self
    have has : ∀ b ∈ as, g b = some (h b) := fun b hb ↦ hall b (List.mem_cons_of_mem a hb)
    simp only [List.foldlM_cons, ha, Option.map_some, Option.bind_eq_bind, Option.bind_some,
      List.map_cons, List.sum_cons]
    rw [foldlM_option_accum_eq_some w g h as (init + w a * h a) has, add_assoc]

/-- Bounds-checked `Option`-propagating row accumulation kernel traversing row `row` in storage
order and accumulating `D.values i * xv` via `xshiftDeref x row (D.dcolids i)`; any out-of-bounds
dereference propagates `none`. -/
def rowAccumShifted (D : DACSR m n nnz R) (x : Fin n → R) (row : Fin m) : Option R :=
  ((List.finRange nnz).filter (· ∈ D.rowSlice row)).foldlM
    (fun acc i ↦ (xshiftDeref x row (D.dcolids i)).map (fun xv ↦ acc + D.values i * xv)) 0

theorem rowAccumShifted_def (D : DACSR m n nnz R) (x : Fin n → R) (row : Fin m) :
    D.rowAccumShifted x row =
      ((List.finRange nnz).filter (· ∈ D.rowSlice row)).foldlM
        (fun acc i ↦ (xshiftDeref x row (D.dcolids i)).map (fun xv ↦ acc + D.values i * xv)) 0 :=
  rfl

/-- Unconditional row-accumulation safety and exactness: for every `D : DACSR m n nnz R` (including
tall matrices `m > n`), `D.rowAccumShifted x row` never faults and equals `some (D.mulVec x row)`.
-/
theorem rowAccumShifted_eq_some_mulVec (D : DACSR m n nnz R) (x : Fin n → R) (row : Fin m) :
    D.rowAccumShifted x row = some (D.mulVec x row) := by
  let l : List (Fin nnz) := (List.finRange nnz).filter (· ∈ D.rowSlice row)
  have hnodup : l.Nodup := (List.nodup_finRange nnz).filter _
  have htoFinset : l.toFinset = D.rowSlice row := by ext i; simp [l]
  rw [rowAccumShifted_def]
  change l.foldlM
    (fun acc i ↦ (xshiftDeref x row (D.dcolids i)).map (fun xv ↦ acc + D.values i * xv)) 0 =
    some (D.mulVec x row)
  rw [foldlM_option_accum_eq_some D.values (fun i ↦ xshiftDeref x row (D.dcolids i))
    (fun i ↦ x (D.absColIdx i)) l 0]
  · rw [zero_add, mulVec_apply, ← htoFinset, List.sum_toFinset _ hnodup]
  · intro i hi
    exact D.xshiftDeref_dcolids_of_mem_rowSlice x
      (by simpa only [← htoFinset, List.mem_toFinset] using hi)

@[simp] theorem rowAccumShifted_eq_some (D : DACSR m n nnz R) (x : Fin n → R) (row : Fin m) :
    D.rowAccumShifted x row = some ((D.toMatrix *ᵥ x) row) := by
  rw [D.rowAccumShifted_eq_some_mulVec x row, D.mulVec_eq_toMatrix_mulVec]

/-- Bounds-checked `Option`-propagating shifted-pointer SpMV kernel computing
`α * accumulator + β * y[row]` from `D.rowAccumShifted x row`. -/
def spmvShifted (D : DACSR m n nnz R) (α : R) (x : Fin n → R) (β : R) (y : Fin m → R)
    (row : Fin m) : Option R :=
  (D.rowAccumShifted x row).map (fun acc ↦ α * acc + β * y row)

theorem spmvShifted_def (D : DACSR m n nnz R) (α : R) (x : Fin n → R) (β : R) (y : Fin m → R)
    (row : Fin m) :
    D.spmvShifted α x β y row =
      (D.rowAccumShifted x row).map (fun acc ↦ α * acc + β * y row) := rfl

/-- Unconditional row-wise equivalence between the bounds-checked shifted-pointer kernel
`D.spmvShifted` and algebraic `D.spmv` for all dimensions `m, n, nnz` over any semiring. -/
theorem spmvShifted_eq_some_spmv (D : DACSR m n nnz R) (α : R) (x : Fin n → R) (β : R)
    (y : Fin m → R) (row : Fin m) :
    D.spmvShifted α x β y row = some (D.spmv α x β y row) := by
  rw [spmvShifted_def, D.rowAccumShifted_eq_some_mulVec x row, Option.map_some, spmv_apply]

@[simp] theorem spmvShifted_apply_eq_some (D : DACSR m n nnz R) (α : R) (x : Fin n → R) (β : R)
    (y : Fin m → R) (row : Fin m) :
    D.spmvShifted α x β y row = some ((α • (D.toMatrix *ᵥ x) + β • y) row) := by
  rw [D.spmvShifted_eq_some_spmv α x β y row, D.spmv_eq]

/-- Functional identity equating `D.spmvShifted α x β y` across all rows `row : Fin m` with
`some ((α • (D.toMatrix *ᵥ x) + β • y) row)` over any semiring, including tall matrices `m > n`. -/
theorem spmvShifted_eq (D : DACSR m n nnz R) (α : R) (x : Fin n → R) (β : R) (y : Fin m → R) :
    (fun row ↦ D.spmvShifted α x β y row) =
      fun row ↦ some ((α • (D.toMatrix *ᵥ x) + β • y) row) :=
  funext (D.spmvShifted_apply_eq_some α x β y)

end ShiftedKernel

section AddressAdditionsAndTraffic

variable {m n nnz : ℕ} {R : Type*}

/-- Total inner-loop index additions `∑ r, (D.rowSlice r).card` performed when translating
`row + colids[i]` at every stored slot. -/
def naiveIndexAdditions (D : DACSR m n nnz R) : ℕ := ∑ r : Fin m, (D.rowSlice r).card

theorem naiveIndexAdditions_def (D : DACSR m n nnz R) :
    D.naiveIndexAdditions = ∑ r : Fin m, (D.rowSlice r).card := rfl

@[simp] theorem naiveIndexAdditions_eq (D : DACSR m n nnz R) : D.naiveIndexAdditions = nnz := by
  rw [naiveIndexAdditions_def, D.sum_card_rowSlice]

/-- Total outer-loop pointer additions `∑ r : Fin m, 1` performed when hoisting `xshift = x + row`
once per row. -/
def shiftedPtrAdditions (_D : DACSR m n nnz R) : ℕ := ∑ _r : Fin m, 1

theorem shiftedPtrAdditions_def (D : DACSR m n nnz R) :
    D.shiftedPtrAdditions = ∑ _r : Fin m, 1 := rfl

@[simp] theorem shiftedPtrAdditions_eq (D : DACSR m n nnz R) : D.shiftedPtrAdditions = m := by
  rw [shiftedPtrAdditions_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]

/-- Hoisting `xshift = x + row` strictly reduces address-addition operations relative to inner-loop
`row + colids[i]` translation if and only if `m < nnz`. -/
theorem shiftedPtrAdditions_lt_naiveIndexAdditions_iff (D : DACSR m n nnz R) :
    D.shiftedPtrAdditions < D.naiveIndexAdditions ↔ m < nnz := by
  rw [D.shiftedPtrAdditions_eq, D.naiveIndexAdditions_eq]

/-- Matrix-related byte traffic of `D : DACSR m n nnz R` for byte widths
`(sOIdx, sIIdx, sScalar)`. -/
def byteTraffic (D : DACSR m n nnz R) (sOIdx sIIdx sScalar : ℕ) : ℕ :=
  matrixTraffic m (D.rowptr (Fin.last m)) sOIdx sIIdx sScalar

theorem byteTraffic_def (D : DACSR m n nnz R) (sOIdx sIIdx sScalar : ℕ) :
    D.byteTraffic sOIdx sIIdx sScalar =
      matrixTraffic m (D.rowptr (Fin.last m)) sOIdx sIIdx sScalar := rfl

@[simp] theorem byteTraffic_eq_matrixTraffic (D : DACSR m n nnz R) (sOIdx sIIdx sScalar : ℕ) :
    D.byteTraffic sOIdx sIIdx sScalar = matrixTraffic m nnz sOIdx sIIdx sScalar := by
  rw [byteTraffic_def, D.rowptr_last]

/-- Floating-point SpMV work `2 * nnz + 2 * m` of `D : DACSR m n nnz R`. -/
def spmvWork (D : DACSR m n nnz R) : ℕ :=
  _root_.Papers.arxiv_2307_06305.spmvWork m (D.rowptr (Fin.last m))

theorem spmvWork_def (D : DACSR m n nnz R) :
    D.spmvWork = _root_.Papers.arxiv_2307_06305.spmvWork m (D.rowptr (Fin.last m)) := rfl

@[simp] theorem spmvWork_eq (D : DACSR m n nnz R) :
    D.spmvWork = _root_.Papers.arxiv_2307_06305.spmvWork m nnz := by
  rw [spmvWork_def, D.rowptr_last]

/-- Full SpMV byte traffic (`x` read, single-transfer `y`) of `D : DACSR m n nnz R`. -/
def spmvTotalTraffic (D : DACSR m n nnz R) (sOIdx sIIdx sScalar sX sY : ℕ) : ℕ :=
  _root_.Papers.arxiv_2307_06305.spmvTotalTraffic m n (D.rowptr (Fin.last m))
    sOIdx sIIdx sScalar sX sY

theorem spmvTotalTraffic_def (D : DACSR m n nnz R) (sOIdx sIIdx sScalar sX sY : ℕ) :
    D.spmvTotalTraffic sOIdx sIIdx sScalar sX sY =
      _root_.Papers.arxiv_2307_06305.spmvTotalTraffic m n (D.rowptr (Fin.last m))
        sOIdx sIIdx sScalar sX sY := rfl

@[simp] theorem spmvTotalTraffic_eq (D : DACSR m n nnz R) (sOIdx sIIdx sScalar sX sY : ℕ) :
    D.spmvTotalTraffic sOIdx sIIdx sScalar sX sY =
      _root_.Papers.arxiv_2307_06305.spmvTotalTraffic m n nnz sOIdx sIIdx sScalar sX sY := by
  rw [spmvTotalTraffic_def, D.rowptr_last]

/-- Full SpMV byte traffic with read-plus-write `y` (`2 * m * sY`) of `D : DACSR m n nnz R`. -/
def spmvTotalTrafficRW (D : DACSR m n nnz R) (sOIdx sIIdx sScalar sX sY : ℕ) : ℕ :=
  _root_.Papers.arxiv_2307_06305.spmvTotalTrafficRW m n (D.rowptr (Fin.last m))
    sOIdx sIIdx sScalar sX sY

theorem spmvTotalTrafficRW_def (D : DACSR m n nnz R) (sOIdx sIIdx sScalar sX sY : ℕ) :
    D.spmvTotalTrafficRW sOIdx sIIdx sScalar sX sY =
      _root_.Papers.arxiv_2307_06305.spmvTotalTrafficRW m n (D.rowptr (Fin.last m))
        sOIdx sIIdx sScalar sX sY := rfl

@[simp] theorem spmvTotalTrafficRW_eq (D : DACSR m n nnz R) (sOIdx sIIdx sScalar sX sY : ℕ) :
    D.spmvTotalTrafficRW sOIdx sIIdx sScalar sX sY =
      _root_.Papers.arxiv_2307_06305.spmvTotalTrafficRW m n nnz sOIdx sIIdx sScalar sX sY := by
  rw [spmvTotalTrafficRW_def, D.rowptr_last]

end AddressAdditionsAndTraffic

end DACSR

/-- Concrete `5 × 3` tall strict, row-sorted DA-CSR matrix (`nrows = 5 > 3 = ncols`, `nnz = 4`)
having nonempty row slices in rows `3` and `4` where the shifted base pointers `xshift` lie outside
`x` (`xshiftDeref x 3 0 = none` and `xshiftDeref x 4 0 = none`), yet `D.spmvShifted` executes
without out-of-bounds access and computes `some ((α • (D.toMatrix *ᵥ x) + β • y) r)` at every
row. -/
theorem exists_tall_dacsr_spmvShifted_witness :
    ∃ D : DACSR 5 3 4 ℤ,
      D.IsStrict ∧ D.IsRowSorted ∧ (D.rowSlice 3).Nonempty ∧ (D.rowSlice 4).Nonempty ∧
      (∀ x : Fin 3 → ℤ,
        xshiftDeref x (3 : Fin 5) 0 = none ∧ xshiftDeref x (4 : Fin 5) 0 = none) ∧
      (∀ (α : ℤ) (x : Fin 3 → ℤ) (β : ℤ) (y : Fin 5 → ℤ) (r : Fin 5),
        D.spmvShifted α x β y r = some ((α • (D.toMatrix *ᵥ x) + β • y) r)) := by
  let D : DACSR 5 3 4 ℤ :=
    { rowptr := ![0, 0, 1, 1, 3, 4], dcolids := ![1, -3, -1, -3], values := ![2, 3, -1, 5]
      rowptr_zero := rfl, rowptr_last := rfl
      rowptr_mono := fun a b hab ↦ by revert a b hab; decide
      dcolids_bounds := fun r i hi₁ hi₂ ↦ by revert r i hi₁ hi₂; decide
      dcolids_nodup_per_row := fun r i j hi₁ hi₂ hj₁ hj₂ hd ↦ by
        revert r i j hi₁ hi₂ hj₁ hj₂ hd; decide }
  have hstrict : D.IsStrict := by rw [DACSR.isStrict_def]; intro i; fin_cases i <;> decide
  have hsorted : D.IsRowSorted := by
    rw [DACSR.isRowSorted_def]; intro r i j hi₁ hij hj₂; revert r i j hi₁ hij hj₂; decide
  refine ⟨D, hstrict, hsorted, ⟨1, (D.mem_rowSlice_iff 3 1).mpr (by decide)⟩,
    ⟨3, (D.mem_rowSlice_iff 4 3).mpr (by decide)⟩, fun x ↦ ⟨?_, ?_⟩, D.spmvShifted_apply_eq_some⟩
  · exact xshiftDeref_zero_eq_none_of_le x (by decide : 3 ≤ (3 : Fin 5).val)
  · exact xshiftDeref_zero_eq_none_of_le x (by decide : 3 ≤ (4 : Fin 5).val)

/-! ### 3. Strict DA-CSR Traffic, Iso-Type Parity, DIA / `ldoor` Bounds, and Errata -/

namespace StrictDACSR

variable {m n : ℕ} {R : Type*}

@[simp] theorem nnz_toMatrix [AddCommMonoid R] (S : StrictDACSR m n R) :
    S.toMatrix.nnz = S.nnz := by
  rw [StrictDACSR.toMatrix_def]; exact (S.dacsr.isStrict_iff_nnz_toMatrix_eq).mp S.is_strict

section Zero

variable [Zero R]

/-- Matrix-related byte traffic of a canonical strict DA-CSR representation `S`. -/
def byteTraffic (S : StrictDACSR m n R) (sOIdx sIIdx sScalar : ℕ) : ℕ :=
  S.dacsr.byteTraffic sOIdx sIIdx sScalar

theorem byteTraffic_def (S : StrictDACSR m n R) (sOIdx sIIdx sScalar : ℕ) :
    S.byteTraffic sOIdx sIIdx sScalar = S.dacsr.byteTraffic sOIdx sIIdx sScalar := rfl

@[simp] theorem byteTraffic_eq_matrixTraffic (S : StrictDACSR m n R) (sOIdx sIIdx sScalar : ℕ) :
    S.byteTraffic sOIdx sIIdx sScalar = matrixTraffic m S.nnz sOIdx sIIdx sScalar := by
  rw [byteTraffic_def, S.dacsr.byteTraffic_eq_matrixTraffic]

/-- Floating-point SpMV work of a canonical strict DA-CSR representation `S`. -/
def spmvWork (S : StrictDACSR m n R) : ℕ := S.dacsr.spmvWork

theorem spmvWork_def (S : StrictDACSR m n R) : S.spmvWork = S.dacsr.spmvWork := rfl

@[simp] theorem spmvWork_eq (S : StrictDACSR m n R) :
    S.spmvWork = _root_.Papers.arxiv_2307_06305.spmvWork m S.nnz := by
  rw [spmvWork_def, S.dacsr.spmvWork_eq]

/-- Full SpMV byte traffic (`x` read, single-transfer `y`) of `S : StrictDACSR m n R`. -/
def spmvTotalTraffic (S : StrictDACSR m n R) (sOIdx sIIdx sScalar sX sY : ℕ) : ℕ :=
  S.dacsr.spmvTotalTraffic sOIdx sIIdx sScalar sX sY

theorem spmvTotalTraffic_def (S : StrictDACSR m n R) (sOIdx sIIdx sScalar sX sY : ℕ) :
    S.spmvTotalTraffic sOIdx sIIdx sScalar sX sY =
      S.dacsr.spmvTotalTraffic sOIdx sIIdx sScalar sX sY := rfl

@[simp] theorem spmvTotalTraffic_eq (S : StrictDACSR m n R) (sOIdx sIIdx sScalar sX sY : ℕ) :
    S.spmvTotalTraffic sOIdx sIIdx sScalar sX sY =
      _root_.Papers.arxiv_2307_06305.spmvTotalTraffic m n S.nnz sOIdx sIIdx sScalar sX sY := by
  rw [spmvTotalTraffic_def, S.dacsr.spmvTotalTraffic_eq]

/-- Full SpMV byte traffic with read-plus-write `y` (`2 * m * sY`) of `S : StrictDACSR m n R`. -/
def spmvTotalTrafficRW (S : StrictDACSR m n R) (sOIdx sIIdx sScalar sX sY : ℕ) : ℕ :=
  S.dacsr.spmvTotalTrafficRW sOIdx sIIdx sScalar sX sY

theorem spmvTotalTrafficRW_def (S : StrictDACSR m n R) (sOIdx sIIdx sScalar sX sY : ℕ) :
    S.spmvTotalTrafficRW sOIdx sIIdx sScalar sX sY =
      S.dacsr.spmvTotalTrafficRW sOIdx sIIdx sScalar sX sY := rfl

@[simp] theorem spmvTotalTrafficRW_eq (S : StrictDACSR m n R) (sOIdx sIIdx sScalar sX sY : ℕ) :
    S.spmvTotalTrafficRW sOIdx sIIdx sScalar sX sY =
      _root_.Papers.arxiv_2307_06305.spmvTotalTrafficRW m n S.nnz sOIdx sIIdx sScalar sX sY := by
  rw [spmvTotalTrafficRW_def, S.dacsr.spmvTotalTrafficRW_eq]

end Zero

end StrictDACSR

section ParityDiaLdoorAndErrata

variable {m n nnz : ℕ} {R : Type*}

/-- Matrix-related byte traffic of `toStrictDACSR A` equals `matrixTraffic m A.nnz`. -/
theorem toStrictDACSR_byteTraffic [Zero R] (A : Matrix (Fin m) (Fin n) R)
    (sOIdx sIIdx sScalar : ℕ) :
    (toStrictDACSR A).byteTraffic sOIdx sIIdx sScalar =
      matrixTraffic m A.nnz sOIdx sIIdx sScalar := by
  rw [StrictDACSR.byteTraffic_eq_matrixTraffic, toStrictDACSR_nnz]

/-- Full SpMV byte traffic of `toStrictDACSR A` equals `spmvTotalTraffic m n A.nnz`. -/
theorem toStrictDACSR_spmvTotalTraffic [Zero R] (A : Matrix (Fin m) (Fin n) R)
    (sOIdx sIIdx sScalar sX sY : ℕ) :
    (toStrictDACSR A).spmvTotalTraffic sOIdx sIIdx sScalar sX sY =
      spmvTotalTraffic m n A.nnz sOIdx sIIdx sScalar sX sY := by
  rw [StrictDACSR.spmvTotalTraffic_eq, toStrictDACSR_nnz]

/-- Read-plus-write full SpMV byte traffic of `toStrictDACSR A` equals
`spmvTotalTrafficRW m n A.nnz`. -/
theorem toStrictDACSR_spmvTotalTrafficRW [Zero R] (A : Matrix (Fin m) (Fin n) R)
    (sOIdx sIIdx sScalar sX sY : ℕ) :
    (toStrictDACSR A).spmvTotalTrafficRW sOIdx sIIdx sScalar sX sY =
      spmvTotalTrafficRW m n A.nnz sOIdx sIIdx sScalar sX sY := by
  rw [StrictDACSR.spmvTotalTrafficRW_eq, toStrictDACSR_nnz]

/-- Converting `C : CSR m n nnz R` to DA-CSR preserves SpMV floating-point work identically. -/
theorem CSR.spmvWork_toDACSR (C : CSR m n nnz R) :
    (CSR.toDACSR C).spmvWork = CSR.spmvWork C := by
  rw [DACSR.spmvWork_eq, CSR.spmvWork_eq]

/-- Converting `S : StrictCSR m n R` to strict DA-CSR preserves SpMV floating-point work. -/
theorem StrictCSR.spmvWork_toStrictDACSR [Zero R] (S : StrictCSR m n R) :
    (StrictCSR.toStrictDACSR S).spmvWork = StrictCSR.spmvWork S := by
  rw [StrictDACSR.spmvWork_eq, (StrictCSR.toStrictDACSR_def S).1, StrictCSR.spmvWork_eq]

/-- For every matrix `A`, `toStrictDACSR A` and `A.toStrictCSR` perform equal SpMV work. -/
theorem toStrictDACSR_spmvWork_eq_toStrictCSR [Zero R] (A : Matrix (Fin m) (Fin n) R) :
    (toStrictDACSR A).spmvWork = StrictCSR.spmvWork A.toStrictCSR := by
  rw [toStrictDACSR_def, StrictCSR.spmvWork_toStrictDACSR]

/-- At identical byte widths `(sOIdx, sIIdx, sScalar)`, `CSR.toDACSR C` and `C` incur equal
matrix-related byte traffic. -/
theorem CSR.byteTraffic_toDACSR (C : CSR m n nnz R) (sOIdx sIIdx sScalar : ℕ) :
    (CSR.toDACSR C).byteTraffic sOIdx sIIdx sScalar = CSR.byteTraffic C sOIdx sIIdx sScalar := by
  rw [DACSR.byteTraffic_eq_matrixTraffic, CSR.byteTraffic_eq_matrixTraffic]

/-- At identical byte widths, `CSR.toDACSR C` and `C` incur equal full SpMV byte traffic. -/
theorem CSR.spmvTotalTraffic_toDACSR (C : CSR m n nnz R) (sOIdx sIIdx sScalar sX sY : ℕ) :
    (CSR.toDACSR C).spmvTotalTraffic sOIdx sIIdx sScalar sX sY =
      CSR.spmvTotalTraffic C sOIdx sIIdx sScalar sX sY := by
  rw [DACSR.spmvTotalTraffic_eq, CSR.spmvTotalTraffic_eq]

/-- At identical byte widths, `CSR.toDACSR C` and `C` incur equal read-plus-write full SpMV byte
traffic. -/
theorem CSR.spmvTotalTrafficRW_toDACSR (C : CSR m n nnz R) (sOIdx sIIdx sScalar sX sY : ℕ) :
    (CSR.toDACSR C).spmvTotalTrafficRW sOIdx sIIdx sScalar sX sY =
      CSR.spmvTotalTrafficRW C sOIdx sIIdx sScalar sX sY := by
  rw [DACSR.spmvTotalTrafficRW_eq, CSR.spmvTotalTrafficRW_eq]

/-- Iso-type DA-CSR vs CSR Roofline parity: when `CSR.toDACSR C` and `C` use the same byte widths
`(sOIdx, sIIdx, sScalar, sX, sY)` and saturate the same positive hardware memory bandwidth `B > 0`
at positive SpMV work `0 < spmvWork m nnz`, their matrix and full-SpMV byte traffics coincide, their
elapsed runtimes are equal (`tDACSR = tCSR`), and relative SpMV performance equals `1`. -/
theorem CSR.iso_type_dacsr_roofline_parity (C : CSR m n nnz R)
    (sOIdx sIIdx sScalar sX sY : ℕ) {B tDACSR tCSR : ℝ}
    (hW : 0 < _root_.Papers.arxiv_2307_06305.spmvWork m nnz) (hB : 0 < B)
    (htDACSR : 0 < tDACSR) (htCSR : 0 < tCSR)
    (hsatDACSR : spmvThroughput
      ((CSR.toDACSR C).spmvTotalTraffic sOIdx sIIdx sScalar sX sY) tDACSR = B)
    (hsatCSR : spmvThroughput (CSR.spmvTotalTraffic C sOIdx sIIdx sScalar sX sY) tCSR = B) :
    (CSR.toDACSR C).byteTraffic sOIdx sIIdx sScalar = CSR.byteTraffic C sOIdx sIIdx sScalar ∧
      (CSR.toDACSR C).spmvTotalTraffic sOIdx sIIdx sScalar sX sY =
        CSR.spmvTotalTraffic C sOIdx sIIdx sScalar sX sY ∧
      (CSR.toDACSR C).spmvTotalTrafficRW sOIdx sIIdx sScalar sX sY =
        CSR.spmvTotalTrafficRW C sOIdx sIIdx sScalar sX sY ∧
      tDACSR = tCSR ∧ spmvRelPerf m nnz tDACSR tCSR = 1 := by
  have htot := CSR.spmvTotalTraffic_toDACSR C sOIdx sIIdx sScalar sX sY
  rw [htot, spmvThroughput_def] at hsatDACSR; rw [spmvThroughput_def] at hsatCSR
  have hqD := traffic_eq_of_opThroughput_eq htDACSR hsatDACSR
  have hqC := traffic_eq_of_opThroughput_eq htCSR hsatCSR
  have ht_eq : tDACSR = tCSR := mul_left_cancel₀ hB.ne' (hqD.symm.trans hqC)
  refine ⟨CSR.byteTraffic_toDACSR C sOIdx sIIdx sScalar, htot,
    CSR.spmvTotalTrafficRW_toDACSR C sOIdx sIIdx sScalar sX sY, ht_eq, ?_⟩
  rw [spmvRelPerf_eq_inv_time_ratio hW htDACSR htCSR, ht_eq, div_self htCSR.ne']

/-- The number of active diagonals `A.nonzeroDiagSet.card` indexed by Diagonal (DIA) storage never
exceeds the number of nonzero entries `A.nnz` indexed individually by CSR or DA-CSR storage. -/
theorem card_nonzeroDiagSet_le_nnz [Zero R] (A : Matrix (Fin n) (Fin n) R) :
    A.nonzeroDiagSet.card ≤ A.nnz := by
  classical
  let supp : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 ≠ 0
  have hsupp : (supp : Set (Fin n × Fin n)) = A.supportPattern := by
    ext ⟨i, j⟩; simp [supp, mem_supportPattern_iff]
  rw [nonzeroDiagSet_def, nnz_def, ← hsupp, Set.ncard_coe_finset]
  exact Finset.card_image_le

/-- Exact integer division and round-half-up verification for `GHS_posdef/ldoor` (`n = 952,203`,
`nnz = 46,522,475`): floor quotient `48` with nearest-integer average `49` pattern entries per row,
and both reported RCM bandwidths (`9,120` and `9,134`) rounding to `1%` of the dimension. -/
theorem ldoor_avg_nnz_and_relative_bandwidth :
    46522475 / 952203 = 48 ∧ 48 * 952203 < 46522475 ∧ 46522475 < 49 * 952203 ∧
      (46522475 + 952203 / 2) / 952203 = 49 ∧
      (9120 * 100 + 952203 / 2) / 952203 = 1 ∧ (9134 * 100 + 952203 / 2) / 952203 = 1 := by
  norm_num

/-- At dimension `n = 2 ^ 15 = 32768`, the `32768 × 32768` integer identity matrix has full
structural rank, fits signed 32-bit CSR column indices, fails the strict inequality `32768 < 2^15`,
yet still fits every CSR column index in signed 16-bit two's-complement (`[0, 32767]`). -/
theorem erratum_dim_two_pow_fifteen_csr_fits_int16 :
    let I : Matrix (Fin 32768) (Fin 32768) ℤ := 1
    I.HasFullStructuralRank ∧
      (∀ i : Fin I.toStrictCSR.nnz, MemSignedTwosComp 32 (I.toStrictCSR.csr.colids i : ℤ)) ∧
      ¬ (32768 < 2 ^ 15) ∧
      (∀ i : Fin I.toStrictCSR.nnz, MemSignedTwosComp 16 (I.toStrictCSR.csr.colids i : ℤ)) := by
  intro I
  have hRank : I.HasFullStructuralRank := IsUnit.hasFullStructuralRank isUnit_one
  refine ⟨hRank, ?_, by norm_num, ?_⟩
  · rw [HasFullStructuralRank.forall_toStrictCSR_colids_memSignedTwosComp_iff hRank (by norm_num)]
    norm_num
  · rw [HasFullStructuralRank.forall_toStrictCSR_colids_memSignedTwosComp_iff hRank (by norm_num)]
    norm_num

/-- Sharp joint dimension-and-column signed two's-complement criterion: for a square `n × n` matrix
`A` with full structural rank and `1 ≤ b`, every CSR column index AND the matrix dimension `n`
itself fit in signed $b$-bit two's-complement if and only if `n < 2 ^ (b - 1)`. -/
theorem HasFullStructuralRank.forall_colids_and_dim_memSignedTwosComp_iff {b : ℕ}
    [AddCommMonoid R] {A : Matrix (Fin n) (Fin n) R}
    (hRank : A.HasFullStructuralRank) (hb : 1 ≤ b) :
    ((∀ i : Fin A.toStrictCSR.nnz, MemSignedTwosComp b (A.toStrictCSR.csr.colids i : ℤ)) ∧
      MemSignedTwosComp b (n : ℤ)) ↔ n < 2 ^ (b - 1) := by
  rw [HasFullStructuralRank.forall_toStrictCSR_colids_memSignedTwosComp_iff hRank hb,
    memSignedTwosComp_def]
  refine ⟨fun ⟨_, _, _, hlt⟩ ↦ Int.ofNat_lt.mp hlt, fun hlt ↦ ?_⟩
  have hlt_z : (n : ℤ) < (2 ^ (b - 1) : ℤ) := by exact_mod_cast hlt
  have hpow : (0 : ℤ) ≤ (2 ^ (b - 1) : ℤ) := by positivity
  exact ⟨le_of_lt hlt, hb, by omega, hlt_z⟩

/-- Numerical separation between `993 / 1367` (`72.6%` to nearest `0.1%`) and the transposed count
`933 / 1367` (`68.3%` to nearest `0.1%`, differing from `72.6%` by more than `4.3` percentage
points). -/
theorem erratum_remark_five_933_vs_993 :
    |(993 : ℚ) / 1367 - 726 / 1000| < 1 / 2000 ∧
      |(933 : ℚ) / 1367 - 683 / 1000| < 1 / 2000 ∧
      (43 : ℚ) / 1000 < |(933 : ℚ) / 1367 - 726 / 1000| := by
  norm_num

end ParityDiaLdoorAndErrata

/-! ### 4. End-to-End DA-CSR Bandwidth-to-Roofline Theorem and `40,000 × 40,000` Real Witness -/

section EndToEndRoofline

/-- Every `n × n` matrix `A` having full structural rank contains a zero-free transversal of length
`n` and therefore satisfies `n ≤ A.nnz`. -/
theorem HasFullStructuralRank.le_nnz {R : Type*} [Zero R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hRank : A.HasFullStructuralRank) : n ≤ A.nnz := by
  rw [hasFullStructuralRank_def] at hRank
  obtain ⟨τ, hτ⟩ := hRank
  let f : Fin n → Fin n × Fin n := fun i ↦ (i, τ i)
  have hf_inj : Function.Injective f := fun i j h ↦ (Prod.mk.inj h).1
  have hsub : Set.range f ⊆ A.supportPattern := by
    rintro _ ⟨i, rfl⟩; rw [mem_supportPattern_iff]; exact hτ i
  have hcard : (Set.range f).ncard = n := by
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  calc
    n = (Set.range f).ncard := hcard.symm
    _ ≤ A.supportPattern.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = A.nnz := (nnz_def A).symm

/-- Any `n × n` matrix with full structural rank and `0 < n` has `0 < A.nnz`. -/
theorem HasFullStructuralRank.nnz_pos {R : Type*} [Zero R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hRank : A.HasFullStructuralRank) (hn : 0 < n) : 0 < A.nnz :=
  lt_of_lt_of_le hn (HasFullStructuralRank.le_nnz hRank)

/-- End-to-end DA-CSR bandwidth-to-Roofline SpMV speedup over any semiring `R`: for an `n × n`
matrix `A` with full structural rank, `2 ^ (bCand - 1) < n ≤ 2 ^ (bBase - 1)` (`1 ≤ bCand`,
`1 ≤ bBase`), a permutation `σ` with `(A.submatrix σ σ).rectBandwidth < 2 ^ (bCand - 1)`, inner
index byte widths `sIIdxCand < sIIdxBase`, and `tDACSR, tCSR > 0` saturating bandwidth `B > 0`:
1. `A.submatrix σ σ` preserves `nnz` (`0 < nnz`), full structural rank, and linear systems;
2. `toStrictCSR` fits `bBase`-bit and overflows `bCand`-bit signed column indices, while
   `toStrictDACSR` fits `bCand`-bit signed diagonal offsets;
3. `spmvShifted` is exact on all rows and `toStrictDACSR` matches `toStrictCSR` SpMV FLOP work;
4. matrix-only and full-SpMV byte traffics strictly decrease with savings
   `A.nnz * (sIIdxBase - sIIdxCand)`; and
5. `tDACSR < tCSR`, `1 < spmvRelPerf n A.nnz tDACSR tCSR`, and relative SpMV performance equals the
   inverse full-SpMV traffic ratio. -/
theorem dacsr_spmv_roofline_speedup_of_perm_bandwidth_lt
    {R : Type*} [Semiring R] {n bCand bBase sOIdx sIIdxCand sIIdxBase sScalar sX sY : ℕ}
    {B tDACSR tCSR : ℝ} (A : Matrix (Fin n) (Fin n) R) (σ : Equiv.Perm (Fin n))
    (hRank : A.HasFullStructuralRank) (hbCand : 1 ≤ bCand) (hbBase : 1 ≤ bBase)
    (hbw : (A.submatrix σ σ).rectBandwidth < 2 ^ (bCand - 1))
    (hn_gt : 2 ^ (bCand - 1) < n) (hn_le : n ≤ 2 ^ (bBase - 1)) (hsIIdx : sIIdxCand < sIIdxBase)
    (hB : 0 < B) (htDACSR : 0 < tDACSR) (htCSR : 0 < tCSR)
    (hsatDACSR : spmvThroughput
      ((toStrictDACSR (A.submatrix σ σ)).spmvTotalTraffic sOIdx sIIdxCand sScalar sX sY)
      tDACSR = B)
    (hsatCSR : spmvThroughput
      (StrictCSR.spmvTotalTraffic (A.submatrix σ σ).toStrictCSR sOIdx sIIdxBase sScalar sX sY)
      tCSR = B) :
    ((A.submatrix σ σ).nnz = A.nnz ∧ 0 < (A.submatrix σ σ).nnz ∧
      (A.submatrix σ σ).HasFullStructuralRank ∧
      (∀ x rhs : Fin n → R, (A.submatrix σ σ) *ᵥ (x ∘ σ) = rhs ∘ σ ↔ A *ᵥ x = rhs)) ∧
    ((∀ i : Fin (A.submatrix σ σ).toStrictCSR.nnz,
        MemSignedTwosComp bBase ((A.submatrix σ σ).toStrictCSR.csr.colids i : ℤ)) ∧
      ¬ (∀ i : Fin (A.submatrix σ σ).toStrictCSR.nnz,
          MemSignedTwosComp bCand ((A.submatrix σ σ).toStrictCSR.csr.colids i : ℤ)) ∧
      (∀ i : Fin (toStrictDACSR (A.submatrix σ σ)).nnz,
        MemSignedTwosComp bCand ((toStrictDACSR (A.submatrix σ σ)).dacsr.dcolids i))) ∧
    ((∀ (α : R) (x : Fin n → R) (β : R) (y : Fin n → R) (r : Fin n),
        (toStrictDACSR (A.submatrix σ σ)).dacsr.spmvShifted α x β y r =
          some ((α • ((A.submatrix σ σ) *ᵥ x) + β • y) r)) ∧
      (toStrictDACSR (A.submatrix σ σ)).spmvWork =
        StrictCSR.spmvWork (A.submatrix σ σ).toStrictCSR) ∧
    ((toStrictDACSR (A.submatrix σ σ)).byteTraffic sOIdx sIIdxCand sScalar <
        StrictCSR.byteTraffic (A.submatrix σ σ).toStrictCSR sOIdx sIIdxBase sScalar ∧
      StrictCSR.byteTraffic (A.submatrix σ σ).toStrictCSR sOIdx sIIdxBase sScalar -
        (toStrictDACSR (A.submatrix σ σ)).byteTraffic sOIdx sIIdxCand sScalar =
          A.nnz * (sIIdxBase - sIIdxCand) ∧
      (toStrictDACSR (A.submatrix σ σ)).spmvTotalTraffic sOIdx sIIdxCand sScalar sX sY <
        StrictCSR.spmvTotalTraffic (A.submatrix σ σ).toStrictCSR sOIdx sIIdxBase sScalar sX sY ∧
      StrictCSR.spmvTotalTraffic (A.submatrix σ σ).toStrictCSR sOIdx sIIdxBase sScalar sX sY -
        (toStrictDACSR (A.submatrix σ σ)).spmvTotalTraffic sOIdx sIIdxCand sScalar sX sY =
          A.nnz * (sIIdxBase - sIIdxCand)) ∧
    (tDACSR < tCSR ∧ 1 < spmvRelPerf n A.nnz tDACSR tCSR ∧
      spmvRelPerf n A.nnz tDACSR tCSR =
        (StrictCSR.spmvTotalTraffic (A.submatrix σ σ).toStrictCSR
          sOIdx sIIdxBase sScalar sX sY : ℝ) /
          ((toStrictDACSR (A.submatrix σ σ)).spmvTotalTraffic
            sOIdx sIIdxCand sScalar sX sY : ℝ)) := by
  have hn : 0 < n := lt_trans (Nat.two_pow_pos (bCand - 1)) hn_gt
  have hnnz_A : 0 < A.nnz := HasFullStructuralRank.nnz_pos hRank hn
  obtain ⟨hnnz_eq, hrank_iff, hsys, hdacsr_bits⟩ :=
    perm_preserves_nnz_structuralRank_and_reduces_dacsr_bitwidth A σ hbCand hbw
  have hRank' : (A.submatrix σ σ).HasFullStructuralRank := hrank_iff.mpr hRank
  have hcsr_base :=
    (HasFullStructuralRank.forall_toStrictCSR_colids_memSignedTwosComp_iff hRank' hbBase).mpr hn_le
  have hcsr_not_cand : ¬ (∀ i : Fin (A.submatrix σ σ).toStrictCSR.nnz,
      MemSignedTwosComp bCand ((A.submatrix σ σ).toStrictCSR.csr.colids i : ℤ)) := by
    rw [HasFullStructuralRank.forall_toStrictCSR_colids_memSignedTwosComp_iff hRank' hbCand]
    exact not_le_of_gt hn_gt
  have hshifted : ∀ (α : R) (x : Fin n → R) (β : R) (y : Fin n → R) (r : Fin n),
      (toStrictDACSR (A.submatrix σ σ)).dacsr.spmvShifted α x β y r =
        some ((α • ((A.submatrix σ σ) *ᵥ x) + β • y) r) := fun α x β y r ↦ by
    rw [(toStrictDACSR (A.submatrix σ σ)).dacsr.spmvShifted_apply_eq_some,
      ← StrictDACSR.toMatrix_def, toStrictDACSR_toMatrix]
  have hbtD : (toStrictDACSR (A.submatrix σ σ)).byteTraffic sOIdx sIIdxCand sScalar =
      matrixTraffic n A.nnz sOIdx sIIdxCand sScalar := by rw [toStrictDACSR_byteTraffic, hnnz_eq]
  have hbtC : StrictCSR.byteTraffic (A.submatrix σ σ).toStrictCSR sOIdx sIIdxBase sScalar =
      matrixTraffic n A.nnz sOIdx sIIdxBase sScalar := by rw [toStrictCSR_byteTraffic, hnnz_eq]
  have htotD : (toStrictDACSR (A.submatrix σ σ)).spmvTotalTraffic sOIdx sIIdxCand sScalar sX sY =
      spmvTotalTraffic n n A.nnz sOIdx sIIdxCand sScalar sX sY := by
    rw [toStrictDACSR_spmvTotalTraffic, hnnz_eq]
  have htotC :
      StrictCSR.spmvTotalTraffic (A.submatrix σ σ).toStrictCSR sOIdx sIIdxBase sScalar sX sY =
      spmvTotalTraffic n n A.nnz sOIdx sIIdxBase sScalar sX sY := by
    rw [StrictCSR.spmvTotalTraffic_eq, toStrictCSR_nnz, hnnz_eq]
  have htot_lt :
      (toStrictDACSR (A.submatrix σ σ)).spmvTotalTraffic sOIdx sIIdxCand sScalar sX sY <
        StrictCSR.spmvTotalTraffic (A.submatrix σ σ).toStrictCSR sOIdx sIIdxBase sScalar sX sY := by
    rw [htotD, htotC]; exact (spmvTotalTraffic_strict_lt_of_iindex_lt hnnz_A hsIIdx).1
  have hW : 0 < spmvWork n A.nnz := spmvWork_pos_iff.mpr (Or.inl hn)
  rw [spmvThroughput_def] at hsatDACSR hsatCSR
  have hratio : spmvRelPerf n A.nnz tDACSR tCSR =
      (StrictCSR.spmvTotalTraffic (A.submatrix σ σ).toStrictCSR
        sOIdx sIIdxBase sScalar sX sY : ℝ) /
        ((toStrictDACSR (A.submatrix σ σ)).spmvTotalTraffic sOIdx sIIdxCand sScalar sX sY : ℝ) := by
    rw [spmvRelPerf_def, spmvPerf_def, spmvPerf_def]
    exact memory_bound_perf_ratio (Nat.cast_pos.mpr hW) hB htDACSR htCSR hsatDACSR hsatCSR
  have hrel_gt : 1 < spmvRelPerf n A.nnz tDACSR tCSR := by
    rw [spmvRelPerf_def, spmvPerf_def, spmvPerf_def]
    exact (memory_bound_speedup_gt_one_iff_traffic_lt (Nat.cast_pos.mpr hW) hB htDACSR htCSR
      hsatDACSR hsatCSR).mp (Nat.cast_lt.mpr htot_lt)
  have ht_lt : tDACSR < tCSR := by
    rw [spmvRelPerf_def] at hrel_gt; exact (one_lt_spmvPerf_div_iff hW htDACSR htCSR).mp hrel_gt
  exact ⟨⟨hnnz_eq, hnnz_eq.symm ▸ hnnz_A, hRank', hsys⟩, ⟨hcsr_base, hcsr_not_cand, hdacsr_bits⟩,
    ⟨hshifted, toStrictDACSR_spmvWork_eq_toStrictCSR (A.submatrix σ σ)⟩,
    ⟨by rw [hbtD, hbtC]; exact matrixTraffic_strict_lt_of_iindex_lt hnnz_A hsIIdx,
      by rw [hbtD, hbtC]; exact matrixTraffic_sub_of_iindex_le hsIIdx.le, htot_lt,
      by rw [htotD, htotC]; exact spmvTotalTraffic_sub_of_iindex_le hsIIdx.le⟩,
    ⟨ht_lt, hrel_gt, hratio⟩⟩

/-- Purely symbolic intended-domain non-vacuity witness on the `40,000 × 40,000` real tridiagonal
matrix `T` (`T_{ij} = 1` when `|j - i| ≤ 1`, else `0`): jointly establishes symmetry, full
structural rank, positive nonzero count, rectangular bandwidth `1`, strict scalar savings over
dense-diagonal DIA storage (`T.nnz < diaScalarSlots T`), 16-bit column-index overflow in plain CSR,
32-bit column-index representability in CSR, 16-bit diagonal-offset representability in DA-CSR, and
strict memory-bound Roofline SpMV speedup at byte widths `(4, 2, 8, 8, 8)` vs `(4, 4, 8, 8, 8)`. -/
theorem exists_real_banded_40000_dacsr_roofline_witness :
    let T : Matrix (Fin 40000) (Fin 40000) ℝ :=
      Matrix.of fun i j ↦ if Int.natAbs ((j : ℤ) - (i : ℤ)) ≤ 1 then 1 else 0
    ∃ tDACSR tCSR : ℝ,
      T.IsSymm ∧ T.HasFullStructuralRank ∧ 0 < T.nnz ∧ T.rectBandwidth = 1 ∧
      T.nnz < diaScalarSlots T ∧
      ¬ (∀ i : Fin T.toStrictCSR.nnz, MemSignedTwosComp 16 (T.toStrictCSR.csr.colids i : ℤ)) ∧
      (∀ i : Fin T.toStrictCSR.nnz, MemSignedTwosComp 32 (T.toStrictCSR.csr.colids i : ℤ)) ∧
      (∀ i : Fin (toStrictDACSR T).nnz,
        MemSignedTwosComp 16 ((toStrictDACSR T).dacsr.dcolids i)) ∧
      0 < tDACSR ∧ tDACSR < tCSR ∧
      spmvThroughput ((toStrictDACSR T).spmvTotalTraffic 4 2 8 8 8) tDACSR = 1 ∧
      spmvThroughput (StrictCSR.spmvTotalTraffic T.toStrictCSR 4 4 8 8 8) tCSR = 1 ∧
      1 < spmvRelPerf 40000 T.nnz tDACSR tCSR := by
  intro T
  have hSymm : T.IsSymm := by
    ext i j; simp only [T, transpose_apply, of_apply]
    have hneg : Int.natAbs ((i : ℤ) - (j : ℤ)) = Int.natAbs ((j : ℤ) - (i : ℤ)) := by
      rw [← Int.natAbs_neg, neg_sub]
    rw [hneg]
  have hRank : T.HasFullStructuralRank := by
    rw [hasFullStructuralRank_def]; exact ⟨1, fun i ↦ by simp [T]⟩
  let i0 : Fin 40000 := ⟨0, by norm_num⟩
  let i1 : Fin 40000 := ⟨1, by norm_num⟩
  have h01 : T i0 i1 ≠ 0 := by simp [T, i0, i1]
  have hbw : T.rectBandwidth = 1 := by
    refine le_antisymm ?_ (by simpa [i0, i1] using natAbs_sub_le_rectBandwidth_of_ne_zero h01)
    rw [← hasRectBandwidth_iff_rectBandwidth_le, hasRectBandwidth_def]
    intro r c hgt; simp only [T, of_apply, ite_eq_right_iff]
    exact fun hle ↦ absurd hle (not_le_of_gt hgt)
  have hdia : T.nnz < diaScalarSlots T :=
    nnz_lt_diaScalarSlots_of_exists_offDiag_ne_zero ⟨i0, i1, by simp [i0, i1], h01⟩
  have hnnz : 0 < T.nnz := HasFullStructuralRank.nnz_pos hRank (by norm_num)
  let tDACSR : ℝ := ((toStrictDACSR T).spmvTotalTraffic 4 2 8 8 8 : ℝ)
  let tCSR : ℝ := (StrictCSR.spmvTotalTraffic T.toStrictCSR 4 4 8 8 8 : ℝ)
  have htDACSR : 0 < tDACSR := Nat.cast_pos.mpr <| by
    rw [toStrictDACSR_spmvTotalTraffic, spmvTotalTraffic_def]
    exact Nat.add_pos_left (Nat.add_pos_left (matrixTraffic_pos hnnz (by norm_num)) _) _
  have htCSR : 0 < tCSR := Nat.cast_pos.mpr <| by
    rw [StrictCSR.spmvTotalTraffic_eq, toStrictCSR_nnz, spmvTotalTraffic_def]
    exact Nat.add_pos_left (Nat.add_pos_left (matrixTraffic_pos hnnz (by norm_num)) _) _
  have hsatD : spmvThroughput ((toStrictDACSR T).spmvTotalTraffic 4 2 8 8 8) tDACSR = 1 := by
    rw [spmvThroughput_def, opThroughput_def]; exact div_self htDACSR.ne'
  have hsatC : spmvThroughput (StrictCSR.spmvTotalTraffic T.toStrictCSR 4 4 8 8 8) tCSR = 1 := by
    rw [spmvThroughput_def, opThroughput_def]; exact div_self htCSR.ne'
  have hsub_id : T.submatrix (1 : Equiv.Perm (Fin 40000)) (1 : Equiv.Perm (Fin 40000)) = T := by
    ext i j; rfl
  have hmain := dacsr_spmv_roofline_speedup_of_perm_bandwidth_lt T 1 hRank
    (bCand := 16) (bBase := 32) (sOIdx := 4) (sIIdxCand := 2) (sIIdxBase := 4)
    (sScalar := 8) (sX := 8) (sY := 8) (B := 1) (tDACSR := tDACSR) (tCSR := tCSR)
    (by norm_num) (by norm_num) (by rw [hsub_id, hbw]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one htDACSR htCSR (by rwa [hsub_id]) (by rwa [hsub_id])
  simp only [hsub_id] at hmain
  exact ⟨tDACSR, tCSR, hSymm, hRank, hnnz, hbw, hdia,
    hmain.2.1.2.1, hmain.2.1.1, hmain.2.1.2.2,
    htDACSR, hmain.2.2.2.2.1, hsatD, hsatC, hmain.2.2.2.2.2.1⟩

end EndToEndRoofline

end Papers.arxiv_2307_06305
