/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from: Shikui Shang, "The unimodular equivalence of sublattices in an n-dimensional
   lattice", arXiv:2310.12519 (2023-10-19), https://arxiv.org/abs/2310.12519. Copyright (c)
   2023 Shikui Shang (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import Papers.arxiv_2310_12519.SmallDim

import TauCeti.LinearAlgebra.Matrix.InvariantFactor

/-!
# Dimension Descent and Prime-Power Invariant-Factor Criterion

This module formalizes the geometric and matrix dimension-descent foundations of Section 4 of
`arXiv:2310.12519v1` (lines 303–363):

1. **Block decomposition of row-HNF matrices and minor determinant GCD recurrence**: decomposes an
   $(n + 1) \times (n + 1)$ upper-block matrix $H$ into $(h_1, r, H')$ and $H''$, establishes the
   bijection between $H'$-reduced integer vectors and $\mathbb{Z}^n / \mathrm{rowLattice}(H')$,
   proves row-lattice invariance of `Matrix.minorGcdAt`, and proves
   $D_k(H) = \gcd(h_1 D_{k-1}(H'), D_k(H''))$.
2. **Geometric dimension descent and vector adjunction**: constructs $\Lambda_{n-1}$,
   $\Lambda^*(b)$, $\Lambda^*_{n-1} = \Lambda^* \cap \Lambda_{n-1}$, $h_1(\Lambda^*)$, and
   $b_1^\star(\Lambda^*)$, proving the uniqueness criterion and quotient-fiber bijection for
   sublattice descent.
3. **Prime-power invariant-factor descent criterion**: characterizes
   $\Lambda^* \in \mathcal{S}_\alpha(p)$ via $\Lambda^*_{n-1} \in \mathcal{S}_\beta(p)$,
   $\Lambda^*_{n-1}(b_1^\star) \in \mathcal{S}_\gamma(p)$, and equations `(4.1)`–`(4.2)`.

The quotient-group valuation parameters $(\delta_i, \eta_k, k_0)$, the recursive counting formula
`(4.5)`, and the polynomiality of $f_\alpha(p)$ in $p$ are established in
`Papers.arxiv_2310_12519.Recurrence`.

## Main declarations

* `Matrix.tailBlock`, `Matrix.dropColZero`, `Matrix.headRowTail`, `Matrix.consRowHNFBlock`,
  `Matrix.ReducedVecSet`, `Matrix.reducedVecEquivQuotient`, `Matrix.hnfSetHeadEquivSigmaReduced`,
  `Matrix.hnfSetHeadEquivSigma`, `Matrix.minorGcdAt_dvd_of_rowLattice_le`,
  `Matrix.minorGcdAt_eq_of_rowLattice_eq`, `Matrix.minorGcdAt_of_col_zero`,
  `Matrix.IsRowHNF.minorGcdAt_eq_gcd`.
* `ZLattice.Sublattice.adjoinVec`, `ZLattice.tailSubspace`, `ZLattice.tailSubmodule`,
  `ZLattice.tailLattice`, `ZLattice.tailBasis`, `ZLattice.Sublattice.tailDescent`,
  `ZLattice.Sublattice.headStep`, `ZLattice.Sublattice.headLift`, `ZLattice.Sublattice.headVec`,
  `ZLattice.Sublattice.toSubmodule_eq_inf_tail_sup_headVec`,
  `ZLattice.Sublattice.eq_iff_of_head_decomp`,
  `ZLattice.Sublattice.eq_iff_tailDescent_and_headStep_and_sub_mem`,
  `ZLattice.Sublattice.eq_iff_tailDescent_and_headStep_and_quotient_eq`,
  `ZLattice.sublatticeHeadEquivSigma`.
* `ZLattice.finrank_eq_of_basis`, `ZLattice.IsRowHNF.invariantFactor_eq_prime_pow_iff`,
  `ZLattice.Sublattice.mem_primePowerClass_iff_of_tail_adjoin`,
  `ZLattice.Sublattice.mem_primePowerClass_iff_exists_tail_adjoin`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 303–363):
* Geometric descent and Lemma `\label{lem:4.2}` (lines 307–318): `ZLattice.tailLattice`,
  `ZLattice.Sublattice.tailDescent`, `ZLattice.Sublattice.headStep`,
  `ZLattice.Sublattice.headLift`, `ZLattice.Sublattice.headVec`,
  `ZLattice.Sublattice.toSubmodule_eq_inf_tail_sup_headVec`,
  `ZLattice.Sublattice.eq_iff_of_head_decomp`,
  `ZLattice.Sublattice.eq_iff_tailDescent_and_headStep_and_sub_mem`,
  `ZLattice.Sublattice.eq_iff_tailDescent_and_headStep_and_quotient_eq`,
  `ZLattice.sublatticeHeadEquivSigma`.
* Lemma `\label{lem:4.1}` and vector adjunction (lines 321–350): `Matrix.tailBlock`,
  `Matrix.dropColZero`, `Matrix.minorGcdAt_of_col_zero`, `Matrix.IsRowHNF.minorGcdAt_eq_gcd`,
  `ZLattice.Sublattice.adjoinVec`.
* Theorem `\label{thm:4.1}` and `(4.1)`–`(4.2)` (lines 352–363):
  `ZLattice.IsRowHNF.invariantFactor_eq_prime_pow_iff`,
  `ZLattice.Sublattice.mem_primePowerClass_iff_of_tail_adjoin`,
  `ZLattice.Sublattice.mem_primePowerClass_iff_exists_tail_adjoin`.
-/

@[expose] public section

namespace Papers.arxiv_2310_12519

open Finset
open scoped _root_.Matrix

namespace Matrix
open _root_.Matrix

/-! ## Block Decomposition of Row-HNF Matrices and Minor Determinant GCD Recurrence -/

section BlockDecomp

variable {n : ℕ}

/-- The bottom-right `n × n` submatrix `H'` of an `(n + 1) × (n + 1)` matrix `H`. -/
def tailBlock (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  H.submatrix Fin.succ Fin.succ

theorem tailBlock_def (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    (Matrix.tailBlock H) = H.submatrix Fin.succ Fin.succ := rfl

@[simp] theorem tailBlock_apply (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (i j : Fin n) :
    (Matrix.tailBlock H) i j = H i.succ j.succ := rfl

/-- The `(n + 1) × n` matrix `H''` obtained by deleting column `0` from `H`. -/
def dropColZero (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : Matrix (Fin (n + 1)) (Fin n) ℤ :=
  H.submatrix id Fin.succ

theorem dropColZero_def (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    (Matrix.dropColZero H) = H.submatrix id Fin.succ := rfl

@[simp] theorem dropColZero_apply (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (i : Fin (n + 1)) (j : Fin n) : (Matrix.dropColZero H) i j = H i j.succ := rfl

/-- The length-`n` tail `(H 0 1, …, H 0 n)` of row `0` of `H`. -/
def headRowTail (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : Fin n → ℤ := fun j ↦ H 0 j.succ

theorem headRowTail_def (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    (Matrix.headRowTail H) = fun j ↦ H 0 j.succ := rfl

@[simp] theorem headRowTail_apply (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (j : Fin n) :
    (Matrix.headRowTail H) j = H 0 j.succ := rfl

/-- Assemble an `(n + 1) × (n + 1)` upper-block integer matrix from `(h₁, r, H')`. -/
def consRowHNFBlock (h₁ : ℤ) (r : Fin n → ℤ) (H' : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons h₁ r) fun i ↦ Fin.cons 0 (H' i))

theorem consRowHNFBlock_def (h₁ : ℤ) (r : Fin n → ℤ) (H' : Matrix (Fin n) (Fin n) ℤ) :
    consRowHNFBlock h₁ r H' = Matrix.of (Fin.cons (Fin.cons h₁ r) fun i ↦ Fin.cons 0 (H' i)) := rfl

@[simp] theorem consRowHNFBlock_zero_zero (h₁ : ℤ) (r : Fin n → ℤ) (H' : Matrix (Fin n) (Fin n) ℤ) :
    consRowHNFBlock h₁ r H' 0 0 = h₁ := rfl

@[simp] theorem consRowHNFBlock_zero_succ (h₁ : ℤ) (r : Fin n → ℤ) (H' : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n) : consRowHNFBlock h₁ r H' 0 j.succ = r j := rfl

@[simp] theorem consRowHNFBlock_succ_zero (h₁ : ℤ) (r : Fin n → ℤ) (H' : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) : consRowHNFBlock h₁ r H' i.succ 0 = 0 := rfl

@[simp] theorem consRowHNFBlock_succ_succ (h₁ : ℤ) (r : Fin n → ℤ) (H' : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) : consRowHNFBlock h₁ r H' i.succ j.succ = H' i j := rfl

@[simp] theorem tailBlock_consRowHNFBlock (h₁ : ℤ) (r : Fin n → ℤ) (H' : Matrix (Fin n) (Fin n) ℤ) :
    (Matrix.tailBlock (consRowHNFBlock h₁ r H')) = H' := by ext; rfl

@[simp] theorem headRowTail_consRowHNFBlock (h₁ : ℤ) (r : Fin n → ℤ)
    (H' : Matrix (Fin n) (Fin n) ℤ) : (Matrix.headRowTail (consRowHNFBlock h₁ r H')) = r := by
      ext; rfl

/-- Reconstruct `H` from `(H 0 0, H.headRowTail, H.tailBlock)` when column `0` vanishes below `0`.
-/
theorem consRowHNFBlock_eq_self {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hcol : ∀ i : Fin n, H i.succ 0 = 0) :
    consRowHNFBlock (H 0 0) (Matrix.headRowTail H) (Matrix.tailBlock H) = H := by
  ext i j
  exact Fin.cases (Fin.cases rfl (fun _ ↦ rfl) j)
    (fun i' ↦ Fin.cases (hcol i').symm (fun _ ↦ rfl) j) i

/-- Determinant factorization `H.det = H 0 0 * H.tailBlock.det` when `∀ i, H i.succ 0 = 0`. -/
theorem det_of_col_zero {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hcol : ∀ i : Fin n, H i.succ 0 = 0) : H.det = H 0 0 * (Matrix.tailBlock H).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]; simp [hcol, tailBlock_def]

@[simp] theorem det_consRowHNFBlock (h₁ : ℤ) (r : Fin n → ℤ) (H' : Matrix (Fin n) (Fin n) ℤ) :
    (consRowHNFBlock h₁ r H').det = h₁ * H'.det := det_of_col_zero fun _ ↦ rfl

/-- Block characterization of `Matrix.IsRowHNF` on `consRowHNFBlock h₁ r H'`. -/
theorem isRowHNF_consRowHNFBlock_iff {h₁ : ℤ} {r : Fin n → ℤ}
    {H' : Matrix (Fin n) (Fin n) ℤ} :
    (Matrix.IsRowHNF (consRowHNFBlock h₁ r H')) ↔
      0 < h₁ ∧ (Matrix.IsRowHNF H') ∧ ∀ j : Fin n, 0 ≤ r j ∧ r j < H' j j := by
  rw [isRowHNF_iff, isRowHNF_iff]
  constructor
  · rintro ⟨htri, hdiag, hnonneg, hlt⟩
    refine ⟨by simpa using hdiag 0, ⟨fun i j hij ↦ ?_, fun i ↦ by simpa using hdiag i.succ,
      fun i j hij ↦ by simpa using hnonneg i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij),
      fun i j hij ↦ by simpa using hlt i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)⟩,
      fun j ↦ ⟨by simpa using hnonneg 0 j.succ (Fin.succ_pos j),
        by simpa using hlt 0 j.succ (Fin.succ_pos j)⟩⟩
    exact htri (OrderDual.toDual_lt_toDual.mpr
      (Fin.succ_lt_succ_iff.mpr (OrderDual.toDual_lt_toDual.mp hij)))
  · rintro ⟨hh₁, ⟨htri, hdiag, hnonneg, hlt⟩, hr⟩
    refine ⟨fun i j hij ↦ ?_, fun i ↦ Fin.cases hh₁ hdiag i, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · have hji : j < i := OrderDual.toDual_lt_toDual.mp hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · exact absurd hji (Fin.not_lt_zero j)
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · rfl
        · exact htri (OrderDual.toDual_lt_toDual.mpr (Fin.succ_lt_succ_iff.mp hji))
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact absurd hij (lt_irrefl 0)
      · exact (hr j').1
      · exact absurd hij (Fin.not_lt_zero _)
      · exact hnonneg i' j' (Fin.succ_lt_succ_iff.mp hij)
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact absurd hij (lt_irrefl 0)
      · exact (hr j').2
      · exact absurd hij (Fin.not_lt_zero _)
      · exact hlt i' j' (Fin.succ_lt_succ_iff.mp hij)

/-- The bottom-right block of a row-HNF matrix is itself in row-HNF. -/
theorem IsRowHNF.tailBlock {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hH : (Matrix.IsRowHNF H)) :
    (Matrix.IsRowHNF (Matrix.tailBlock H)) := by
  have hrec := consRowHNFBlock_eq_self (H := H) fun i ↦
    (Matrix.IsRowHNF.isUpperTriangular hH) (OrderDual.toDual_lt_toDual.mpr (Fin.succ_pos i))
  exact (isRowHNF_consRowHNFBlock_iff.mp (hrec.symm ▸ hH)).2.1

/-- Vector-matrix product formula against `consRowHNFBlock h₁ r H'`. -/
theorem vecMul_consRowHNFBlock (c : Fin (n + 1) → ℤ) (h₁ : ℤ) (r : Fin n → ℤ)
    (H' : Matrix (Fin n) (Fin n) ℤ) :
    c ᵥ* consRowHNFBlock h₁ r H' =
      Fin.cons (c 0 * h₁) (c 0 • r + (fun i ↦ c i.succ) ᵥ* H') := by
  ext j; exact Fin.cases (by simp [vecMul, dotProduct, Fin.sum_univ_succ])
    (fun _ ↦ by simp [vecMul, dotProduct, Fin.sum_univ_succ]) j

/-- Tail vectors `Fin.cons 0 w` lie in `H.rowLattice` iff `w ∈ H.tailBlock.rowLattice`. -/
theorem cons_zero_mem_rowLattice_iff {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hcol : ∀ i : Fin n, H i.succ 0 = 0) (hh₀ : H 0 0 ≠ 0) (w : Fin n → ℤ) :
    Fin.cons 0 w ∈ (Matrix.rowLattice H) ↔ w ∈ (Matrix.rowLattice (Matrix.tailBlock H)) := by
  conv_lhs => rw [← consRowHNFBlock_eq_self hcol]
  simp only [mem_rowLattice_iff, vecMul_consRowHNFBlock]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c', hc'⟩ ↦ ⟨Fin.cons 0 c', ?_⟩⟩
  · have hc0 : c 0 = 0 := (mul_eq_zero.mp (by simpa using congrFun hc 0)).resolve_right hh₀
    exact ⟨fun i ↦ c i.succ, funext fun j ↦ by simpa [hc0] using congrFun hc j.succ⟩
  · ext j; exact Fin.cases (by simp) (fun j' ↦ by simpa using congrFun hc' j') j

/-- The row lattice of `H.dropColZero` equals `H.tailBlock.rowLattice ⊔ span ℤ {H.headRowTail}`. -/
theorem rowLattice_dropColZero (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    (Matrix.rowLattice (Matrix.dropColZero H)) = (Matrix.rowLattice
      (Matrix.tailBlock H)) ⊔ Submodule.span ℤ {(Matrix.headRowTail H)} := by
  apply le_antisymm
  · intro w hw; obtain ⟨c, rfl⟩ := (mem_rowLattice_iff (Matrix.dropColZero H) w).mp hw
    have hsplit : c ᵥ* (Matrix.dropColZero H) =
        (fun i ↦ c i.succ) ᵥ* (Matrix.tailBlock H) + c 0 • (Matrix.headRowTail H) := by
      ext j; simp [vecMul, dotProduct, Fin.sum_univ_succ, add_comm]
    rw [hsplit]
    exact Submodule.add_mem_sup ((mem_rowLattice_iff _ _).mpr ⟨fun i ↦ c i.succ, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨c 0, rfl⟩)
  · refine sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · intro w hw; obtain ⟨c', rfl⟩ := (mem_rowLattice_iff (Matrix.tailBlock H) w).mp hw
      exact (mem_rowLattice_iff (Matrix.dropColZero H) _).mpr
        ⟨Fin.cons 0 c', by ext j; simp [vecMul, dotProduct, Fin.sum_univ_succ]⟩
    · exact (mem_rowLattice_iff (Matrix.dropColZero H) _).mpr
        ⟨Fin.cons 1 0, by ext j; simp [vecMul, dotProduct, Fin.sum_univ_succ]⟩

end BlockDecomp

section ReducedVec

variable {n : ℕ}

/-- The box of integer vectors `r : Fin n → ℤ` reduced modulo `H'`, i.e. `0 ≤ r j < H' j j`. -/
def ReducedVecSet (H' : Matrix (Fin n) (Fin n) ℤ) : Type :=
  {r : Fin n → ℤ // ∀ j : Fin n, 0 ≤ r j ∧ r j < H' j j}

namespace ReducedVecSet

theorem def_eq (H' : Matrix (Fin n) (Fin n) ℤ) :
    ReducedVecSet H' = {r : Fin n → ℤ // ∀ j : Fin n, 0 ≤ r j ∧ r j < H' j j} := rfl

@[ext] theorem ext {H' : Matrix (Fin n) (Fin n) ℤ} {r₁ r₂ : ReducedVecSet H'} (h : r₁.1 = r₂.1) :
    r₁ = r₂ := Subtype.ext h

/-- Bijection between `ReducedVecSet H'` and `∀ j : Fin n, Fin (H' j j).toNat`. -/
def equivPiFin {H' : Matrix (Fin n) (Fin n) ℤ} (hpos : ∀ j : Fin n, 0 < H' j j) :
    ReducedVecSet H' ≃ ∀ j : Fin n, Fin (H' j j).toNat where
  toFun r j := ⟨(r.1 j).toNat, by have ⟨h0, hlt⟩ := r.2 j; have := hpos j; omega⟩
  invFun f := ⟨fun j ↦ ((f j).1 : ℤ), fun j ↦ ⟨Nat.cast_nonneg _, by
    have hlt := (f j).isLt; zify at hlt; rwa [Int.toNat_of_nonneg (hpos j).le] at hlt⟩⟩
  left_inv r := ext <| funext fun j ↦ Int.toNat_of_nonneg (r.2 j).1
  right_inv f := funext fun j ↦ Fin.ext (by simp)

/-- Decidable equality on `Matrix.ReducedVecSet H'`. -/
instance (H' : Matrix (Fin n) (Fin n) ℤ) : DecidableEq (ReducedVecSet H') :=
  inferInstanceAs (DecidableEq {r : Fin n → ℤ // ∀ j : Fin n, 0 ≤ r j ∧ r j < H' j j})

end ReducedVecSet

/-- When `H'.IsRowHNF`, `ReducedVecSet H'` projects bijectively onto `(Fin n → ℤ) ⧸ H'.rowLattice`.
-/
noncomputable def reducedVecEquivQuotient {H' : Matrix (Fin n) (Fin
  n) ℤ} (hH' : (Matrix.IsRowHNF H')) :
    ReducedVecSet H' ≃ ((Fin n → ℤ) ⧸ (Matrix.rowLattice H')) := by
  let fR : Fintype (ReducedVecSet H') :=
    Fintype.ofEquiv _ (ReducedVecSet.equivPiFin (Matrix.IsRowHNF.diag_pos hH')).symm
  let _ : (Matrix.rowLattice H').toAddSubgroup.FiniteIndex :=
    finiteIndex_rowLattice_of_det_ne_zero (Matrix.IsRowHNF.det_ne_zero hH')
  have _ : Finite ((Fin n → ℤ) ⧸ (Matrix.rowLattice H')) :=
    AddSubgroup.finite_quotient_of_finiteIndex (H := (Matrix.rowLattice H').toAddSubgroup)
  let fQ : Fintype ((Fin n → ℤ) ⧸ (Matrix.rowLattice H')) := Fintype.ofFinite _
  let φ : ReducedVecSet H' → ((Fin n → ℤ) ⧸ (Matrix.rowLattice H')) :=
    fun r ↦ Submodule.Quotient.mk r.1
  have hinj : Function.Injective φ := fun r₁ r₂ hq ↦ by
    obtain ⟨c, hc⟩ :=
      (mem_rowLattice_iff H' _).mp ((Submodule.Quotient.eq (Matrix.rowLattice H')).mp hq)
    have hc_zero : ∀ (k : ℕ) (hk : k < n), c ⟨k, hk⟩ = 0 := fun k ↦ by
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        have hcoord : (c ᵥ* H') ⟨k, hk⟩ = c ⟨k, hk⟩ * H' ⟨k, hk⟩ ⟨k, hk⟩ := by
          simp only [vecMul, dotProduct]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨k, hk⟩)]
          suffices ∑ i ∈ Finset.univ.erase ⟨k, hk⟩, c i * H' i ⟨k, hk⟩ = 0 by rw [this, add_zero]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rcases lt_trichotomy i ⟨k, hk⟩ with hij | hij | hij
          · rw [ih i.1 hij i.isLt, zero_mul]
          · exact absurd hij (Finset.ne_of_mem_erase hi)
          · rw [(Matrix.IsRowHNF.isUpperTriangular hH') hij, mul_zero]
        have heq : c ⟨k, hk⟩ * H' ⟨k, hk⟩ ⟨k, hk⟩ = r₁.1 ⟨k, hk⟩ - r₂.1 ⟨k, hk⟩ :=
          hcoord.symm.trans (congrFun hc ⟨k, hk⟩)
        have ⟨h10, h1lt⟩ := r₁.2 ⟨k, hk⟩; have ⟨h20, h2lt⟩ := r₂.2 ⟨k, hk⟩
        have hdiag := (Matrix.IsRowHNF.diag_pos hH') ⟨k, hk⟩
        by_contra hcj
        rcases lt_or_gt_of_ne hcj with hneg | hpos
        · have hle : c ⟨k, hk⟩ * H' ⟨k, hk⟩ ⟨k, hk⟩ ≤ (-1) * H' ⟨k, hk⟩ ⟨k, hk⟩ :=
            Int.mul_le_mul_of_nonneg_right (by omega) hdiag.le
          linarith
        · have hge : 1 * H' ⟨k, hk⟩ ⟨k, hk⟩ ≤ c ⟨k, hk⟩ * H' ⟨k, hk⟩ ⟨k, hk⟩ :=
            Int.mul_le_mul_of_nonneg_right (by omega) hdiag.le
          linarith
    rw [show c = 0 from funext fun i ↦ hc_zero i.1 i.isLt, zero_vecMul] at hc
    exact ReducedVecSet.ext (sub_eq_zero.mp hc.symm)
  have hcard : @Fintype.card _ fR = @Fintype.card _ fQ := by
    rw [@Fintype.card_congr _ _ fR _ (ReducedVecSet.equivPiFin
      (Matrix.IsRowHNF.diag_pos hH')), Fintype.card_pi]
    simp only [Fintype.card_fin]
    have hprod : ∏ j : Fin n, (H' j j).toNat = H'.det.natAbs := Nat.cast_inj (R := ℤ) |>.mp <| by
      rw [Int.natCast_natAbs, abs_of_nonneg (Matrix.IsRowHNF.det_pos hH').le,
        (Matrix.IsRowHNF.det_eq_prod_diag hH')]
      push_cast; exact Finset.prod_congr rfl fun j _ ↦ Int.toNat_of_nonneg
        ((Matrix.IsRowHNF.diag_pos hH') j).le
    rw [hprod, ← index_rowLattice_eq_natAbs_det (Matrix.IsRowHNF.det_ne_zero hH')]
    have hidx : (Matrix.rowLattice H').toAddSubgroup.index = Nat.card ((Fin
      n → ℤ) ⧸ (Matrix.rowLattice H')) :=
      AddSubgroup.index_eq_card (Matrix.rowLattice H').toAddSubgroup
    exact hidx.trans (@Nat.card_eq_fintype_card _ fQ)
  exact Equiv.ofBijective φ ((@Fintype.bijective_iff_injective_and_card _ _ fR fQ φ).mpr
    ⟨hinj, hcard⟩)

@[simp] theorem reducedVecEquivQuotient_apply {H' : Matrix (Fin n) (Fin
  n) ℤ} (hH' : (Matrix.IsRowHNF H'))
    (r : ReducedVecSet H') : reducedVecEquivQuotient hH' r = Submodule.Quotient.mk r.1 := rfl

/-- Decomposition of `(n + 1) × (n + 1)` row-HNF matrices of determinant `m` and `(0, 0)`-entry
`h₁` into `H' ∈ HNFSet n (m / h₁)` and `r ∈ ReducedVecSet H'`. -/
def hnfSetHeadEquivSigmaReduced {n m h₁ : ℕ} (hh₁ : 0 < h₁) (hdvd : h₁ ∣ m) :
    {H : HNFSet (n + 1) m // H.1 0 0 = (h₁ : ℤ)} ≃
      Σ H' : HNFSet n (m / h₁), ReducedVecSet H'.1 where
  toFun H :=
    have hM : (Matrix.IsRowHNF H.1.1) := H.1.isRowHNF
    have hrec := consRowHNFBlock_eq_self (H := H.1.1) fun i ↦
      (Matrix.IsRowHNF.isUpperTriangular hM) (OrderDual.toDual_lt_toDual.mpr (Fin.succ_pos i))
    have hblk := (isRowHNF_consRowHNFBlock_iff (h₁ := H.1.1 0 0)
      (r := (Matrix.headRowTail H.1.1)) (H' := (Matrix.tailBlock H.1.1))).mp (by rwa [hrec])
    ⟨⟨(Matrix.tailBlock H.1.1), hblk.2.1, by
      have hdet : (h₁ : ℤ) * (Matrix.tailBlock H.1.1).det = (m : ℤ) := by
        have hd := det_of_col_zero (H := H.1.1) fun i ↦
          (Matrix.IsRowHNF.isUpperTriangular hM) (OrderDual.toDual_lt_toDual.mpr (Fin.succ_pos i))
        rw [H.2] at hd; exact hd.symm.trans H.1.det_eq
      obtain ⟨q, rfl⟩ := hdvd; rw [Nat.mul_div_cancel_left q hh₁]
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hh₁.ne') (by push_cast at hdet ⊢; exact hdet)⟩,
     ⟨(Matrix.headRowTail H.1.1), hblk.2.2⟩⟩
  invFun p :=
    ⟨⟨consRowHNFBlock h₁ p.2.1 p.1.1,
      isRowHNF_consRowHNFBlock_iff.mpr ⟨Nat.cast_pos.mpr hh₁, p.1.isRowHNF, p.2.2⟩, by
        rw [det_consRowHNFBlock, p.1.det_eq]; exact_mod_cast Nat.mul_div_cancel' hdvd⟩, rfl⟩
  left_inv := fun ⟨H₀, h0⟩ ↦ Subtype.ext <| HNFSet.ext <| by
    dsimp only; rw [← h0]
    exact consRowHNFBlock_eq_self fun i ↦
      (Matrix.IsRowHNF.isUpperTriangular H₀.isRowHNF) (OrderDual.toDual_lt_toDual.mpr
        (Fin.succ_pos i))
  right_inv := fun ⟨⟨_, _⟩, r⟩ ↦
    Sigma.ext (HNFSet.ext rfl) (heq_of_eq (ReducedVecSet.ext rfl))

/-- Quotient-fiber form of row-HNF dimension descent. -/
noncomputable def hnfSetHeadEquivSigma {n m h₁ : ℕ} (hh₁ : 0 < h₁) (hdvd : h₁ ∣ m) :
    {H : HNFSet (n + 1) m // H.1 0 0 = (h₁ : ℤ)} ≃
      Σ H' : HNFSet n (m / h₁), ((Fin n → ℤ) ⧸ (Matrix.rowLattice H'.1)) :=
  (hnfSetHeadEquivSigmaReduced hh₁ hdvd).trans
    (Equiv.sigmaCongrRight fun H' ↦ reducedVecEquivQuotient H'.isRowHNF)

end ReducedVec

section MinorGcdRecurrence

/-- If `M₁.rowLattice ≤ M₂.rowLattice`, then `M₂.minorGcdAt k ∣ M₁.minorGcdAt k`. -/
theorem minorGcdAt_dvd_of_rowLattice_le {m₁ m₂ n : ℕ}
    {M₁ : Matrix (Fin m₁) (Fin n) ℤ} {M₂ : Matrix (Fin m₂) (Fin n) ℤ}
    (hle : (Matrix.rowLattice M₁) ≤ (Matrix.rowLattice M₂)) (k : ℕ) : (Matrix.minorGcdAt M₂) k ∣
      (Matrix.minorGcdAt M₁) k := by
  have hrow : ∀ i : Fin m₁, ∃ c : Fin m₂ → ℤ, c ᵥ* M₂ = M₁ i := fun i ↦
    (mem_rowLattice_iff M₂ (M₁ i)).mp <| hle <|
      (mem_rowLattice_iff M₁ (M₁ i)).mpr ⟨Pi.single i 1, by ext j; simp⟩
  let P : Matrix (Fin m₁) (Fin m₂) ℤ := fun i ↦ (hrow i).choose
  have hPM : P * M₂ * (1 : Matrix (Fin n) (Fin n) ℤ) = M₁ := by
    rw [Matrix.mul_one]; ext i j; exact congrFun ((hrow i).choose_spec) j
  rw [← hPM, dvd_minorGcdAt_iff]
  exact fun f g ↦ Int.natCast_dvd.mp
    (Matrix.dvd_det_submatrix_mul_mul (fun f' g' ↦ (Matrix.minorGcdAt_dvd_det_submatrix M₂) f' g')
      P (1 : Matrix (Fin n) (Fin n) ℤ) f g)

/-- Rectangular integer matrices with equal row lattices have equal minor determinant gcds `D_k`. -/
theorem minorGcdAt_eq_of_rowLattice_eq {m₁ m₂ n : ℕ}
    {M₁ : Matrix (Fin m₁) (Fin n) ℤ} {M₂ : Matrix (Fin m₂) (Fin n) ℤ}
    (heq : (Matrix.rowLattice M₁) = (Matrix.rowLattice M₂)) (k : ℕ) : (Matrix.minorGcdAt M₁) k =
      (Matrix.minorGcdAt M₂) k :=
  Nat.dvd_antisymm (minorGcdAt_dvd_of_rowLattice_le heq.ge k)
    (minorGcdAt_dvd_of_rowLattice_le heq.le k)

private lemma finset_gcd_mul_left {α : Type*} (s : Finset α) (a : ℕ) (f : α → ℕ) :
    s.gcd (fun x ↦ a * f x) = a * s.gcd f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s _ ih =>
    rw [Finset.gcd_insert, Finset.gcd_insert, ih]; exact Nat.gcd_mul_left a (f x) (s.gcd f)

private lemma cons_zero_succ_emb {m n : ℕ} (f' : Fin m ↪ Fin n) :
    Function.Injective (Fin.cons (0 : Fin (n + 1)) (fun i ↦ (f' i).succ)) := by
  intro a₁ a₂ h
  rcases Fin.eq_zero_or_eq_succ a₁ with rfl | ⟨i₁, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ a₂ with rfl | ⟨i₂, rfl⟩
  · rfl
  · exact absurd h (Fin.succ_ne_zero _).symm
  · exact absurd h (Fin.succ_ne_zero _)
  · simp only [Fin.cons_succ] at h; exact congrArg Fin.succ (f'.injective (Fin.succ_inj.mp h))

/-- Minor determinant gcd recurrence when column `0` vanishes below row `0`: for `1 ≤ k`,
`D_k(H) = gcd(|H 0 0| * D_{k - 1}(H'), D_k(H''))`. -/
theorem minorGcdAt_of_col_zero {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hcol : ∀ i : Fin n, H i.succ 0 = 0) {k : ℕ} (hk : 1 ≤ k) :
    (Matrix.minorGcdAt H) k =
      Nat.gcd ((H 0 0).natAbs * (Matrix.minorGcdAt (Matrix.tailBlock H)) (k - 1))
        ((Matrix.minorGcdAt (Matrix.dropColZero H)) k) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  simp only [Nat.add_sub_cancel]
  refine Nat.dvd_antisymm (Nat.dvd_gcd ?_ ?_) ?_
  · rw [minorGcdAt_def (Matrix.tailBlock H) m, ← finset_gcd_mul_left]
    refine Finset.dvd_gcd fun ⟨f', g'⟩ _ ↦ ?_
    let f : Fin (m + 1) ↪ Fin (n + 1) := ⟨Fin.cons 0 (fun i ↦ (f' i).succ), cons_zero_succ_emb f'⟩
    let g : Fin (m + 1) ↪ Fin (n + 1) := ⟨Fin.cons 0 (fun j ↦ (g' j).succ), cons_zero_succ_emb g'⟩
    have hdet : (H.submatrix f g).det = H 0 0 * ((Matrix.tailBlock H).submatrix f' g').det := by
      rw [det_of_col_zero (fun i ↦ hcol (f' i))]; rfl
    have hnat : (H 0 0).natAbs * ((Matrix.tailBlock H).submatrix f' g').det.natAbs =
        (H.submatrix f g).det.natAbs := by rw [hdet, Int.natAbs_mul]
    rw [hnat]; exact Int.natCast_dvd.mp ((Matrix.minorGcdAt_dvd_det_submatrix H) f g)
  · rw [dvd_minorGcdAt_iff]; intro f g'
    exact Int.natCast_dvd.mp ((Matrix.minorGcdAt_dvd_det_submatrix H) f (Fin.succ ∘ g'))
  · rw [dvd_minorGcdAt_iff]; intro f g
    by_cases hg0 : ∃ b₀ : Fin (m + 1), g b₀ = 0
    · obtain ⟨b₀, hb₀⟩ := hg0
      by_cases hf0 : ∃ a₀ : Fin (m + 1), f a₀ = 0
      · obtain ⟨a₀, ha₀⟩ := hf0
        have ha_zero : ∀ a : Fin (m + 1), a ≠ a₀ → H (f a) (g b₀) = 0 := fun a hne ↦ by
          obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero fun h ↦ hne (f.injective (h.trans ha₀.symm))
          rw [hb₀, hi, hcol i]
        rw [Matrix.det_succ_column (H.submatrix f g) b₀,
          Finset.sum_eq_single a₀ (fun a _ hne ↦ by simp [submatrix_apply, ha_zero a hne])
            (fun h ↦ absurd (Finset.mem_univ a₀) h)]
        let f' : Fin m → Fin n := fun i ↦
          (f (a₀.succAbove i)).pred fun h ↦ (a₀.succAbove_ne i) (f.injective (h.trans ha₀.symm))
        let g' : Fin m → Fin n := fun j ↦
          (g (b₀.succAbove j)).pred fun h ↦ (b₀.succAbove_ne j) (g.injective (h.trans hb₀.symm))
        have hsub : (H.submatrix f g).submatrix a₀.succAbove b₀.succAbove =
            (Matrix.tailBlock H).submatrix f' g' := by
          ext i j; simp [submatrix_apply, tailBlock_apply, f', g']
        rw [hsub]
        have habs : ((-1 : ℤ) ^ (a₀.1 + b₀.1) * (H.submatrix f g) a₀ b₀ *
            ((Matrix.tailBlock H).submatrix f' g').det).natAbs =
            (H 0 0).natAbs * ((Matrix.tailBlock H).submatrix f' g').det.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_mul]; simp [submatrix_apply, ha₀, hb₀]
        rw [habs]
        exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.mul_dvd_mul_left _
          (Int.natCast_dvd.mp ((Matrix.minorGcdAt_dvd_det_submatrix (Matrix.tailBlock H)) f' g')))
      · push Not at hf0
        have hcol0 : ∀ a : Fin (m + 1), (H.submatrix f g) a b₀ = 0 := fun a ↦ by
          obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero (hf0 a)
          simp [submatrix_apply, hb₀, hi, hcol i]
        rw [Matrix.det_eq_zero_of_column_eq_zero b₀ hcol0]; exact dvd_zero _
    · push Not at hg0
      let g' : Fin (m + 1) → Fin n := fun b ↦ (g b).pred (hg0 b)
      have hsub : H.submatrix f g = (Matrix.dropColZero H).submatrix f g' := by
        ext a b; simp [submatrix_apply, dropColZero_apply, g']
      rw [hsub]
      exact dvd_trans (Nat.gcd_dvd_right _ _)
        (Int.natCast_dvd.mp ((Matrix.minorGcdAt_dvd_det_submatrix (Matrix.dropColZero H)) f g'))

/-- For a row-HNF matrix `H` of size `(n + 1) × (n + 1)` and `1 ≤ k`,
`D_k(H) = gcd((H 0 0).toNat * D_{k - 1}(H'), D_k(H''))`. -/
theorem IsRowHNF.minorGcdAt_eq_gcd {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hH : (Matrix.IsRowHNF H)) {k : ℕ} (hk : 1 ≤ k) :
    (Matrix.minorGcdAt H) k =
      Nat.gcd ((H 0 0).toNat * (Matrix.minorGcdAt (Matrix.tailBlock H)) (k - 1))
        ((Matrix.minorGcdAt (Matrix.dropColZero H)) k) := by
  rw [minorGcdAt_of_col_zero H
    (fun i ↦ (Matrix.IsRowHNF.isUpperTriangular hH) (OrderDual.toDual_lt_toDual.mpr
      (Fin.succ_pos i))) hk]
  have h0 : (H 0 0).natAbs = (H 0 0).toNat := by have := (Matrix.IsRowHNF.diag_pos hH) 0; omega
  rw [h0]

end MinorGcdRecurrence

end Matrix

/-! ## Geometric Dimension Descent, Vector Adjunction, and Sublattice Coincidence -/

namespace ZLattice
open _root_.ZLattice

section AdjoinVec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Λ : Submodule ℤ E} [DiscreteTopology Λ]

/-- The sublattice `Λ*(v) = Λ* + ℤ v` obtained by adjoining `v ∈ Λ` to a sublattice `S` of `Λ`. -/
noncomputable def Sublattice.adjoinVec (S : Sublattice Λ) (v : Λ) : Sublattice Λ :=
  ⟨S.toSubmodule ⊔ Submodule.span ℤ {(v : E)},
   sup_le S.le_ambient (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2)), by
     have hle := sup_le S.le_ambient (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2))
     let _ : DiscreteTopology ↥(S.toSubmodule ⊔ Submodule.span ℤ {(v : E)}) :=
       DiscreteTopology.of_continuous_injective (f := Submodule.inclusion hle)
         (continuous_induced_rng.mpr continuous_subtype_val) (Submodule.inclusion_injective hle)
     exact ⟨top_unique (S.isZLattice.span_top ▸ Submodule.span_mono (by simp))⟩⟩

theorem Sublattice.adjoinVec_def (S : Sublattice Λ) (v : Λ) :
    (S.adjoinVec v).toSubmodule = S.toSubmodule ⊔ Submodule.span ℤ {(v : E)} := rfl

@[simp] theorem Sublattice.toSubmodule_adjoinVec (S : Sublattice Λ) (v : Λ) :
    (S.adjoinVec v).toSubmodule = S.toSubmodule ⊔ Submodule.span ℤ {(v : E)} := rfl

/-- Every sublattice `S` is contained in `S.adjoinVec v`. -/
theorem Sublattice.le_adjoinVec (S : Sublattice Λ) (v : Λ) : S ≤ S.adjoinVec v :=
  Sublattice.le_def.mpr le_sup_left

/-- The adjoined lattice vector `v` belongs to `S.adjoinVec v`. -/
theorem Sublattice.mem_adjoinVec_self (S : Sublattice Λ) (v : Λ) : (v : E) ∈ S.adjoinVec v :=
  Submodule.mem_sup_right (Submodule.subset_span rfl)

/-- Coordinate image of `S.adjoinVec v` in a `ℤ`-basis `b` of `Λ`. -/
theorem Sublattice.map_equivFun_comap_adjoinVec {m : ℕ} (b : Module.Basis (Fin m) ℤ Λ)
    (S : Sublattice Λ) (v : Λ) :
    ((S.adjoinVec v).toSubmodule.comap Λ.subtype).map (b.equivFun : Λ →ₗ[ℤ] (Fin m → ℤ)) =
      (S.toSubmodule.comap Λ.subtype).map (b.equivFun : Λ →ₗ[ℤ] (Fin m → ℤ)) ⊔
        Submodule.span ℤ {b.equivFun v} := by
  have hcomap : (S.adjoinVec v).toSubmodule.comap Λ.subtype =
      S.toSubmodule.comap Λ.subtype ⊔ Submodule.span ℤ {v} := by
    apply le_antisymm
    · intro ⟨x, hx⟩ hmem
      obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp ht
      rw [show (⟨x, hx⟩ : Λ) = ⟨s, S.le_ambient hs⟩ + k • v from Subtype.ext hst.symm]
      exact Submodule.add_mem_sup hs (Submodule.mem_span_singleton.mpr ⟨k, rfl⟩)
    · exact sup_le (Submodule.comap_mono le_sup_left)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (Submodule.mem_sup_right (Submodule.subset_span rfl))))
  rw [hcomap, Submodule.map_sup, Submodule.map_span, Set.image_singleton]; rfl

end AdjoinVec

section TailCarriers

variable {E : Type*} [AddCommGroup E] {Λ : Submodule ℤ E} {n : ℕ}

/-- The `ℤ`-submodule `Λ_{n-1} = ℤ b₁ + ⋯ + ℤ b_n` of `E` spanned by the tail basis vectors. -/
noncomputable def tailSubmodule (b : Module.Basis (Fin (n + 1)) ℤ Λ) : Submodule ℤ E :=
  Submodule.span ℤ (Set.range fun i : Fin n ↦ (b i.succ : E))

theorem tailSubmodule_def (b : Module.Basis (Fin (n + 1)) ℤ Λ) :
    tailSubmodule b = Submodule.span ℤ (Set.range fun i : Fin n ↦ (b i.succ : E)) := rfl

end TailCarriers

section TailRealCarriers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : Submodule ℤ E} {n : ℕ}

/-- The `n`-dimensional real hyperplane spanned by `b 1, …, b n`. -/
noncomputable def tailSubspace (b : Module.Basis (Fin (n + 1)) ℤ Λ) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun i : Fin n ↦ (b i.succ : E))

theorem tailSubspace_def (b : Module.Basis (Fin (n + 1)) ℤ Λ) :
    tailSubspace b = Submodule.span ℝ (Set.range fun i : Fin n ↦ (b i.succ : E)) := rfl

/-- The `n`-dimensional full lattice `Λ_{n-1}` inside `tailSubspace b`. -/
noncomputable def tailLattice (b : Module.Basis (Fin (n + 1)) ℤ Λ) :
    Submodule ℤ (tailSubspace b) :=
  Submodule.span ℤ
    (Set.range fun i : Fin n ↦ (⟨(b i.succ : E), Submodule.subset_span ⟨i, rfl⟩⟩ : tailSubspace b))

theorem tailLattice_def (b : Module.Basis (Fin (n + 1)) ℤ Λ) :
    tailLattice b = Submodule.span ℤ (Set.range fun i : Fin n ↦
      (⟨(b i.succ : E), Submodule.subset_span ⟨i, rfl⟩⟩ : tailSubspace b)) := rfl

/-- Every vector in `tailLattice b` lies in the ambient lattice `Λ` inside `E`. -/
theorem tailLattice_le_ambient (b : Module.Basis (Fin (n + 1)) ℤ Λ) {y : tailSubspace b}
    (hy : y ∈ tailLattice b) : (y : E) ∈ Λ := by
  refine Submodule.span_induction ?_ Λ.zero_mem
    (fun _ _ _ _ hx₁ hx₂ ↦ Λ.add_mem hx₁ hx₂) (fun c _ _ hx ↦ Λ.smul_mem c hx) hy
  rintro _ ⟨i, rfl⟩
  exact (b i.succ).2

/-- Pushing `tailLattice b` forward into `E` yields `tailSubmodule b`. -/
theorem map_tailLattice_eq_tailSubmodule (b : Module.Basis (Fin (n + 1)) ℤ Λ) :
    (tailLattice b).map ((tailSubspace b).subtype.restrictScalars ℤ) = tailSubmodule b := by
  rw [tailLattice_def, Submodule.map_span, ← Set.range_comp]; rfl

/-- Canonical `ℤ`-basis of `tailLattice b` given by `b 1, …, b n`. -/
noncomputable def tailBasis (b : Module.Basis (Fin (n + 1)) ℤ Λ) :
    Module.Basis (Fin n) ℤ (tailLattice b) :=
  Module.Basis.mk
    (v := fun i : Fin n ↦
      (⟨⟨(b i.succ : E), Submodule.subset_span ⟨i, rfl⟩⟩,
        Submodule.subset_span ⟨i, rfl⟩⟩ : tailLattice b))
    (by
      let incl : tailLattice b →ₗ[ℤ] Λ :=
        { toFun := fun y ↦ ⟨(y.1 : E), tailLattice_le_ambient b y.2⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact LinearIndependent.of_comp incl
        (b.linearIndependent.comp Fin.succ (Fin.succ_injective n)))
    (by
      intro y _
      have hmap : (Submodule.span ℤ (Set.range fun i : Fin n ↦
          (⟨⟨(b i.succ : E), Submodule.subset_span ⟨i, rfl⟩⟩,
            Submodule.subset_span ⟨i, rfl⟩⟩ : tailLattice b))).map (tailLattice b).subtype =
          tailLattice b := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      have hy2 : (y : tailSubspace b) ∈
          (Submodule.span ℤ (Set.range fun i : Fin n ↦
            (⟨⟨(b i.succ : E), Submodule.subset_span ⟨i, rfl⟩⟩,
              Submodule.subset_span ⟨i, rfl⟩⟩ : tailLattice b))).map (tailLattice b).subtype := by
        rw [hmap]; exact y.2
      obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp hy2
      have hzeq : z = y := (tailLattice b).injective_subtype hzy
      exact hzeq ▸ hz)

@[simp] theorem coe_tailBasis_apply (b : Module.Basis (Fin (n + 1)) ℤ Λ) (i : Fin n) :
    (((tailBasis b i : tailLattice b) : tailSubspace b) : E) = (b i.succ : E) := by
  simp [tailBasis]

/-- Coordinates in `b` of `y : tailLattice b` equal `Fin.cons 0 ((tailBasis b).equivFun y)`. -/
theorem equivFun_tailLattice (b : Module.Basis (Fin (n + 1)) ℤ Λ) (y : tailLattice b) :
    b.equivFun ⟨(y.1 : E), tailLattice_le_ambient b y.2⟩ =
      Fin.cons 0 ((tailBasis b).equivFun y) := by
  apply b.equivFun.symm.injective; rw [b.equivFun.symm_apply_apply]; apply Subtype.ext
  let φ : tailLattice b →ₗ[ℤ] E :=
    ((tailSubspace b).subtype.restrictScalars ℤ).comp (tailLattice b).subtype
  have hyE : ∑ i : Fin n, (tailBasis b).equivFun y i • (b i.succ : E) = (y.1 : E) := by
    have h1 := congrArg φ ((tailBasis b).sum_equivFun y)
    rw [map_sum] at h1
    simpa [φ] using h1
  symm
  change (Λ.subtype : Λ →ₗ[ℤ] E) (b.equivFun.symm (Fin.cons 0 ((tailBasis b).equivFun y))) =
    (y.1 : E)
  rw [Module.Basis.equivFun_symm_apply, map_sum, Fin.sum_univ_succ]
  simpa using hyE

/-- Discrete topology on `tailLattice b` inherited from `Λ`. -/
instance instDiscreteTopologyTailLattice [DiscreteTopology Λ]
    (b : Module.Basis (Fin (n + 1)) ℤ Λ) : DiscreteTopology (tailLattice b) :=
  DiscreteTopology.of_continuous_injective
    (f := fun y : tailLattice b ↦ (⟨(y.1 : E), tailLattice_le_ambient b y.2⟩ : Λ))
    (continuous_induced_rng.mpr (by fun_prop))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Λ.subtype) h)))

end TailRealCarriers

section TailDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ] {n : ℕ}

/-- A `ℤ`-basis of `Λ` indexed by `Fin m` witnesses `Module.finrank ℝ E = m`. -/
theorem finrank_eq_of_basis {m : ℕ} (b : Module.Basis (Fin m) ℤ Λ) : Module.finrank ℝ E = m := by
  rw [← ZLattice.rank ℝ Λ, Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- Canonical `ℝ`-basis of `tailSubspace b` given by `b 1, …, b n`. -/
noncomputable def tailRealBasis (b : Module.Basis (Fin (n + 1)) ℤ Λ) :
    Module.Basis (Fin n) ℝ (tailSubspace b) :=
  Module.Basis.mk
    (v := fun i : Fin n ↦
      (⟨(b i.succ : E), Submodule.subset_span ⟨i, rfl⟩⟩ : tailSubspace b))
    (by
      let bE := b.ofZLatticeBasis ℝ Λ
      have hliE : LinearIndependent ℝ (fun i : Fin n ↦ (b i.succ : E)) := by
        rw [show (fun i : Fin n ↦ (b i.succ : E)) = bE ∘ Fin.succ from
          funext fun i ↦ (b.ofZLatticeBasis_apply ℝ Λ i.succ).symm]
        exact bE.linearIndependent.comp Fin.succ (Fin.succ_injective n)
      exact LinearIndependent.of_comp (tailSubspace b).subtype hliE)
    (by
      intro y _
      have hmap : (Submodule.span ℝ (Set.range fun i : Fin n ↦
          (⟨(b i.succ : E), Submodule.subset_span ⟨i, rfl⟩⟩ : tailSubspace b))).map
          (tailSubspace b).subtype = tailSubspace b := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      have hy2 : (y : E) ∈ (Submodule.span ℝ (Set.range fun i : Fin n ↦
          (⟨(b i.succ : E), Submodule.subset_span ⟨i, rfl⟩⟩ : tailSubspace b))).map
          (tailSubspace b).subtype := by
        rw [hmap]; exact y.2
      obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp hy2
      have hzeq : z = y := (tailSubspace b).injective_subtype hzy
      exact hzeq ▸ hz)

@[simp] theorem coe_tailRealBasis_apply (b : Module.Basis (Fin (n + 1)) ℤ Λ) (i : Fin n) :
    ((tailRealBasis b i : tailSubspace b) : E) = (b i.succ : E) := by simp [tailRealBasis]

/-- The real dimension of `tailSubspace b` equals `n`. -/
@[simp] theorem finrank_tailSubspace (b : Module.Basis (Fin (n + 1)) ℤ Λ) :
    Module.finrank ℝ (tailSubspace b) = n := by
  rw [Module.finrank_eq_card_basis (tailRealBasis b), Fintype.card_fin]

/-- `tailLattice b` is a full `ℤ`-lattice in `tailSubspace b`. -/
instance instIsZLatticeTailLattice (b : Module.Basis (Fin (n + 1)) ℤ Λ) :
    IsZLattice ℝ (tailLattice b) :=
  ⟨top_unique <| by
    have hsp := (tailRealBasis b).span_eq
    rw [← hsp]; refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩; change (tailRealBasis b i : tailSubspace b) ∈ tailLattice b
    have heq : (tailRealBasis b i : tailSubspace b) =
        ⟨(b i.succ : E), Submodule.subset_span ⟨i, rfl⟩⟩ :=
      Subtype.ext (coe_tailRealBasis_apply b i)
    rw [heq]; exact Submodule.subset_span ⟨i, rfl⟩⟩

/-- A vector `y : tailSubspace b` belongs to `tailLattice b` if and only if `(y : E) ∈ Λ`. -/
theorem mem_tailLattice_iff (b : Module.Basis (Fin (n + 1)) ℤ Λ) (y : tailSubspace b) :
    y ∈ tailLattice b ↔ (y : E) ∈ Λ := by
  refine ⟨tailLattice_le_ambient b, fun hyΛ ↦ ?_⟩
  let bE := b.ofZLatticeBasis ℝ Λ
  have hbE0 : ∀ z ∈ tailSubspace b, bE.repr z 0 = 0 := fun z hz ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by simp [hu, hv]) (fun _ _ _ hu ↦ by simp [hu]) hz
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [← b.ofZLatticeBasis_apply ℝ Λ i.succ]; simp [bE]
  let c := b.equivFun ⟨(y : E), hyΛ⟩
  let y' : tailLattice b := ∑ i : Fin n, c i.succ • tailBasis b i
  have hsum : (y : E) = c 0 • (b 0 : E) + (y'.1 : E) := by
    have hc := congrArg (Λ.subtype : Λ →ₗ[ℤ] E) (b.sum_equivFun ⟨(y : E), hyΛ⟩)
    rw [map_sum, Fin.sum_univ_succ] at hc
    simp only [map_smul, Submodule.coe_subtype] at hc
    let φ : tailLattice b →ₗ[ℤ] E :=
      ((tailSubspace b).subtype.restrictScalars ℤ).comp (tailLattice b).subtype
    have hy' : (y'.1 : E) = ∑ i : Fin n, c i.succ • (b i.succ : E) :=
      calc (y'.1 : E) = φ (∑ i : Fin n, c i.succ • tailBasis b i) := rfl
        _ = ∑ i : Fin n, φ (c i.succ • tailBasis b i) := map_sum φ _ _
        _ = ∑ i : Fin n, c i.succ • (b i.succ : E) :=
            Finset.sum_congr rfl fun i _ ↦ by simp [φ]
    rw [← hc]
    exact congrArg (c 0 • (b 0 : E) + ·) hy'.symm
  have hc0 : c 0 = 0 := by
    have h0 := hbE0 (c 0 • (b 0 : E)) (by
      rw [show c 0 • (b 0 : E) = (y : E) - (y'.1 : E) by rw [hsum]; abel]
      exact (tailSubspace b).sub_mem y.2 y'.1.2)
    rw [show c 0 • (b 0 : E) = (c 0 : ℝ) • bE 0 by
        rw [b.ofZLatticeBasis_apply ℝ Λ 0, Int.cast_smul_eq_zsmul],
      map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at h0
    exact Int.cast_eq_zero.mp h0
  rw [show y = y'.1 from Subtype.ext (by rw [hsum, hc0, zero_smul, zero_add])]; exact y'.2

/-- The descended sublattice `Λ*_{n-1} = Λ* ∩ Λ_{n-1}` of `tailLattice b` induced by `S`. -/
noncomputable def Sublattice.tailDescent (b : Module.Basis (Fin (n + 1)) ℤ Λ) (S : Sublattice Λ) :
    Sublattice (tailLattice b) :=
  ⟨S.toSubmodule.comap ((tailSubspace b).subtype.restrictScalars ℤ),
   fun y hy ↦ (mem_tailLattice_iff b y).mpr (S.le_ambient hy), by
     let M := S.toSubmodule.comap ((tailSubspace b).subtype.restrictScalars ℤ)
     have hle : M ≤ tailLattice b := fun y hy ↦ (mem_tailLattice_iff b y).mpr (S.le_ambient hy)
     let _ : DiscreteTopology ↥M :=
       DiscreteTopology.of_continuous_injective (f := Submodule.inclusion hle)
         (continuous_induced_rng.mpr continuous_subtype_val) (Submodule.inclusion_injective hle)
     refine ⟨top_unique ?_⟩
     rw [← IsZLattice.span_top (K := ℝ) (L := tailLattice b), Submodule.span_le]
     intro y hy
     have hm_mem : (S.index : ℤ) • y ∈ M := by
       simpa [M, S.index_def, natCast_zsmul] using
         (S.toSubmodule.comap Λ.subtype).toAddSubgroup.nsmul_index_mem
           ⟨(y : E), tailLattice_le_ambient b hy⟩
     have hm_span : ((S.index : ℝ) • y) ∈ Submodule.span ℝ (M : Set (tailSubspace b)) := by
       have hcast : (S.index : ℝ) • y = (S.index : ℤ) • y := by norm_cast
       exact hcast ▸ Submodule.subset_span hm_mem
     change y ∈ Submodule.span ℝ (M : Set (tailSubspace b))
     simpa [Nat.cast_ne_zero.mpr S.index_ne_zero] using
       Submodule.smul_mem _ (S.index : ℝ)⁻¹ hm_span⟩

theorem Sublattice.tailDescent_def (b : Module.Basis (Fin (n + 1)) ℤ Λ) (S : Sublattice Λ) :
    (S.tailDescent b).toSubmodule =
      S.toSubmodule.comap ((tailSubspace b).subtype.restrictScalars ℤ) := rfl

@[simp] theorem Sublattice.mem_tailDescent_iff (b : Module.Basis (Fin (n + 1)) ℤ Λ)
    (S : Sublattice Λ) (y : tailSubspace b) : y ∈ S.tailDescent b ↔ (y : E) ∈ S := Iff.rfl

/-- Pushing `S.tailDescent b` forward into `E` yields `S ∩ Λ_{n-1}`. -/
theorem Sublattice.map_tailDescent_eq_inf (b : Module.Basis (Fin (n + 1)) ℤ Λ) (S : Sublattice Λ) :
    ((S.tailDescent b).toSubmodule).map ((tailSubspace b).subtype.restrictScalars ℤ) =
      S.toSubmodule ⊓ tailSubmodule b := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨hy, map_tailLattice_eq_tailSubmodule b ▸ ⟨y, (S.tailDescent b).le_ambient hy, rfl⟩⟩
  · rintro x ⟨hxS, hxT⟩
    rw [← map_tailLattice_eq_tailSubmodule b] at hxT
    obtain ⟨y, _, rfl⟩ := hxT; exact ⟨y, hxS, rfl⟩

/-- Coordinate image of `S.tailDescent b` in `tailBasis b` equals `H.tailBlock.rowLattice`. -/
theorem Sublattice.rowLattice_tailBlock_sublatticeEquivHNF (b : Module.Basis (Fin (n + 1)) ℤ Λ)
    (S : Sublattice Λ) :
    (Matrix.rowLattice (Matrix.tailBlock ((sublatticeEquivHNF b S.index ⟨S, rfl⟩).1))) =
      ((S.tailDescent b).toSubmodule.comap (tailLattice b).subtype).map
        ((tailBasis b).equivFun : tailLattice b →ₗ[ℤ] (Fin n → ℤ)) := by
  set H := sublatticeEquivHNF b S.index ⟨S, rfl⟩
  ext w
  rw [← Matrix.cons_zero_mem_rowLattice_iff
      (fun i ↦ (Matrix.IsRowHNF.isUpperTriangular H.isRowHNF) (OrderDual.toDual_lt_toDual.mpr
        (Fin.succ_pos i)))
      ((Matrix.IsRowHNF.diag_pos H.isRowHNF) 0).ne',
    rowLattice_sublatticeEquivHNF b S.index ⟨S, rfl⟩]
  constructor
  · rintro ⟨x, hxS, hwx⟩
    change b.equivFun x = Fin.cons 0 w at hwx
    let y : tailLattice b := (tailBasis b).equivFun.symm w
    have hx_eq : x = ⟨(y.1 : E), tailLattice_le_ambient b y.2⟩ := b.equivFun.injective <| by
      rw [hwx, equivFun_tailLattice b y, LinearEquiv.apply_symm_apply]
    have hxval : (x : E) = (y.1 : E) := congrArg Subtype.val hx_eq
    have hyS : (y.1 : E) ∈ S.toSubmodule := by
      change (x : E) ∈ S.toSubmodule at hxS; rwa [← hxval]
    exact ⟨y, hyS, LinearEquiv.apply_symm_apply _ _⟩
  · rintro ⟨y, hyS, hwy⟩
    refine ⟨⟨(y.1 : E), tailLattice_le_ambient b y.2⟩, hyS, ?_⟩
    have hwy' : (tailBasis b).equivFun y = w := hwy
    change b.equivFun ⟨(y.1 : E), tailLattice_le_ambient b y.2⟩ = Fin.cons 0 w
    rw [← hwy']
    exact equivFun_tailLattice b y

/-- The positive integer leading step `h₁(S)` of `S` in basis `b`. -/
noncomputable def Sublattice.headStep (b : Module.Basis (Fin (n + 1)) ℤ Λ) (S : Sublattice Λ) : ℕ :=
  ((sublatticeEquivHNF b S.index ⟨S, rfl⟩).1 0 0).toNat

theorem Sublattice.headStep_def (b : Module.Basis (Fin (n + 1)) ℤ Λ) (S : Sublattice Λ) :
    S.headStep b = ((sublatticeEquivHNF b S.index ⟨S, rfl⟩).1 0 0).toNat := rfl

/-- `S.headStep b` is strictly positive. -/
theorem Sublattice.headStep_pos (b : Module.Basis (Fin (n + 1)) ℤ Λ) (S : Sublattice Λ) :
    0 < S.headStep b := by
  rw [headStep_def]
  have := (Matrix.IsRowHNF.diag_pos ((sublatticeEquivHNF b S.index ⟨S, rfl⟩).isRowHNF)) 0; omega

@[simp] theorem Sublattice.cast_headStep_eq (b : Module.Basis (Fin (n + 1)) ℤ Λ)
    (S : Sublattice Λ) : (S.headStep b : ℤ) = (sublatticeEquivHNF b S.index ⟨S, rfl⟩).1 0 0 := by
  rw [headStep_def]
  exact Int.toNat_of_nonneg ((Matrix.IsRowHNF.diag_pos ((sublatticeEquivHNF b S.index ⟨S,
    rfl⟩).isRowHNF)) 0).le

/-- The reduced tail vector `b₁^\star(S) ∈ Λ_{n-1}` associated to `S` in basis `b`. -/
noncomputable def Sublattice.headLift (b : Module.Basis (Fin (n + 1)) ℤ Λ) (S : Sublattice Λ) :
    tailLattice b :=
  (tailBasis b).equivFun.symm (Matrix.headRowTail ((sublatticeEquivHNF b S.index ⟨S, rfl⟩).1))

theorem Sublattice.headLift_def (b : Module.Basis (Fin (n + 1)) ℤ Λ) (S : Sublattice Λ) :
    S.headLift b =
      (tailBasis b).equivFun.symm (Matrix.headRowTail ((sublatticeEquivHNF b S.index ⟨S,
        rfl⟩).1)) := rfl

theorem Sublattice.equivFun_headLift (b : Module.Basis (Fin (n + 1)) ℤ Λ)
    (S : Sublattice Λ) :
    (tailBasis b).equivFun (S.headLift b) =
      (Matrix.headRowTail ((sublatticeEquivHNF b S.index ⟨S, rfl⟩).1)) :=
  (tailBasis b).equivFun.apply_symm_apply _

/-- The head generator `b₁*(S) = h₁(S) b₀ + b₁^\star(S) ∈ S`. -/
noncomputable def Sublattice.headVec (b : Module.Basis (Fin (n + 1)) ℤ Λ) (S : Sublattice Λ) : E :=
  (S.headStep b : ℤ) • (b 0 : E) + ((S.headLift b).1 : E)

theorem Sublattice.headVec_def (b : Module.Basis (Fin (n + 1)) ℤ Λ) (S : Sublattice Λ) :
    S.headVec b = (S.headStep b : ℤ) • (b 0 : E) + ((S.headLift b).1 : E) := rfl

/-- `b₁^\star(S) = b₁*(S) - h₁(S) b₀` in `E`. -/
theorem Sublattice.coe_headLift_eq_sub (b : Module.Basis (Fin (n + 1)) ℤ Λ) (S : Sublattice Λ) :
    ((S.headLift b).1 : E) = S.headVec b - (S.headStep b : ℤ) • (b 0 : E) := by
  simp [headVec_def]

/-- Decomposition `S = (S ∩ Λ_{n-1}) + ℤ b₁*(S)`. -/
theorem Sublattice.toSubmodule_eq_inf_tail_sup_headVec (b : Module.Basis (Fin (n + 1)) ℤ Λ)
    (S : Sublattice Λ) :
    S.toSubmodule = (S.toSubmodule ⊓ tailSubmodule b) ⊔ Submodule.span ℤ {S.headVec b} := by
  let H := sublatticeEquivHNF b S.index ⟨S, rfl⟩
  have hcol : ∀ i : Fin n, H.1 i.succ 0 = 0 := fun i ↦
    (Matrix.IsRowHNF.isUpperTriangular H.isRowHNF) (OrderDual.toDual_lt_toDual.mpr (Fin.succ_pos i))
  have hrow := rowLattice_sublatticeEquivHNF b S.index ⟨S, rfl⟩
  have hvΛ : S.headVec b ∈ Λ :=
    Λ.add_mem (Λ.smul_mem _ (b 0).2) (tailLattice_le_ambient b (S.headLift b).2)
  have hv_coord : b.equivFun ⟨S.headVec b, hvΛ⟩ = Fin.cons (H.1 0 0) (Matrix.headRowTail H.1) := by
    rw [show (⟨S.headVec b, hvΛ⟩ : Λ) =
        (S.headStep b : ℤ) • b 0 + ⟨((S.headLift b).1 : E),
          tailLattice_le_ambient b (S.headLift b).2⟩ from Subtype.ext rfl,
      map_add, map_smul, equivFun_tailLattice, equivFun_headLift]
    ext j; refine Fin.cases ?_ (fun _ ↦ by simp; rfl) j
    simp [cast_headStep_eq b S]; rfl
  have hvS : S.headVec b ∈ S.toSubmodule := by
    have hmem : Fin.cons (H.1 0 0) (Matrix.headRowTail H.1) ∈ (Matrix.rowLattice H.1) := by
      rw [← Matrix.consRowHNFBlock_eq_self hcol]
      exact (Matrix.mem_rowLattice_iff _ _).mpr ⟨Fin.cons 1 0, by
        rw [Matrix.vecMul_consRowHNFBlock]
        simp [show (fun _ : Fin n ↦ (0 : ℤ)) = 0 from rfl]⟩
    rw [hrow] at hmem; obtain ⟨x, hxS, hxv⟩ := hmem
    have hxeq : x = ⟨S.headVec b, hvΛ⟩ := b.equivFun.injective (hxv.trans hv_coord.symm)
    have hxval : (x : E) = S.headVec b := congrArg Subtype.val hxeq
    exact hxval ▸ hxS
  refine le_antisymm ?_
    (sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvS)))
  intro x hxS
  have hx_mem : b.equivFun ⟨x, S.le_ambient hxS⟩ ∈ (Matrix.rowLattice H.1) := by
    rw [hrow]; exact ⟨⟨x, S.le_ambient hxS⟩, hxS, rfl⟩
  rw [← Matrix.consRowHNFBlock_eq_self hcol] at hx_mem
  obtain ⟨c, hc⟩ := (Matrix.mem_rowLattice_iff _ _).mp hx_mem
  rw [Matrix.vecMul_consRowHNFBlock] at hc
  let y : tailLattice b :=
    (tailBasis b).equivFun.symm ((fun i ↦ c i.succ) ᵥ* (Matrix.tailBlock H.1))
  have hy_coord : (tailBasis b).equivFun y = (fun i ↦ c i.succ) ᵥ* (Matrix.tailBlock H.1) :=
    (tailBasis b).equivFun.apply_symm_apply _
  have hyS : y.1 ∈ S.tailDescent b := by
    have hw : (fun i ↦ c i.succ) ᵥ* (Matrix.tailBlock H.1) ∈ (Matrix.rowLattice
      (Matrix.tailBlock H.1)) :=
      (Matrix.mem_rowLattice_iff _ _).mpr ⟨fun i ↦ c i.succ, rfl⟩
    rw [S.rowLattice_tailBlock_sublatticeEquivHNF b] at hw
    obtain ⟨z, hzS, hzw⟩ := hw
    have hzy : z = y := (tailBasis b).equivFun.injective (hzw.trans hy_coord.symm)
    exact hzy ▸ hzS
  have hx_eq : x = (y.1 : E) + c 0 • S.headVec b := by
    have hΛ : (⟨x, S.le_ambient hxS⟩ : Λ) =
        ⟨(y.1 : E), tailLattice_le_ambient b y.2⟩ + c 0 • ⟨S.headVec b, hvΛ⟩ := by
      apply b.equivFun.injective
      rw [← hc, map_add, map_smul, equivFun_tailLattice, hv_coord, hy_coord]
      ext j; exact Fin.cases (by simp [mul_comm]) (fun _ ↦ by simp [add_comm]) j
    exact congrArg Subtype.val hΛ
  rw [hx_eq, ← S.map_tailDescent_eq_inf b]
  exact Submodule.add_mem_sup ⟨y.1, hyS, rfl⟩ (Submodule.mem_span_singleton.mpr ⟨c 0, rfl⟩)

/-- `S.headVec b` belongs to `S`. -/
theorem Sublattice.headVec_mem (b : Module.Basis (Fin (n + 1)) ℤ Λ) (S : Sublattice Λ) :
    S.headVec b ∈ S := by
  change S.headVec b ∈ S.toSubmodule
  rw [S.toSubmodule_eq_inf_tail_sup_headVec b]
  exact Submodule.mem_sup_right (Submodule.subset_span rfl)

/-- The HNF matrix of `S.tailDescent b` in `tailBasis b` equals `H.tailBlock`. -/
theorem Sublattice.sublatticeEquivHNF_tailDescent (b : Module.Basis (Fin (n + 1)) ℤ Λ)
    (S : Sublattice Λ) :
    (sublatticeEquivHNF (tailBasis b) (S.tailDescent b).index ⟨S.tailDescent b, rfl⟩).1 =
      (Matrix.tailBlock ((sublatticeEquivHNF b S.index ⟨S, rfl⟩).1)) := by
  set H := sublatticeEquivHNF b S.index ⟨S, rfl⟩
  set H' := sublatticeEquivHNF (tailBasis b) (S.tailDescent b).index ⟨S.tailDescent b, rfl⟩
  apply H'.isRowHNF.eq_of_rowLattice_eq (Matrix.IsRowHNF.tailBlock H.isRowHNF)
  rw [rowLattice_sublatticeEquivHNF (tailBasis b) (S.tailDescent b).index ⟨S.tailDescent b, rfl⟩,
    ← S.rowLattice_tailBlock_sublatticeEquivHNF b]

/-- Index factorization `S.index = S.headStep b * (S.tailDescent b).index`. -/
theorem Sublattice.index_eq_headStep_mul_tailDescent (b : Module.Basis (Fin (n + 1)) ℤ Λ)
    (S : Sublattice Λ) : S.index = S.headStep b * (S.tailDescent b).index := by
  set H := sublatticeEquivHNF b S.index ⟨S, rfl⟩
  set H' := sublatticeEquivHNF (tailBasis b) (S.tailDescent b).index ⟨S.tailDescent b, rfl⟩
  have hdet : (S.index : ℤ) = (S.headStep b : ℤ) * ((S.tailDescent b).index : ℤ) := by
    rw [← H.det_eq, Matrix.det_of_col_zero
        (fun i ↦ (Matrix.IsRowHNF.isUpperTriangular H.isRowHNF) (OrderDual.toDual_lt_toDual.mpr
          (Fin.succ_pos i))),
      ← S.cast_headStep_eq b, ← S.sublatticeEquivHNF_tailDescent b, H'.det_eq]
  exact_mod_cast hdet

/-- Coordinate row-lattice identity for `(S.tailDescent b).adjoinVec (S.headLift b)`. -/
theorem Sublattice.rowLattice_dropColZero_sublatticeEquivHNF (b : Module.Basis (Fin (n + 1)) ℤ Λ)
    (S : Sublattice Λ) :
    (Matrix.rowLattice (Matrix.dropColZero ((sublatticeEquivHNF b S.index ⟨S, rfl⟩).1))) =
      (((S.tailDescent b).adjoinVec (S.headLift b)).toSubmodule.comap
        (tailLattice b).subtype).map
          ((tailBasis b).equivFun : tailLattice b →ₗ[ℤ] (Fin n → ℤ)) := by
  rw [Matrix.rowLattice_dropColZero, S.rowLattice_tailBlock_sublatticeEquivHNF b,
    Sublattice.map_equivFun_comap_adjoinVec, S.equivFun_headLift b]

/-- General uniqueness criterion for sublattice dimension descent: for any two sublattices `S₁, S₂`
decomposed as `Sᵢ = (Sᵢ ∩ Λ_{n-1}) + ℤ (hᵢ b₀ + uᵢ)` with `hᵢ : ℕ` and `uᵢ ∈ Λ_{n-1}`, `S₁ = S₂`
iff `S₁.tailDescent b = S₂.tailDescent b`, `h₁ = h₂`, and `u₁ - u₂ ∈ S₁.tailDescent b`. -/
theorem Sublattice.eq_iff_of_head_decomp (b : Module.Basis (Fin (n + 1)) ℤ Λ)
    {S₁ S₂ : Sublattice Λ} {h₁ h₂ : ℕ} {u₁ u₂ : tailLattice b}
    (hS₁ : S₁.toSubmodule =
      (S₁.toSubmodule ⊓ tailSubmodule b) ⊔
        Submodule.span ℤ {(h₁ : ℤ) • (b 0 : E) + (u₁.1 : E)})
    (hS₂ : S₂.toSubmodule =
      (S₂.toSubmodule ⊓ tailSubmodule b) ⊔
        Submodule.span ℤ {(h₂ : ℤ) • (b 0 : E) + (u₂.1 : E)}) :
    S₁ = S₂ ↔
      S₁.tailDescent b = S₂.tailDescent b ∧ h₁ = h₂ ∧
        (u₁.1 - u₂.1 : tailSubspace b) ∈ S₁.tailDescent b := by
  have hv_coord0 : ∀ (h : ℕ) (u : tailLattice b) (hv : (h : ℤ) • (b 0 : E) + (u.1 : E) ∈ Λ),
      b.equivFun ⟨(h : ℤ) • (b 0 : E) + (u.1 : E), hv⟩ 0 = (h : ℤ) := fun h u hv ↦ by
    rw [show (⟨(h : ℤ) • (b 0 : E) + (u.1 : E), hv⟩ : Λ) =
        (h : ℤ) • b 0 + ⟨(u.1 : E), tailLattice_le_ambient b u.2⟩ from Subtype.ext rfl,
      map_add, map_smul, equivFun_tailLattice b u]
    simp
  have coord0_dvd : ∀ {S : Sublattice Λ} {h : ℕ} {u : tailLattice b},
      S.toSubmodule = (S.toSubmodule ⊓ tailSubmodule b) ⊔
        Submodule.span ℤ {(h : ℤ) • (b 0 : E) + (u.1 : E)} →
      ∀ x (hx : x ∈ S.toSubmodule), (h : ℤ) ∣ b.equivFun ⟨x, S.le_ambient hx⟩ 0 := by
    intro S h u hdecomp x hx
    obtain ⟨t, ht, z, hz, rfl⟩ := Submodule.mem_sup.mp (hdecomp ▸ hx)
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨yt, hyt, rfl⟩ := map_tailLattice_eq_tailSubmodule b ▸ ht.2
    have hvΛ : (h : ℤ) • (b 0 : E) + (u.1 : E) ∈ Λ :=
      Λ.add_mem (Λ.smul_mem _ (b 0).2) (tailLattice_le_ambient b u.2)
    let x' : Λ := ⟨(yt : E), tailLattice_le_ambient b hyt⟩ + k • ⟨_, hvΛ⟩
    have hx_eq : (⟨_, S.le_ambient hx⟩ : Λ) = x' := Subtype.ext rfl
    rw [hx_eq]; dsimp only [x']
    rw [map_add, map_smul, equivFun_tailLattice b ⟨yt, hyt⟩]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero, zero_add]
    rw [hv_coord0 h u hvΛ]
    exact dvd_mul_left _ _
  constructor
  · rintro rfl
    have hv₁ : (h₁ : ℤ) • (b 0 : E) + (u₁.1 : E) ∈ S₁.toSubmodule := by
      rw [hS₁]; exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    have hv₂ : (h₂ : ℤ) • (b 0 : E) + (u₂.1 : E) ∈ S₁.toSubmodule := by
      rw [hS₂]; exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    have hh : h₁ = h₂ := by
      have hd₁₂ := coord0_dvd hS₂ _ hv₁; rw [hv_coord0 h₁ u₁ (S₁.le_ambient hv₁)] at hd₁₂
      have hd₂₁ := coord0_dvd hS₁ _ hv₂; rw [hv_coord0 h₂ u₂ (S₁.le_ambient hv₂)] at hd₂₁
      exact Nat.dvd_antisymm (Int.ofNat_dvd.mp hd₂₁) (Int.ofNat_dvd.mp hd₁₂)
    subst hh
    refine ⟨rfl, rfl, ?_⟩
    rw [mem_tailDescent_iff]
    have hdiff : (((u₁.1 - u₂.1 : tailSubspace b) : E)) =
        ((h₁ : ℤ) • (b 0 : E) + (u₁.1 : E)) - ((h₁ : ℤ) • (b 0 : E) + (u₂.1 : E)) := by
      push_cast; abel
    rw [hdiff]; exact S₁.toSubmodule.sub_mem hv₁ hv₂
  · rintro ⟨htail, rfl, hdiff⟩
    apply Sublattice.ext
    have hinf : S₁.toSubmodule ⊓ tailSubmodule b = S₂.toSubmodule ⊓ tailSubmodule b := by
      rw [← S₁.map_tailDescent_eq_inf b, ← S₂.map_tailDescent_eq_inf b, htail]
    have hdiff_inf : (u₁.1 : E) - (u₂.1 : E) ∈ S₁.toSubmodule ⊓ tailSubmodule b := by
      rw [← S₁.map_tailDescent_eq_inf b]; exact ⟨u₁.1 - u₂.1, hdiff, rfl⟩
    rw [hS₁, hS₂, ← hinf]
    refine le_antisymm
      (sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
      (sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
    · rw [show (h₁ : ℤ) • (b 0 : E) + (u₁.1 : E) =
          ((u₁.1 : E) - (u₂.1 : E)) + ((h₁ : ℤ) • (b 0 : E) + (u₂.1 : E)) by abel]
      exact Submodule.add_mem_sup hdiff_inf (Submodule.subset_span rfl)
    · rw [show (h₁ : ℤ) • (b 0 : E) + (u₂.1 : E) =
          -((u₁.1 : E) - (u₂.1 : E)) + ((h₁ : ℤ) • (b 0 : E) + (u₁.1 : E)) by abel]
      exact Submodule.add_mem_sup ((S₁.toSubmodule ⊓ tailSubmodule b).neg_mem hdiff_inf)
        (Submodule.subset_span rfl)

/-- Canonical sublattice coincidence criterion: `S₁ = S₂` iff `S₁.tailDescent b = S₂.tailDescent b`,
`S₁.headStep b = S₂.headStep b`, and `S₁.headLift b - S₂.headLift b ∈ S₁.tailDescent b`. -/
theorem Sublattice.eq_iff_tailDescent_and_headStep_and_sub_mem
    (b : Module.Basis (Fin (n + 1)) ℤ Λ) (S₁ S₂ : Sublattice Λ) :
    S₁ = S₂ ↔
      S₁.tailDescent b = S₂.tailDescent b ∧ S₁.headStep b = S₂.headStep b ∧
        ((S₁.headLift b).1 - (S₂.headLift b).1 : tailSubspace b) ∈ S₁.tailDescent b :=
  Sublattice.eq_iff_of_head_decomp b
    (S₁.toSubmodule_eq_inf_tail_sup_headVec b) (S₂.toSubmodule_eq_inf_tail_sup_headVec b)

/-- Quotient-coset formulation of the sublattice coincidence criterion. -/
theorem Sublattice.eq_iff_tailDescent_and_headStep_and_quotient_eq
    (b : Module.Basis (Fin (n + 1)) ℤ Λ) (S₁ S₂ : Sublattice Λ) :
    S₁ = S₂ ↔
      S₁.tailDescent b = S₂.tailDescent b ∧ S₁.headStep b = S₂.headStep b ∧
        (Submodule.Quotient.mk (S₁.headLift b) :
          tailLattice b ⧸ (S₁.tailDescent b).toSubmodule.comap (tailLattice b).subtype) =
        Submodule.Quotient.mk (S₂.headLift b) := by
  rw [eq_iff_tailDescent_and_headStep_and_sub_mem b S₁ S₂, Submodule.Quotient.eq]; rfl

private lemma sublatticeEquivHNF_eq_of_index_eq {m : ℕ} (b : Module.Basis (Fin m) ℤ Λ)
    {S : Sublattice Λ} {k : ℕ} (hk : S.index = k) :
    (sublatticeEquivHNF b k ⟨S, hk⟩).1 = (sublatticeEquivHNF b S.index ⟨S, rfl⟩).1 := by
  subst hk; rfl

/-- Bijection between sublattices `S` of `Λ` of index `m` and head step `h₁` and pairs
`(S', [b₁^\star])` with `S'` a sublattice of `tailLattice b` of index `m / h₁` and
`[b₁^\star] ∈ tailLattice b ⧸ S'`. -/
noncomputable def sublatticeHeadEquivSigma (b : Module.Basis (Fin (n + 1)) ℤ Λ)
    {m h₁ : ℕ} (hh₁ : 0 < h₁) (hdvd : h₁ ∣ m) :
    {S : Sublattice Λ // S.index = m ∧ S.headStep b = h₁} ≃
      Σ S' : {S' : Sublattice (tailLattice b) // S'.index = m / h₁},
        (tailLattice b ⧸ S'.1.toSubmodule.comap (tailLattice b).subtype) :=
  let e₁ : {S : Sublattice Λ // S.index = m ∧ S.headStep b = h₁} ≃
      {H : Matrix.HNFSet (n + 1) m // H.1 0 0 = (h₁ : ℤ)} :=
    { toFun := fun S ↦
        ⟨sublatticeEquivHNF b m ⟨S.1, S.2.1⟩, by
          rw [sublatticeEquivHNF_eq_of_index_eq b S.2.1, ← S.1.cast_headStep_eq b, S.2.2]⟩
      invFun := fun H ↦
        let S₀ := (sublatticeEquivHNF b m).symm H.1
        ⟨S₀.1, S₀.2, by
          have hsym : (sublatticeEquivHNF b m S₀).1 = H.1.1 :=
            congrArg Subtype.val ((sublatticeEquivHNF b m).apply_symm_apply H.1)
          rw [Sublattice.headStep_def, ← sublatticeEquivHNF_eq_of_index_eq b S₀.2, hsym, H.2,
            Int.toNat_natCast]⟩
      left_inv := fun ⟨S₀, hm, _⟩ ↦ Subtype.ext <| by
        dsimp only
        exact congrArg (fun x : {T : Sublattice Λ // T.index = m} ↦ x.1)
          ((sublatticeEquivHNF b m).symm_apply_apply ⟨S₀, hm⟩)
      right_inv := fun ⟨H₀, _⟩ ↦ Subtype.ext <| (sublatticeEquivHNF b m).apply_symm_apply H₀ }
  e₁.trans <| (Matrix.hnfSetHeadEquivSigma hh₁ hdvd).trans <|
    Equiv.sigmaCongr (sublatticeEquivHNF (tailBasis b) (m / h₁)).symm fun H' ↦
      (Submodule.Quotient.equiv _ _ (tailBasis b).equivFun (by
        have h := rowLattice_sublatticeEquivHNF (tailBasis b) (m / h₁)
          ((sublatticeEquivHNF (tailBasis b) (m / h₁)).symm H')
        rw [(sublatticeEquivHNF (tailBasis b) (m / h₁)).apply_symm_apply H'] at h
        exact h.symm)).symm.toEquiv

end TailDescent

/-! ## Prime-Power Invariant-Factor Descent Criterion -/

section PrimePowerDescent

private lemma nat_gcd_pow_pow (p a b : ℕ) : Nat.gcd (p ^ a) (p ^ b) = p ^ min a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, Nat.gcd_eq_left (Nat.pow_dvd_pow p hab)]
  · rw [min_eq_right hba, Nat.gcd_eq_right (Nat.pow_dvd_pow p hba)]

/-- Matrix-level prime-power invariant-factor descent criterion. -/
theorem IsRowHNF.invariantFactor_eq_prime_pow_iff {n p r₁ : ℕ} (hp : p.Prime)
    {H : Matrix (Fin (n + 1)) (Fin
      (n + 1)) ℤ} (hH : (Matrix.IsRowHNF H)) (h0 : H 0 0 = (p ^ r₁ : ℤ))
    (α : Fin (n + 1) → ℕ) (β γ : Fin n → ℕ)
    (hβ : ∀ i : Fin n, (Matrix.invariantFactor (Matrix.tailBlock H)) i = p ^ β i)
    (hγ : ∀ (k : ℕ) (hk : k ≤ n), 1 ≤ k →
      (Matrix.minorGcdAt (Matrix.dropColZero H)) k = p ^ (∑ i : Fin k, γ (Fin.castLE hk i))) :
    (∀ i : Fin (n + 1), (Matrix.invariantFactor H) i = p ^ α i) ↔
      (∀ (k : ℕ) (hk : k ≤ n), 1 ≤ k →
        (∑ i : Fin k, α (Fin.castLE (Nat.le_succ_of_le hk) i)) =
          min (r₁ + ∑ i : Fin (k - 1), β (Fin.castLE (Nat.sub_le_of_le_add (by omega)) i))
            (∑ i : Fin k, γ (Fin.castLE hk i))) ∧
        (∑ i : Fin (n + 1), α i) = r₁ + ∑ i : Fin n, β i := by
  have htail_minor : ∀ (t : ℕ) (ht : t ≤ n),
      (Matrix.minorGcdAt (Matrix.tailBlock H)) t = p ^ (∑ i : Fin t, β (Fin.castLE ht i)) :=
        fun t ht ↦ by
    rw [← Matrix.prod_invariantFactor_eq_minorGcdAt (Matrix.IsRowHNF.det_ne_zero
      (Matrix.IsRowHNF.tailBlock hH)) ht]
    have hc : (∏ i : Fin t, (Matrix.invariantFactor (Matrix.tailBlock H)) i) =
        ∏ i : Fin t, p ^ β (Fin.castLE ht i) :=
      Finset.prod_congr rfl fun i _ ↦ hβ (Fin.castLE ht i)
    rw [hc, Finset.prod_pow_eq_pow_sum]
  have hdet_H : H.det.natAbs = p ^ (r₁ + ∑ i : Fin n, β i) := by
    rw [Matrix.det_of_col_zero
        (fun i ↦ (Matrix.IsRowHNF.isUpperTriangular hH) (OrderDual.toDual_lt_toDual.mpr
          (Fin.succ_pos i))),
      h0, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
      ← Matrix.minorGcdAt_eq_natAbs_det (Matrix.tailBlock H), htail_minor n le_rfl, ← pow_add]
    rfl
  have hminor_k : ∀ (k : ℕ) (hk : k ≤ n), 1 ≤ k →
      (Matrix.minorGcdAt H) k =
        p ^ min (r₁ + ∑ i : Fin (k - 1), β (Fin.castLE (Nat.sub_le_of_le_add (by omega)) i))
          (∑ i : Fin k, γ (Fin.castLE hk i)) := fun k hk hk1 ↦ by
    rw [(Matrix.IsRowHNF.minorGcdAt_eq_gcd hH) hk1, h0, Int.toNat_pow_of_nonneg (Nat.cast_nonneg p),
      Int.toNat_natCast, htail_minor (k - 1) (by omega), ← pow_add, hγ k hk hk1, nat_gcd_pow_pow]
  constructor
  · intro hα
    have hH_minor : ∀ (t : ℕ) (ht : t ≤ n + 1),
        (Matrix.minorGcdAt H) t = p ^ (∑ i : Fin t, α (Fin.castLE ht i)) := fun t ht ↦ by
      rw [← Matrix.prod_invariantFactor_eq_minorGcdAt (Matrix.IsRowHNF.det_ne_zero hH) ht]
      have hc : (∏ i : Fin t, (Matrix.invariantFactor H) i) = ∏ i : Fin
        t, p ^ α (Fin.castLE ht i) :=
        Finset.prod_congr rfl fun i _ ↦ hα (Fin.castLE ht i)
      rw [hc, Finset.prod_pow_eq_pow_sum]
    refine ⟨fun k hk hk1 ↦ Nat.pow_right_injective hp.one_lt ?_,
      Nat.pow_right_injective hp.one_lt ?_⟩
    · dsimp only; rw [← hH_minor k (Nat.le_succ_of_le hk), hminor_k k hk hk1]
    · dsimp only
      have htop := hH_minor (n + 1) le_rfl
      rw [Matrix.minorGcdAt_eq_natAbs_det, hdet_H] at htop; exact htop.symm
  · rintro ⟨hmin, hsum⟩
    have hH_minor : ∀ (t : ℕ) (ht : t ≤ n + 1),
        (Matrix.minorGcdAt H) t = p ^ (∑ i : Fin t, α (Fin.castLE ht i)) := fun t ht ↦ by
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · simp
      · rcases eq_or_lt_of_le ht with rfl | hlt
        · rw [Matrix.minorGcdAt_eq_natAbs_det, hdet_H,
            show (∑ i : Fin (n + 1), α (Fin.castLE le_rfl i)) = ∑ i : Fin (n + 1), α i from rfl,
            hsum]
        · rw [hminor_k t (Nat.lt_succ_iff.mp hlt) ht_pos, ← hmin t (Nat.lt_succ_iff.mp hlt) ht_pos]
    intro j
    rw [Matrix.invariantFactor_def, hH_minor (j.1 + 1) j.isLt, hH_minor j.1 j.isLt.le,
      show (∑ i : Fin (j.1 + 1), α (Fin.castLE j.isLt i)) =
        (∑ i : Fin j.1, α (Fin.castLE j.isLt.le i)) + α j by rw [Fin.sum_univ_castSucc]; rfl,
      pow_add]
    exact Nat.mul_div_cancel_left _ (pow_pos hp.pos _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ] {n : ℕ}

/-- Prime-power invariant-factor descent criterion (for given partitions `β` and `γ`): let `S` be a
sublattice of `Λ` whose row-HNF matrix in `b` has diagonal entries `p ^ r i`. Assuming
`S.tailDescent b ∈ 𝒮_β(p)` and `(S.tailDescent b).adjoinVec (S.headLift b) ∈ 𝒮_γ(p)`, `S` belongs
to `𝒮_α(p)` if and only if `(4.1)` and `(4.2)` hold. -/
theorem Sublattice.mem_primePowerClass_iff_of_tail_adjoin {p : ℕ} (hp : p.Prime)
    (b : Module.Basis (Fin (n + 1)) ℤ Λ) (S : Sublattice Λ) (r : Fin (n + 1) → ℕ)
    (hr : ∀ i : Fin (n + 1), (sublatticeEquivHNF b S.index ⟨S, rfl⟩).1 i i = (p ^ r i : ℤ))
    {r_β r_γ : ℕ} (α : PartitionTuple (n + 1) (∑ i, r i))
    (β : PartitionTuple n r_β) (γ : PartitionTuple n r_γ)
    (hβ : (S.tailDescent b).invariantFactor =
      fun i ↦ p ^ PartitionTuple.castDim (finrank_tailSubspace b).symm β i)
    (hγ : ((S.tailDescent b).adjoinVec (S.headLift b)).invariantFactor =
      fun i ↦ p ^ PartitionTuple.castDim (finrank_tailSubspace b).symm γ i) :
    (S.invariantFactor = fun i ↦ p ^ PartitionTuple.castDim (finrank_eq_of_basis b).symm α i) ↔
      (∀ (k : ℕ) (hk : k ≤ n), 1 ≤ k →
        (∑ i : Fin k, α (Fin.castLE (Nat.le_succ_of_le hk) i)) =
          min (r 0 + ∑ i : Fin (k - 1), β (Fin.castLE (Nat.sub_le_of_le_add (by omega)) i))
            (∑ i : Fin k, γ (Fin.castLE hk i))) ∧
        (∑ i : Fin (n + 1), α i) = r 0 + ∑ i : Fin n, β i := by
  set H := sublatticeEquivHNF b S.index ⟨S, rfl⟩
  have hrow := rowLattice_sublatticeEquivHNF b S.index ⟨S, rfl⟩
  have hS_iff :
      (S.invariantFactor = fun i ↦ p ^ PartitionTuple.castDim (finrank_eq_of_basis b).symm α i) ↔
        ∀ i : Fin (n + 1), (Matrix.invariantFactor H.1) i = p ^ α i := by
    refine ⟨fun hS i ↦ ?_, fun hH ↦ funext fun i ↦ ?_⟩
    · rw [S.invariantFactor_eq_of_rowLattice_eq b (finrank_eq_of_basis b).symm hrow i, congrFun hS]
      simp
    · let j : Fin (n + 1) := Fin.cast (finrank_eq_of_basis b) i
      have hj := S.invariantFactor_eq_of_rowLattice_eq b (finrank_eq_of_basis b).symm hrow j
      simpa [j] using hj.symm.trans (hH j)
  have hβ_mat : ∀ i : Fin n, (Matrix.invariantFactor (Matrix.tailBlock H.1)) i = p ^ β i :=
    fun i ↦ by
    rw [(S.tailDescent b).invariantFactor_eq_of_rowLattice_eq (tailBasis b)
      (finrank_tailSubspace b).symm (S.rowLattice_tailBlock_sublatticeEquivHNF b) i, congrFun hβ]
    simp
  let S_adj := (S.tailDescent b).adjoinVec (S.headLift b)
  let K := sublatticeEquivHNF (tailBasis b) S_adj.index ⟨S_adj, rfl⟩
  have hK_inv : ∀ i : Fin n, (Matrix.invariantFactor K.1) i = p ^ γ i := fun i ↦ by
    rw [S_adj.invariantFactor_eq_of_rowLattice_eq (tailBasis b) (finrank_tailSubspace b).symm
      (rowLattice_sublatticeEquivHNF (tailBasis b) S_adj.index ⟨S_adj, rfl⟩) i, congrFun hγ]
    simp
  have hγ_minor : ∀ (k : ℕ) (hk : k ≤ n), 1 ≤ k →
      (Matrix.minorGcdAt (Matrix.dropColZero H.1)) k = p ^ (∑ i : Fin k, γ (Fin.castLE hk i)) :=
        fun k hk _ ↦ by
    have hrl : (Matrix.rowLattice (Matrix.dropColZero H.1)) = (Matrix.rowLattice K.1) :=
      (S.rowLattice_dropColZero_sublatticeEquivHNF b).trans
        (rowLattice_sublatticeEquivHNF (tailBasis b) S_adj.index ⟨S_adj, rfl⟩).symm
    rw [Matrix.minorGcdAt_eq_of_rowLattice_eq hrl k,
      ← Matrix.prod_invariantFactor_eq_minorGcdAt (Matrix.IsRowHNF.det_ne_zero K.isRowHNF) hk]
    have hc : (∏ i : Fin k, (Matrix.invariantFactor K.1) i) = ∏ i : Fin
      k, p ^ γ (Fin.castLE hk i) :=
      Finset.prod_congr rfl fun i _ ↦ hK_inv (Fin.castLE hk i)
    rw [hc, Finset.prod_pow_eq_pow_sum]
  rw [hS_iff]
  exact IsRowHNF.invariantFactor_eq_prime_pow_iff hp H.isRowHNF (hr 0) α β γ hβ_mat hγ_minor

/-- Existential-partition form of the prime-power invariant-factor descent criterion: `S ∈ 𝒮_α(p)`
if and only if there exist partitions `β` and `γ` such that `S.tailDescent b ∈ 𝒮_β(p)`,
`(S.tailDescent b).adjoinVec (S.headLift b) ∈ 𝒮_γ(p)`, and `(4.1)`–`(4.2)` hold. -/
theorem Sublattice.mem_primePowerClass_iff_exists_tail_adjoin {p : ℕ} (hp : p.Prime)
    (b : Module.Basis (Fin (n + 1)) ℤ Λ) (S : Sublattice Λ) (r : Fin (n + 1) → ℕ)
    (hr : ∀ i : Fin (n + 1), (sublatticeEquivHNF b S.index ⟨S, rfl⟩).1 i i = (p ^ r i : ℤ))
    (α : PartitionTuple (n + 1) (∑ i, r i)) :
    (S.invariantFactor = fun i ↦ p ^ PartitionTuple.castDim (finrank_eq_of_basis b).symm α i) ↔
      ∃ (r_β r_γ : ℕ) (β : PartitionTuple n r_β) (γ : PartitionTuple n r_γ),
        (S.tailDescent b).invariantFactor =
          (fun i ↦ p ^ PartitionTuple.castDim (finrank_tailSubspace b).symm β i) ∧
        ((S.tailDescent b).adjoinVec (S.headLift b)).invariantFactor =
          (fun i ↦ p ^ PartitionTuple.castDim (finrank_tailSubspace b).symm γ i) ∧
        (∀ (k : ℕ) (hk : k ≤ n), 1 ≤ k →
          (∑ i : Fin k, α (Fin.castLE (Nat.le_succ_of_le hk) i)) =
            min (r 0 + ∑ i : Fin (k - 1), β (Fin.castLE (Nat.sub_le_of_le_add (by omega)) i))
              (∑ i : Fin k, γ (Fin.castLE hk i))) ∧
        (∑ i : Fin (n + 1), α i) = r 0 + ∑ i : Fin n, β i := by
  have exists_part : ∀ T : Sublattice (tailLattice b), (∃ s : ℕ, T.index = p ^ s) →
      ∃ (s : ℕ) (π : PartitionTuple n s),
        T.invariantFactor =
          fun i ↦ p ^ PartitionTuple.castDim (finrank_tailSubspace b).symm π i := by
    rintro T ⟨s, hs⟩
    have hpow : ∀ i,
      p ^ (T.invariantFactor i).factorization p = T.invariantFactor i :=
        fun i ↦ by
      have hdvd : T.invariantFactor i ∣ p ^ s :=
        (hs ▸ T.prod_invariantFactor_eq_index) ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      rw [hk, hp.factorization_pow, Finsupp.single_eq_same]
    have hs_fac : (p ^ s).factorization p = s := by
      rw [hp.factorization_pow, Finsupp.single_eq_same]
    let π₁ : PartitionTuple (Module.finrank ℝ (tailSubspace b)) s :=
      ⟨fun i ↦ (T.invariantFactor i).factorization p,
        ⟨fun i j hij ↦ (Nat.factorization_le_iff_dvd (T.invariantFactor_pos i).ne'
            (T.invariantFactor_pos j).ne').mpr (T.invariantFactor_dvd hij) p,
         by rw [← hs_fac, ← hs, ← T.prod_invariantFactor_eq_index,
             Nat.factorization_prod fun i _ ↦ (T.invariantFactor_pos i).ne']; simp⟩⟩
    refine ⟨s, PartitionTuple.castDim (finrank_tailSubspace b) π₁, funext fun i ↦ ?_⟩
    rw [PartitionTuple.castDim_apply, PartitionTuple.castDim_apply]
    simpa [π₁] using (hpow i).symm
  have hT₁_pow : ∃ s : ℕ, (S.tailDescent b).index = p ^ s := ⟨∑ i : Fin n, r i.succ, by
    set H := sublatticeEquivHNF b S.index ⟨S, rfl⟩
    set H' := sublatticeEquivHNF (tailBasis b) (S.tailDescent b).index ⟨S.tailDescent b, rfl⟩
    refine Nat.cast_inj (R := ℤ) |>.mp ?_
    rw [← H'.det_eq, S.sublatticeEquivHNF_tailDescent b,
      (Matrix.IsRowHNF.det_eq_prod_diag (Matrix.IsRowHNF.tailBlock H.isRowHNF))]
    push_cast; rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ ↦ hr i.succ⟩
  have hT₂_pow : ∃ s : ℕ, ((S.tailDescent b).adjoinVec (S.headLift b)).index = p ^ s := by
    obtain ⟨s₁, hs₁⟩ := hT₁_pow
    let T₁ := S.tailDescent b; let T₂ := T₁.adjoinVec (S.headLift b)
    have hmul := AddSubgroup.relIndex_mul_index
      (show (T₁.toSubmodule.comap (tailLattice b).subtype).toAddSubgroup ≤
        (T₂.toSubmodule.comap (tailLattice b).subtype).toAddSubgroup from
          Submodule.comap_mono (T₁.le_adjoinVec (S.headLift b)))
    have hdvd : T₂.index ∣ p ^ s₁ :=
      ⟨_, by rw [← hs₁, T₁.index_def, T₂.index_def, ← hmul, mul_comm]⟩
    obtain ⟨s₂, _, hs₂⟩ := (Nat.dvd_prime_pow hp).mp hdvd; exact ⟨s₂, hs₂⟩
  obtain ⟨r_β, β, hβ⟩ := exists_part _ hT₁_pow
  obtain ⟨r_γ, γ, hγ⟩ := exists_part _ hT₂_pow
  exact ⟨fun hS ↦ ⟨r_β, r_γ, β, γ, hβ, hγ,
      (S.mem_primePowerClass_iff_of_tail_adjoin hp b r hr α β γ hβ hγ).mp hS⟩,
    fun ⟨_, _, β', γ', hβ', hγ', hmin, hsum⟩ ↦
      (S.mem_primePowerClass_iff_of_tail_adjoin hp b r hr α β' γ' hβ' hγ').mpr ⟨hmin, hsum⟩⟩

end PrimePowerDescent

end ZLattice

end Papers.arxiv_2310_12519
