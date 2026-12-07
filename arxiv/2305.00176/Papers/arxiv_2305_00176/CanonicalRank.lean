/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuzhao Hua, "Canonical forms for a class
   of pairs of commuting nilpotent matrices under simultaneous similarity", arXiv:2305.00176
   (v1), https://arxiv.org/abs/2305.00176. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00176.Basic

import Mathlib.Tactic.LinearCombination

/-!
# Canonical Rank and Stabilizer Invariance (`Lemma 2.1` and `Lemma 2.2`)

Formalizes the normal-form reduction of indecomposable elements of the nilpotent commutator
`NilC(J_m ⊕ J_n)` (`0 < n < m`, `s = m - n ≥ 1`), the definition of canonical rank `r`, and
invariance of canonical rank under conjugation by `Stab(J_m ⊕ J_n)`:

1. **Elementary shear transformations in `Stab(J_m ⊕ J_n)`**:
   `upperShearUnit` and `lowerShearUnit` together with their explicit conjugation action on
   `shortFormMatrix` coordinates and recursive annihilating sequences `annihilateSeq`.
2. **Structure of indecomposable elements (`Lemma 2.1`)**:
   `exists_canonicalRank_witness_of_isIndecomposablePair` proves that if `(J_m ⊕ J_n, B)` is an
   indecomposable commuting nilpotent pair (`0 < n < m`), then there exists `1 ≤ r ≤ n` such that
   `(b_{n-r}, c_{n-r}) ≠ (0, 0)`, `(b_i, c_i) = (0, 0)` for `0 ≤ i < n - r`, and `d_i = a_i` for
   `1 ≤ i ≤ n - r`.
3. **Canonical rank and stabilizer invariance (`Lemma 2.2`)**:
   `canonicalRank`, `canonicalRank_spec_of_isIndecomposablePair`,
   `stabilizerSubgroup_conj_leading_coeffs`, and `canonicalRank_conj_eq`.

## Main declarations

* `Papers.arxiv_2305_00176.upperShearUnit`, `Papers.arxiv_2305_00176.lowerShearUnit`.
* `Papers.arxiv_2305_00176.exists_canonicalRank_witness_of_isIndecomposablePair`.
* `Papers.arxiv_2305_00176.canonicalRank`,
  `Papers.arxiv_2305_00176.canonicalRank_eq_zero_of_isDecomposablePair`,
  `Papers.arxiv_2305_00176.one_le_canonicalRank_of_isIndecomposablePair`,
  `Papers.arxiv_2305_00176.canonicalRank_le_right`,
  `Papers.arxiv_2305_00176.canonicalRank_spec_of_isIndecomposablePair`.
* `Papers.arxiv_2305_00176.stabilizerSubgroup_conj_leading_coeffs`,
  `Papers.arxiv_2305_00176.canonicalRank_conj_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.00176v1`):
* Lemma 2.1 (`main.tex:201-255`).
* Definition of canonical rank (`main.tex:257`).
* Lemma 2.2 (`main.tex:260-303`).

## Formalization Notes

* Lemma 2.1 (`main.tex:201-217`) states only `s = m - n ≥ 1` without explicitly stating `n ≥ 1`;
  when `n = 0` and `m = 1`, `(J_1 ⊕ J_0, 0)` is indecomposable
  (`indecomposable_twoJordanBlock_one_zero` in `Appendix.lean`), so `1 ≤ r ≤ 0` is empty. Thus
  `exists_canonicalRank_witness_of_isIndecomposablePair` adds `hn : 0 < n` (`n ≥ 1`). By contrast,
  Lemma 2.2 (`main.tex:260-263`) holds unconditionally for all `n < m` (`canonicalRank_conj_eq`)
  because `canonicalRank` evaluates to `0` when `n = 0`.
* In the proofs of Lemma 2.2 (`main.tex:302`) and Theorem 3.1 (`main.tex:385`), the leading-entry
  transformation is written `(b'_{n-r}, c'_{n-r}) = (b_{n-r} w_0, c_{n-r} w_0^{-1})`, omitting the
  `x_0^{-1}` and `x_0` factors from the upper-left diagonal entry `x_0 ≠ 0` of `X ∈ Stab(J_m ⊕ J_n)`
  (see `leading_coeffs_literal_counterexample` in `Appendix.lean`). The exact transformation
  `(b_{n-r} w_0 x_0^{-1}, c_{n-r} x_0 w_0^{-1})` is proved in
  `stabilizerSubgroup_conj_leading_coeffs` and preserves `(b'_{n-r}, c'_{n-r}) ≠ (0, 0)`.
-/

public section

namespace Papers.arxiv_2305_00176

open Matrix

/-! ### 1. Polynomial sequence helpers and elementary shear units in `Stab(J_m ⊕ J_n)` -/

section ShearTransformations

/-- Unit impulse sequence `1` at `0` and `0` elsewhere. -/
def deltaZero {R : Type*} [Zero R] [One R] (k : ℕ) : R :=
  if k = 0 then 1 else 0

/-- Definitional expansion of `deltaZero`. -/
theorem deltaZero_def {R : Type*} [Zero R] [One R] (k : ℕ) :
    deltaZero (R := R) k = if k = 0 then 1 else 0 := by
  unfold deltaZero; rfl

@[simp]
theorem polyMul_deltaZero_left {R : Type*} [Semiring R] (p : ℕ → R) (k : ℕ) :
    polyMul deltaZero p k = p k := by
  rw [polyMul_def, Finset.sum_eq_single 0]
  · simp [deltaZero]
  · intro i _ hi0
    simp [deltaZero, hi0]
  · intro hmem
    exact False.elim (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ k)))

@[simp]
theorem polyMul_deltaZero_right {R : Type*} [Semiring R] (p : ℕ → R) (k : ℕ) :
    polyMul p deltaZero k = p k := by
  rw [polyMul_def, Finset.sum_eq_single k]
  · simp [deltaZero]
  · intro i hi hik
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : k - i ≠ 0 := by omega
    simp [deltaZero, hsub]
  · intro hmem
    exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self k)))

@[simp]
theorem polyMul_zero_left {R : Type*} [Semiring R] (p : ℕ → R) (k : ℕ) :
    polyMul 0 p k = 0 := by
  simp [polyMul_def]

@[simp]
theorem polyMul_zero_right {R : Type*} [Semiring R] (p : ℕ → R) (k : ℕ) :
    polyMul p 0 k = 0 := by
  simp [polyMul_def]

theorem polyMul_eq_zero_of_right_vanish {R : Type*} [Semiring R] {p q : ℕ → R} {u : ℕ}
    (hq : ∀ i < u, q i = 0) {k : ℕ} (hk : k < u) :
    polyMul p q k = 0 := by
  rw [polyMul_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hq (k - i) (by omega), mul_zero]

theorem polyMul_eq_zero_of_left_vanish {R : Type*} [Semiring R] {p q : ℕ → R} {u : ℕ}
    (hp : ∀ i < u, p i = 0) {k : ℕ} (hk : k < u) :
    polyMul p q k = 0 := by
  rw [polyMul_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hp i (by omega), zero_mul]

/-- Upper-right block-triangular shear matrix `shortFormMatrix m n deltaZero y 0 deltaZero` in
`Stab(J_m ⊕ J_n)`. -/
def upperShearMat (m n : ℕ) {R : Type*} [Semiring R] (y : ℕ → R) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  shortFormMatrix m n deltaZero y 0 deltaZero

/-- Definitional expansion of `upperShearMat`. -/
theorem upperShearMat_def (m n : ℕ) {R : Type*} [Semiring R] (y : ℕ → R) :
    upperShearMat m n y = shortFormMatrix m n deltaZero y 0 deltaZero := by
  unfold upperShearMat; rfl

theorem upperShearMat_mul_neg {m n : ℕ} {R : Type*} [Ring R] (hnm : n ≤ m) (y : ℕ → R) :
    upperShearMat m n y * upperShearMat m n (-y) = 1 := by
  rw [upperShearMat, upperShearMat, shortFormMatrix_mul hnm, ← shortFormMatrix_one m n R]
  refine shortFormMatrix_congr ?_ ?_ ?_ ?_
  · intro k _
    simp [deltaZero, polyShift_apply]
  · intro k _
    rw [polyMul_deltaZero_left, polyMul_deltaZero_right]
    simp
  · intro k _
    simp
  · intro k _
    simp [deltaZero, polyShift_apply]

/-- Invertible upper-right shear `upperShearUnit hnm y ∈ stabilizerSubgroup (twoJordanBlock m n R)`
with explicit inverse `upperShearMat m n (-y)`. -/
def upperShearUnit {m n : ℕ} {R : Type*} [Ring R] (hnm : n ≤ m) (y : ℕ → R) :
    (Matrix (Fin (m + n)) (Fin (m + n)) R)ˣ where
  val := upperShearMat m n y
  inv := upperShearMat m n (-y)
  val_inv := upperShearMat_mul_neg hnm y
  inv_val := by
    have h := upperShearMat_mul_neg hnm (-y)
    rwa [neg_neg] at h

/-- Underlying matrix of `upperShearUnit`. -/
@[simp]
theorem upperShearUnit_val {m n : ℕ} {R : Type*} [Ring R] (hnm : n ≤ m) (y : ℕ → R) :
    (upperShearUnit hnm y).val = upperShearMat m n y := by
  dsimp [upperShearUnit]

/-- Inverse matrix of `upperShearUnit`. -/
theorem upperShearUnit_inv {m n : ℕ} {R : Type*} [Ring R] (hnm : n ≤ m) (y : ℕ → R) :
    (upperShearUnit hnm y).inv = upperShearMat m n (-y) := by
  dsimp [upperShearUnit]

theorem upperShearUnit_mem_stabilizerSubgroup {m n : ℕ} {R : Type*} [Ring R] (hnm : n ≤ m)
    (y : ℕ → R) :
    upperShearUnit hnm y ∈ stabilizerSubgroup (twoJordanBlock m n R) := by
  apply mem_stabilizerSubgroup_of_commute
  rw [commute_twoJordanBlock_iff hnm]
  exact shortFormMatrix_congr (fun _ hk ↦ by simp [upperShearUnit, upperShearMat, hk])
    (fun _ hk ↦ by simp [upperShearUnit, upperShearMat, hk])
    (fun _ hk ↦ by simp [upperShearUnit, upperShearMat, hk])
    (fun _ hk ↦ by simp [upperShearUnit, upperShearMat, hk])

/-- Lower-left block-triangular shear matrix `shortFormMatrix m n deltaZero 0 z deltaZero` in
`Stab(J_m ⊕ J_n)`. -/
def lowerShearMat (m n : ℕ) {R : Type*} [Semiring R] (z : ℕ → R) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  shortFormMatrix m n deltaZero 0 z deltaZero

/-- Definitional expansion of `lowerShearMat`. -/
theorem lowerShearMat_def (m n : ℕ) {R : Type*} [Semiring R] (z : ℕ → R) :
    lowerShearMat m n z = shortFormMatrix m n deltaZero 0 z deltaZero := by
  unfold lowerShearMat; rfl

theorem lowerShearMat_mul_neg {m n : ℕ} {R : Type*} [Ring R] (hnm : n ≤ m) (z : ℕ → R) :
    lowerShearMat m n z * lowerShearMat m n (-z) = 1 := by
  rw [lowerShearMat, lowerShearMat, shortFormMatrix_mul hnm, ← shortFormMatrix_one m n R]
  refine shortFormMatrix_congr ?_ ?_ ?_ ?_
  · intro k _
    simp [deltaZero, polyShift_apply]
  · intro k _
    simp
  · intro k _
    rw [polyMul_deltaZero_left, polyMul_deltaZero_right]
    simp
  · intro k _
    simp [deltaZero, polyShift_apply]

/-- Invertible lower-left shear `lowerShearUnit hnm z ∈ stabilizerSubgroup (twoJordanBlock m n R)`
with explicit inverse `lowerShearMat m n (-z)`. -/
def lowerShearUnit {m n : ℕ} {R : Type*} [Ring R] (hnm : n ≤ m) (z : ℕ → R) :
    (Matrix (Fin (m + n)) (Fin (m + n)) R)ˣ where
  val := lowerShearMat m n z
  inv := lowerShearMat m n (-z)
  val_inv := lowerShearMat_mul_neg hnm z
  inv_val := by
    have h := lowerShearMat_mul_neg hnm (-z)
    rwa [neg_neg] at h

/-- Underlying matrix of `lowerShearUnit`. -/
@[simp]
theorem lowerShearUnit_val {m n : ℕ} {R : Type*} [Ring R] (hnm : n ≤ m) (z : ℕ → R) :
    (lowerShearUnit hnm z).val = lowerShearMat m n z := by
  dsimp [lowerShearUnit]

/-- Inverse matrix of `lowerShearUnit`. -/
theorem lowerShearUnit_inv {m n : ℕ} {R : Type*} [Ring R] (hnm : n ≤ m) (z : ℕ → R) :
    (lowerShearUnit hnm z).inv = lowerShearMat m n (-z) := by
  dsimp [lowerShearUnit]

theorem lowerShearUnit_mem_stabilizerSubgroup {m n : ℕ} {R : Type*} [Ring R] (hnm : n ≤ m)
    (z : ℕ → R) :
    lowerShearUnit hnm z ∈ stabilizerSubgroup (twoJordanBlock m n R) := by
  apply mem_stabilizerSubgroup_of_commute
  rw [commute_twoJordanBlock_iff hnm]
  exact shortFormMatrix_congr (fun _ hk ↦ by simp [lowerShearUnit, lowerShearMat, hk])
    (fun _ hk ↦ by simp [lowerShearUnit, lowerShearMat, hk])
    (fun _ hk ↦ by simp [lowerShearUnit, lowerShearMat, hk])
    (fun _ hk ↦ by simp [lowerShearUnit, lowerShearMat, hk])

/-- Exact block-coefficient formulas for conjugation by `upperShearUnit hnm y` on
`shortFormMatrix m n a b c d` for all `k < n`. -/
theorem upperShearUnit_conj_coeffs {m n : ℕ} {R : Type*} [CommRing R] (hnm : n ≤ m)
    (y a b c d : ℕ → R) :
    let B' := (upperShearUnit hnm y).inv * shortFormMatrix m n a b c d * (upperShearUnit hnm y).val
    ∀ k < n,
      coeffA B' k = a k + polyShift (m - n) (polyMul (-y) c) k ∧
      coeffB hnm B' k =
        polyMul (fun i ↦ a i + polyShift (m - n) (polyMul (-y) c) i) y k +
          (b k + polyMul (-y) d k) ∧
      coeffC hnm B' k = c k ∧
      coeffD B' k = polyShift (m - n) (polyMul c y) k + d k := by
  intro B' k hk
  have hprod : B' = shortFormMatrix m n
      (fun j ↦ (a j + polyShift (m - n) (polyMul (-y) c) j) +
        polyShift (m - n) (polyMul (b + polyMul (-y) d) 0) j)
      (fun j ↦ polyMul (fun i ↦ a i + polyShift (m - n) (polyMul (-y) c) i) y j +
        (b j + polyMul (-y) d j))
      c
      (fun j ↦ polyShift (m - n) (polyMul c y) j + d j) := by
    dsimp only [B', upperShearUnit, upperShearMat]
    rw [shortFormMatrix_mul hnm, shortFormMatrix_mul hnm]
    refine shortFormMatrix_congr (fun j _ ↦ ?_) (fun j _ ↦ ?_) (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · simp
    · simp
    · simp
    · simp
  have hkm : k < m := lt_of_lt_of_le hk hnm
  rw [hprod, coeffA_shortFormMatrix _ _ _ _ hkm, coeffB_shortFormMatrix hnm _ _ _ _ hk,
    coeffC_shortFormMatrix hnm _ _ _ _ hk, coeffD_shortFormMatrix _ _ _ _ hk]
  refine ⟨?_, rfl, rfl, rfl⟩
  have hzero : polyShift (m - n) (polyMul (b + polyMul (-y) d) 0) k = 0 := by
    rw [polyShift_apply]
    split_ifs
    · exact polyMul_zero_right _ _
    · rfl
  rw [hzero, add_zero]

/-- Exact block-coefficient formulas for conjugation by `lowerShearUnit hnm z` on
`shortFormMatrix m n a b c d` for all `k < n`. -/
theorem lowerShearUnit_conj_coeffs {m n : ℕ} {R : Type*} [CommRing R] (hnm : n ≤ m)
    (z a b c d : ℕ → R) :
    let B' := (lowerShearUnit hnm z).inv * shortFormMatrix m n a b c d * (lowerShearUnit hnm z).val
    ∀ k < n,
      coeffA B' k = a k + polyShift (m - n) (polyMul b z) k ∧
      coeffB hnm B' k = b k ∧
      coeffC hnm B' k =
        (polyMul (-z) a k + c k) +
          polyMul (fun i ↦ polyShift (m - n) (polyMul (-z) b) i + d i) z k ∧
      coeffD B' k = polyShift (m - n) (polyMul (-z) b) k + d k := by
  intro B' k hk
  have hprod : B' = shortFormMatrix m n
      (fun j ↦ a j + polyShift (m - n) (polyMul b z) j)
      b
      (fun j ↦ (polyMul (-z) a j + c j) +
        polyMul (fun i ↦ polyShift (m - n) (polyMul (-z) b) i + d i) z j)
      (fun j ↦ polyShift (m - n) (polyMul (-z) b) j + d j) := by
    dsimp only [B', lowerShearUnit, lowerShearMat]
    rw [shortFormMatrix_mul hnm, shortFormMatrix_mul hnm]
    refine shortFormMatrix_congr (fun j _ ↦ ?_) (fun j _ ↦ ?_) (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · simp
    · simp
    · simp
    · simp
  have hkm : k < m := lt_of_lt_of_le hk hnm
  rw [hprod, coeffA_shortFormMatrix _ _ _ _ hkm, coeffB_shortFormMatrix hnm _ _ _ _ hk,
    coeffC_shortFormMatrix hnm _ _ _ _ hk, coeffD_shortFormMatrix _ _ _ _ hk]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Sequence supported at a single index `t` with value `val`. -/
def singleSeq {R : Type*} [Zero R] (t : ℕ) (val : R) (i : ℕ) : R :=
  if i = t then val else 0

/-- Definitional expansion of `singleSeq`. -/
theorem singleSeq_def {R : Type*} [Zero R] (t : ℕ) (val : R) (i : ℕ) :
    singleSeq t val i = if i = t then val else 0 := by
  unfold singleSeq; rfl

theorem polyMul_singleSeq_left {R : Type*} [Semiring R] (t : ℕ) (val : R) (f : ℕ → R) (k : ℕ) :
    polyMul (singleSeq t val) f k = if t ≤ k then val * f (k - t) else 0 := by
  rw [polyMul_def]
  split_ifs with htk
  · rw [Finset.sum_eq_single t]
    · simp [singleSeq]
    · intro i _ hit
      simp [singleSeq, hit]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le htk)))
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hit : i ≠ t := by omega
    simp [singleSeq, hit]

/-- Single-step progressive elimination of `(b_q, c_q)` (`p ≤ q < n`) when `a_i = d_i` for
`i < p` and `a_p ≠ d_p` (`main.tex:238-243`). -/
theorem exists_step_annihilate_bc {m n p q : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hpq : p ≤ q) (hqn : q < n)
    {B : Matrix (Fin (m + n)) (Fin (m + n)) K}
    (hB : B ∈ nilpotentCommutator (twoJordanBlock m n K))
    (hbc : ∀ i < q, coeffB (Nat.le_of_lt hmn) B i = 0 ∧ coeffC (Nat.le_of_lt hmn) B i = 0)
    (had_lt : ∀ i < p, coeffA B i = coeffD B i)
    (had_ne : coeffA B p ≠ coeffD B p) :
    ∃ W ∈ stabilizerSubgroup (twoJordanBlock m n K),
      let B' := W.inv * B * W.val
      (∀ i < q + 1, coeffB (Nat.le_of_lt hmn) B' i = 0 ∧ coeffC (Nat.le_of_lt hmn) B' i = 0) ∧
      (∀ i < p, coeffA B' i = coeffD B' i) ∧
      coeffA B' p ≠ coeffD B' p := by
  have hnm : n ≤ m := Nat.le_of_lt hmn
  obtain ⟨hcomm, _, _⟩ := (mem_nilpotentCommutator_twoJordanBlock_iff hn hmn B).mp hB
  have hsf := (commute_twoJordanBlock_iff hnm B).mp hcomm
  let δ : K := coeffA B p - coeffD B p
  have hδ : δ ≠ 0 := sub_ne_zero.mpr had_ne
  let t : ℕ := q - p
  let y : ℕ → K := singleSeq t (-(δ⁻¹ * coeffB hnm B q))
  let U : (Matrix (Fin (m + n)) (Fin (m + n)) K)ˣ := upperShearUnit hnm y
  let B₁ : Matrix (Fin (m + n)) (Fin (m + n)) K := U.inv * B * U.val
  have hB₁_sf_eq : B₁ = (upperShearUnit hnm y).inv *
      shortFormMatrix m n (coeffA B) (coeffB hnm B) (coeffC hnm B) (coeffD B) *
      (upperShearUnit hnm y).val := by
    dsimp only [B₁, U]
    nth_rw 1 [hsf]
  have hconj₁ := upperShearUnit_conj_coeffs hnm y
      (coeffA B) (coeffB hnm B) (coeffC hnm B) (coeffD B)
  have hsh_c : ∀ f : ℕ → K, ∀ j ≤ q, polyShift (m - n) (polyMul f (coeffC hnm B)) j = 0 := by
    intro f j hj
    rw [polyShift_apply]
    split_ifs with hsk
    · exact polyMul_eq_zero_of_right_vanish (fun i hi ↦ (hbc i (by omega)).2) (by omega)
    · rfl
  have hB₁_ad : ∀ j ≤ p, coeffA B₁ j = coeffA B j ∧ coeffD B₁ j = coeffD B j := by
    intro j hj
    have hjq : j ≤ q := le_trans hj hpq
    have hjn : j < n := lt_of_le_of_lt hjq hqn
    rw [hB₁_sf_eq]
    obtain ⟨ha1, _, _, hd1⟩ := hconj₁ j hjn
    refine ⟨?_, ?_⟩
    · rw [ha1, hsh_c (-y) j hjq, add_zero]
    · have hsh_cy : polyShift (m - n) (polyMul (coeffC hnm B) y) j = 0 := by
        rw [polyShift_apply]
        split_ifs with hsk
        · exact polyMul_eq_zero_of_left_vanish (fun i hi ↦ (hbc i (by omega)).2) (by omega)
        · rfl
      rw [hd1, hsh_cy, zero_add]
  have hB₁_bc : ∀ j ≤ q,
      (j < q → coeffB hnm B₁ j = 0) ∧ coeffC hnm B₁ j = coeffC hnm B j ∧
      (j = q → coeffB hnm B₁ j = 0) := by
    intro j hj
    have hjn : j < n := lt_of_le_of_lt hj hqn
    rw [hB₁_sf_eq]
    obtain ⟨_, hb1, hc1, _⟩ := hconj₁ j hjn
    refine ⟨?_, hc1, ?_⟩
    · intro hjq
      rw [hb1]
      have h1 :
          polyMul (fun i ↦ coeffA B i + polyShift (m - n) (polyMul (-y) (coeffC hnm B)) i) y j =
            polyMul y (coeffA B) j := by
        rw [polyMul_def, polyMul_def, ← Finset.sum_flip]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.sub_sub_self hi_le, hsh_c (-y) (j - i) (by omega), add_zero, mul_comm]
      have h2 : polyMul (-y) (coeffD B) j = -(polyMul y (coeffD B) j) := by
        simp only [polyMul_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      have h3 : polyMul y (coeffA B) j - polyMul y (coeffD B) j =
          polyMul y (fun i ↦ coeffA B i - coeffD B i) j := by
        simp only [polyMul_def, mul_sub, Finset.sum_sub_distrib]
      have hlin : polyMul y (coeffA B) j + (coeffB hnm B j + -polyMul y (coeffD B) j) =
          coeffB hnm B j + polyMul y (fun i ↦ coeffA B i - coeffD B i) j := by
        rw [← h3]
        abel
      rw [h1, h2, hlin]
      dsimp only [y]
      rw [polyMul_singleSeq_left]
      split_ifs with htj
      · rw [had_lt (j - t) (by omega), sub_self, mul_zero, add_zero, (hbc j hjq).1]
      · rw [add_zero, (hbc j hjq).1]
    · intro hjq
      subst j
      rw [hb1]
      have h1 :
          polyMul (fun i ↦ coeffA B i + polyShift (m - n) (polyMul (-y) (coeffC hnm B)) i) y q =
            polyMul y (coeffA B) q := by
        rw [polyMul_def, polyMul_def, ← Finset.sum_flip]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.sub_sub_self hi_le, hsh_c (-y) (q - i) (by omega), add_zero, mul_comm]
      have h2 : polyMul (-y) (coeffD B) q = -(polyMul y (coeffD B) q) := by
        simp only [polyMul_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      have h3 : polyMul y (coeffA B) q - polyMul y (coeffD B) q =
          polyMul y (fun i ↦ coeffA B i - coeffD B i) q := by
        simp only [polyMul_def, mul_sub, Finset.sum_sub_distrib]
      have hlin : polyMul y (coeffA B) q + (coeffB hnm B q + -polyMul y (coeffD B) q) =
          coeffB hnm B q + polyMul y (fun i ↦ coeffA B i - coeffD B i) q := by
        rw [← h3]
        abel
      rw [h1, h2, hlin]
      dsimp only [y]
      rw [polyMul_singleSeq_left]
      have htq : t ≤ q := Nat.sub_le q p
      split_ifs
      have hqt : q - t = p := by omega
      rw [hqt]
      change coeffB hnm B q + -(δ⁻¹ * coeffB hnm B q) * δ = 0
      calc
        coeffB hnm B q + -(δ⁻¹ * coeffB hnm B q) * δ =
            coeffB hnm B q - coeffB hnm B q * (δ⁻¹ * δ) := by ring
        _ = 0 := by rw [inv_mul_cancel₀ hδ, mul_one, sub_self]
  have hB₁_comm : Commute (twoJordanBlock m n K) B₁ := by
    have hB₁_nil : B₁ ∈ nilpotentCommutator (twoJordanBlock m n K) :=
      conj_mem_nilpotentCommutator hB (upperShearUnit_mem_stabilizerSubgroup hnm y)
    rw [commute_iff_eq]
    exact ((mem_nilpotentCommutator_iff).mp hB₁_nil).2
  have hB₁_sf := (commute_twoJordanBlock_iff hnm B₁).mp hB₁_comm
  let z : ℕ → K := singleSeq t (δ⁻¹ * coeffC hnm B₁ q)
  let V : (Matrix (Fin (m + n)) (Fin (m + n)) K)ˣ := lowerShearUnit hnm z
  let B₂ : Matrix (Fin (m + n)) (Fin (m + n)) K := V.inv * B₁ * V.val
  have hB₂_sf_eq : B₂ = (lowerShearUnit hnm z).inv *
      shortFormMatrix m n (coeffA B₁) (coeffB hnm B₁) (coeffC hnm B₁) (coeffD B₁) *
      (lowerShearUnit hnm z).val := by
    dsimp only [B₂, V]
    nth_rw 1 [hB₁_sf]
  have hconj₂ := lowerShearUnit_conj_coeffs hnm z
      (coeffA B₁) (coeffB hnm B₁) (coeffC hnm B₁) (coeffD B₁)
  have hB₁_b_van : ∀ j ≤ q, coeffB hnm B₁ j = 0 := by
    intro j hj
    by_cases hjq : j = q
    · exact (hB₁_bc j hj).2.2 hjq
    · exact (hB₁_bc j hj).1 (by omega)
  have hsh_b₁ : ∀ f : ℕ → K, ∀ j ≤ q, polyShift (m - n) (polyMul f (coeffB hnm B₁)) j = 0 := by
    intro f j hj
    rw [polyShift_apply]
    split_ifs with hsk
    · have hlt : j - (m - n) < q + 1 := by omega
      exact polyMul_eq_zero_of_right_vanish (fun i hi ↦ hB₁_b_van i (by omega)) hlt
    · rfl
  have hB₂_ad : ∀ j ≤ p, coeffA B₂ j = coeffA B₁ j ∧ coeffD B₂ j = coeffD B₁ j := by
    intro j hj
    have hjq : j ≤ q := le_trans hj hpq
    have hjn : j < n := lt_of_le_of_lt hjq hqn
    rw [hB₂_sf_eq]
    obtain ⟨ha2, _, _, hd2⟩ := hconj₂ j hjn
    refine ⟨?_, ?_⟩
    · have hsh_bz : polyShift (m - n) (polyMul (coeffB hnm B₁) z) j = 0 := by
        rw [polyShift_apply]
        split_ifs with hsk
        · have hlt : j - (m - n) < q + 1 := by omega
          exact polyMul_eq_zero_of_left_vanish (fun i hi ↦ hB₁_b_van i (by omega)) hlt
        · rfl
      rw [ha2, hsh_bz, add_zero]
    · rw [hd2, hsh_b₁ (-z) j hjq, zero_add]
  have hB₂_bc : ∀ j < q + 1, coeffB hnm B₂ j = 0 ∧ coeffC hnm B₂ j = 0 := by
    intro j hj
    have hj_le : j ≤ q := Nat.lt_succ_iff.mp hj
    have hjn : j < n := lt_of_le_of_lt hj_le hqn
    rw [hB₂_sf_eq]
    obtain ⟨_, hb2, hc2, _⟩ := hconj₂ j hjn
    refine ⟨hb2.trans (hB₁_b_van j hj_le), ?_⟩
    rw [hc2]
    have h1 :
        polyMul (fun i ↦ polyShift (m - n) (polyMul (-z) (coeffB hnm B₁)) i + coeffD B₁ i) z j =
          polyMul z (coeffD B₁) j := by
      rw [polyMul_def, polyMul_def, ← Finset.sum_flip]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.sub_sub_self hi_le, hsh_b₁ (-z) (j - i) (by omega), zero_add, mul_comm]
    have h2 : polyMul (-z) (coeffA B₁) j = -(polyMul z (coeffA B₁) j) := by
      simp only [polyMul_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have h3 : polyMul z (coeffA B₁) j - polyMul z (coeffD B₁) j =
        polyMul z (fun i ↦ coeffA B₁ i - coeffD B₁ i) j := by
      simp only [polyMul_def, mul_sub, Finset.sum_sub_distrib]
    have h4 : (-(polyMul z (coeffA B₁) j) + coeffC hnm B₁ j) + polyMul z (coeffD B₁) j =
        coeffC hnm B₁ j - polyMul z (fun i ↦ coeffA B₁ i - coeffD B₁ i) j := by
      rw [← h3]
      abel
    rw [h1, h2, h4]
    dsimp only [z]
    rw [polyMul_singleSeq_left]
    split_ifs with htj
    · by_cases hjq : j = q
      · subst j
        have hqt : q - t = p := by omega
        rw [hqt, (hB₁_ad p (le_refl p)).1, (hB₁_ad p (le_refl p)).2]
        change coeffC hnm B₁ q - (δ⁻¹ * coeffC hnm B₁ q) * δ = 0
        calc
          coeffC hnm B₁ q - (δ⁻¹ * coeffC hnm B₁ q) * δ =
              coeffC hnm B₁ q - coeffC hnm B₁ q * (δ⁻¹ * δ) := by ring
          _ = 0 := by rw [inv_mul_cancel₀ hδ, mul_one, sub_self]
      · have hjlt : j < q := by omega
        have hjtp : j - t < p := by omega
        rw [(hB₁_ad (j - t) (Nat.le_of_lt hjtp)).1, (hB₁_ad (j - t) (Nat.le_of_lt hjtp)).2,
          had_lt (j - t) hjtp, sub_self, mul_zero, sub_zero, (hB₁_bc j hj_le).2.1,
          (hbc j hjlt).2]
    · have hjlt : j < q := by omega
      rw [sub_zero, (hB₁_bc j hj_le).2.1, (hbc j hjlt).2]
  refine ⟨U * V, Subgroup.mul_mem _ (upperShearUnit_mem_stabilizerSubgroup hnm y)
    (lowerShearUnit_mem_stabilizerSubgroup hnm z), ?_⟩
  have hB₂_eq : (U * V).inv * B * (U * V).val = B₂ := by
    dsimp only [B₂, B₁]
    change (V.inv * U.inv) * B * (U.val * V.val) = V.inv * (U.inv * B * U.val) * V.val
    simp only [mul_assoc]
  dsimp only
  rw [hB₂_eq]
  refine ⟨hB₂_bc, fun i hi ↦ ?_, ?_⟩
  · rw [(hB₂_ad i (Nat.le_of_lt hi)).1, (hB₂_ad i (Nat.le_of_lt hi)).2,
      (hB₁_ad i (Nat.le_of_lt hi)).1, (hB₁_ad i (Nat.le_of_lt hi)).2]
    exact had_lt i hi
  · rw [(hB₂_ad p (le_refl p)).1, (hB₂_ad p (le_refl p)).2,
      (hB₁_ad p (le_refl p)).1, (hB₁_ad p (le_refl p)).2]
    exact had_ne

end ShearTransformations

/-! ### 2. Lemma 2.1: Normal structure of indecomposable elements of `NilC(J_m ⊕ J_n)` -/

section Lemma2_1

/-- **Lemma 2.1 (`main.tex:201-217`, Hua, `arXiv:2305.00176v1`).**
Let `0 < n < m` (`s = m - n ≥ 1`) over a field `K`, and let `B ∈ nilpotentCommutator (J_m ⊕ J_n)`
be such that `(J_m ⊕ J_n, B)` is indecomposable. Then there exists an integer `r` with
`1 ≤ r ≤ n` such that:
* `(b_{n-r}, c_{n-r}) ≠ (0, 0)`,
* `(b_i, c_i) = (0, 0)` for all `0 ≤ i < n - r`, and
* `d_i = a_i` for all `1 ≤ i ≤ n - r`. -/
theorem exists_canonicalRank_witness_of_isIndecomposablePair {m n : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) {B : Matrix (Fin (m + n)) (Fin (m + n)) K}
    (hB : B ∈ nilpotentCommutator (twoJordanBlock m n K))
    (hind : IsIndecomposablePair (twoJordanBlock m n K) B) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ n ∧
      (coeffB (Nat.le_of_lt hmn) B (n - r) ≠ 0 ∨ coeffC (Nat.le_of_lt hmn) B (n - r) ≠ 0) ∧
      (∀ i < n - r, coeffB (Nat.le_of_lt hmn) B i = 0 ∧ coeffC (Nat.le_of_lt hmn) B i = 0) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ n - r → coeffD B i = coeffA B i) := by
  have hnm : n ≤ m := Nat.le_of_lt hmn
  have hm : 0 < m := lt_trans hn hmn
  obtain ⟨hcomm, _, _⟩ := (mem_nilpotentCommutator_twoJordanBlock_iff hn hmn B).mp hB
  have hsf := (commute_twoJordanBlock_iff hnm B).mp hcomm
  have hex : ∃ k < n, coeffB hnm B k ≠ 0 ∨ coeffC hnm B k ≠ 0 := by
    by_contra hno
    push Not at hno
    let B₁₁ : Matrix (Fin m) (Fin m) K :=
      Matrix.of fun i j ↦ if (i : ℕ) ≤ (j : ℕ) then coeffA B ((j : ℕ) - (i : ℕ)) else 0
    let B₂₂ : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun i j ↦ if (i : ℕ) ≤ (j : ℕ) then coeffD B ((j : ℕ) - (i : ℕ)) else 0
    have hB_dir : B = directSum B₁₁ B₂₂ := by
      rw [hsf, directSum_def, shortFormMatrix_def]
      congr 1
      ext (i₁ | i₂) (j₁ | j₂)
      · rfl
      · simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.zero_apply]
        split_ifs with hij
        · exact (hno _ (by have := j₂.isLt; omega)).1
        · rfl
      · simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.zero_apply]
        split_ifs with hij
        · exact (hno _ (by have := j₁.isLt; omega)).2
        · rfl
      · rfl
    apply hind
    rw [twoJordanBlock_def, hB_dir]
    exact isDecomposablePair_directSum hm hn _ _ _ _
  classical
  let k₀ : ℕ := Nat.find hex
  have hk₀_lt : k₀ < n := (Nat.find_spec hex).1
  have hk₀_ne : coeffB hnm B k₀ ≠ 0 ∨ coeffC hnm B k₀ ≠ 0 := (Nat.find_spec hex).2
  have hk₀_min : ∀ i < k₀, coeffB hnm B i = 0 ∧ coeffC hnm B i = 0 := by
    intro i hi
    have hnot := Nat.find_min hex hi
    push Not at hnot
    exact hnot (lt_trans hi hk₀_lt)
  refine ⟨n - k₀, by omega, by omega, ?_, ?_, ?_⟩
  · have hsub : n - (n - k₀) = k₀ := by omega
    rwa [hsub]
  · intro i hi
    have hsub : n - (n - k₀) = k₀ := by omega
    rw [hsub] at hi
    exact hk₀_min i hi
  · intro i hi1 hik
    have hsub : n - (n - k₀) = k₀ := by omega
    rw [hsub] at hik
    by_contra hne_ad
    have hex_diff : ∃ p ≤ k₀, coeffA B p ≠ coeffD B p := ⟨i, hik, Ne.symm hne_ad⟩
    let p : ℕ := Nat.find hex_diff
    have hp_le : p ≤ k₀ := (Nat.find_spec hex_diff).1
    have hp_ne : coeffA B p ≠ coeffD B p := (Nat.find_spec hex_diff).2
    have had_lt : ∀ j < p, coeffA B j = coeffD B j := by
      intro j hj
      have hnot := Nat.find_min hex_diff hj
      push Not at hnot
      exact hnot (le_trans (Nat.le_of_lt hj) hp_le)
    have hprog : ∀ d ≤ n - k₀,
        ∃ W ∈ stabilizerSubgroup (twoJordanBlock m n K),
          let B' := W.inv * B * W.val
          (∀ j < k₀ + d, coeffB hnm B' j = 0 ∧ coeffC hnm B' j = 0) ∧
          (∀ j < p, coeffA B' j = coeffD B' j) ∧
          coeffA B' p ≠ coeffD B' p := by
      intro d hd
      induction d with
      | zero =>
        refine ⟨1, Subgroup.one_mem _, ?_⟩
        dsimp only
        simp only [Units.inv_eq_val_inv, Units.val_one, inv_one, one_mul, mul_one, Nat.add_zero]
        exact ⟨hk₀_min, had_lt, hp_ne⟩
      | succ d ih =>
        obtain ⟨W₀, hW₀_mem, hbc₀, had₀_lt, had₀_ne⟩ := ih (Nat.le_of_succ_le hd)
        have hB₀_nil : W₀.inv * B * W₀.val ∈ nilpotentCommutator (twoJordanBlock m n K) :=
          conj_mem_nilpotentCommutator hB hW₀_mem
        obtain ⟨W₁, hW₁_mem, hbc₁, had₁_lt, had₁_ne⟩ :=
          exists_step_annihilate_bc hn hmn (by omega) (by omega) hB₀_nil hbc₀ had₀_lt had₀_ne
        refine ⟨W₀ * W₁, Subgroup.mul_mem _ hW₀_mem hW₁_mem, ?_⟩
        have heq : (W₀ * W₁).inv * B * (W₀ * W₁).val =
            W₁.inv * (W₀.inv * B * W₀.val) * W₁.val := by
          change (W₁.inv * W₀.inv) * B * (W₀.val * W₁.val) =
            W₁.inv * (W₀.inv * B * W₀.val) * W₁.val
          simp only [mul_assoc]
        dsimp only at hbc₁ had₁_lt had₁_ne ⊢
        rw [heq, Nat.add_succ]
        exact ⟨hbc₁, had₁_lt, had₁_ne⟩
    obtain ⟨W, hW_mem, hbc_all, _, _⟩ := hprog (n - k₀) (le_refl _)
    have hkn : k₀ + (n - k₀) = n := Nat.add_sub_of_le (Nat.le_of_lt hk₀_lt)
    rw [hkn] at hbc_all
    set B₂ : Matrix (Fin (m + n)) (Fin (m + n)) K := W.inv * B * W.val
    have hB₂_nil : B₂ ∈ nilpotentCommutator (twoJordanBlock m n K) :=
      conj_mem_nilpotentCommutator hB hW_mem
    have hB₂_sf := (commute_twoJordanBlock_iff hnm B₂).mp
      ((mem_nilpotentCommutator_iff).mp hB₂_nil).2
    let B₂₁₁ : Matrix (Fin m) (Fin m) K :=
      Matrix.of fun i j ↦ if (i : ℕ) ≤ (j : ℕ) then coeffA B₂ ((j : ℕ) - (i : ℕ)) else 0
    let B₂₂₂ : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun i j ↦ if (i : ℕ) ≤ (j : ℕ) then coeffD B₂ ((j : ℕ) - (i : ℕ)) else 0
    have hB₂_dir : B₂ = directSum B₂₁₁ B₂₂₂ := by
      rw [hB₂_sf, directSum_def, shortFormMatrix_def]
      congr 1
      ext (i₁ | i₂) (j₁ | j₂)
      · rfl
      · simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.zero_apply]
        split_ifs with hij
        · exact (hbc_all _ (by have := j₂.isLt; omega)).1
        · rfl
      · simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.zero_apply]
        split_ifs with hij
        · exact (hbc_all _ (by have := j₁.isLt; omega)).2
        · rfl
      · rfl
    apply hind
    apply (AreSimilarPairs.isDecomposablePair_iff ⟨W, hW_mem, rfl⟩).mpr
    change IsDecomposablePair _ B₂
    rw [twoJordanBlock_def, hB₂_dir]
    exact isDecomposablePair_directSum hm hn _ _ _ _

end Lemma2_1

/-! ### 3. Canonical rank definition and Lemma 2.2 (invariance under `Stab(J_m ⊕ J_n)`) -/

section CanonicalRankAndLemma2_2

/-- **Canonical rank** of a matrix `B` relative to `A = J_m ⊕ J_n` (`n < m`, `main.tex:257`):
if `(J_m ⊕ J_n, B)` is indecomposable, it equals the integer `r ∈ {1, ..., n}` of Lemma 2.1
(where `n - r` is the minimal index `< n` with `(b_{n-r}, c_{n-r}) ≠ (0, 0)`); if
`(J_m ⊕ J_n, B)` is decomposable, it is defined to be `0`. -/
@[expose] noncomputable def canonicalRank {m n : ℕ} {K : Type*} [Field K] (hmn : n < m)
    (B : Matrix (Fin (m + n)) (Fin (m + n)) K) : ℕ := by
  classical
  exact if IsIndecomposablePair (twoJordanBlock m n K) B then
    if h : ∃ k < n, coeffB (Nat.le_of_lt hmn) B k ≠ 0 ∨ coeffC (Nat.le_of_lt hmn) B k ≠ 0 then
      n - Nat.find h
    else 0
  else 0

/-- Definitional expansion of `canonicalRank`. -/
theorem canonicalRank_def {m n : ℕ} {K : Type*} [Field K] (hmn : n < m)
    (B : Matrix (Fin (m + n)) (Fin (m + n)) K) :
    canonicalRank hmn B = by
      classical
      exact if IsIndecomposablePair (twoJordanBlock m n K) B then
        if h : ∃ k < n, coeffB (Nat.le_of_lt hmn) B k ≠ 0 ∨ coeffC (Nat.le_of_lt hmn) B k ≠ 0 then
          n - Nat.find h
        else 0
      else 0 :=
  rfl

theorem canonicalRank_eq_zero_of_isDecomposablePair {m n : ℕ} {K : Type*} [Field K] (hmn : n < m)
    {B : Matrix (Fin (m + n)) (Fin (m + n)) K}
    (hdec : IsDecomposablePair (twoJordanBlock m n K) B) :
    canonicalRank hmn B = 0 := by
  classical
  have hnot : ¬ IsIndecomposablePair (twoJordanBlock m n K) B := not_not.mpr hdec
  simp [canonicalRank, hnot]

theorem canonicalRank_le_right {m n : ℕ} {K : Type*} [Field K] (hmn : n < m)
    (B : Matrix (Fin (m + n)) (Fin (m + n)) K) :
    canonicalRank hmn B ≤ n := by
  classical
  dsimp only [canonicalRank]
  split_ifs <;> omega

/-- Characterization of `r = canonicalRank hmn B` for an indecomposable element
`B ∈ nilpotentCommutator (J_m ⊕ J_n)` (`0 < n < m`). -/
theorem canonicalRank_spec_of_isIndecomposablePair {m n : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) {B : Matrix (Fin (m + n)) (Fin (m + n)) K}
    (hB : B ∈ nilpotentCommutator (twoJordanBlock m n K))
    (hind : IsIndecomposablePair (twoJordanBlock m n K) B) :
    let r := canonicalRank hmn B
    1 ≤ r ∧ r ≤ n ∧
      (coeffB (Nat.le_of_lt hmn) B (n - r) ≠ 0 ∨ coeffC (Nat.le_of_lt hmn) B (n - r) ≠ 0) ∧
      (∀ i < n - r, coeffB (Nat.le_of_lt hmn) B i = 0 ∧ coeffC (Nat.le_of_lt hmn) B i = 0) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ n - r → coeffD B i = coeffA B i) := by
  obtain ⟨r₀, hr₀1, hr₀n, hne₀, hvan₀, had₀⟩ :=
    exists_canonicalRank_witness_of_isIndecomposablePair hn hmn hB hind
  classical
  have hex : ∃ k < n, coeffB (Nat.le_of_lt hmn) B k ≠ 0 ∨ coeffC (Nat.le_of_lt hmn) B k ≠ 0 :=
    ⟨n - r₀, by omega, hne₀⟩
  have hfind : Nat.find hex = n - r₀ := by
    apply le_antisymm
    · exact Nat.find_min' hex ⟨by omega, hne₀⟩
    · by_contra hlt
      have hlt' : Nat.find hex < n - r₀ := Nat.not_le.mp hlt
      rcases (Nat.find_spec hex).2 with hb | hc
      · exact hb (hvan₀ _ hlt').1
      · exact hc (hvan₀ _ hlt').2
  have hr_eq : canonicalRank hmn B = r₀ := by
    simp only [canonicalRank, ↓reduceDIte, hex, hfind]
    split_ifs
    omega
  dsimp only
  rw [hr_eq]
  exact ⟨hr₀1, hr₀n, hne₀, hvan₀, had₀⟩

theorem one_le_canonicalRank_of_isIndecomposablePair {m n : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) {B : Matrix (Fin (m + n)) (Fin (m + n)) K}
    (hB : B ∈ nilpotentCommutator (twoJordanBlock m n K))
    (hind : IsIndecomposablePair (twoJordanBlock m n K) B) :
    1 ≤ canonicalRank hmn B :=
  (canonicalRank_spec_of_isIndecomposablePair hn hmn hB hind).1

/-- **Leading-coefficient transformation law under `X ∈ Stab(J_m ⊕ J_n)`.**
When `0 < n < m`, `B ∈ nilpotentCommutator (J_m ⊕ J_n)` has canonical rank `r ≥ 1` (`1 ≤ r ≤ n`),
and `X ∈ stabilizerSubgroup (J_m ⊕ J_n)` has leading diagonal entries `x₀ = coeffA X.val 0 ≠ 0`
and `w₀ = coeffD X.val 0 ≠ 0`, the conjugate `B' = X.inv * B * X.val` satisfies:
* `coeffA B' k = coeffA B k` and `coeffD B' k = coeffD B k` for all `k ≤ n - r`,
* `coeffB hnm B' k = 0` and `coeffC hnm B' k = 0` for all `k < n - r`, and
* `coeffB hnm B' (n - r) = coeffB hnm B (n - r) * w₀ * x₀⁻¹` and
  `coeffC hnm B' (n - r) = coeffC hnm B (n - r) * x₀ * w₀⁻¹`. -/
theorem stabilizerSubgroup_conj_leading_coeffs {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {B : Matrix (Fin (m + n)) (Fin (m + n)) K}
    (hB : B ∈ nilpotentCommutator (twoJordanBlock m n K))
    (hvan : ∀ i < n - r, coeffB (Nat.le_of_lt hmn) B i = 0 ∧ coeffC (Nat.le_of_lt hmn) B i = 0)
    (had : ∀ i : ℕ, 1 ≤ i → i ≤ n - r → coeffD B i = coeffA B i)
    {X : (Matrix (Fin (m + n)) (Fin (m + n)) K)ˣ}
    (hX : X ∈ stabilizerSubgroup (twoJordanBlock m n K)) :
    let hnm : n ≤ m := Nat.le_of_lt hmn
    let B' := X.inv * B * X.val
    let x₀ := coeffA X.val 0
    let w₀ := coeffD X.val 0
    x₀ ≠ 0 ∧ w₀ ≠ 0 ∧
      (∀ k ≤ n - r, coeffA B' k = coeffA B k ∧ coeffD B' k = coeffD B k) ∧
      (∀ k < n - r, coeffB hnm B' k = 0 ∧ coeffC hnm B' k = 0) ∧
      coeffB hnm B' (n - r) = coeffB hnm B (n - r) * w₀ * x₀⁻¹ ∧
      coeffC hnm B' (n - r) = coeffC hnm B (n - r) * x₀ * w₀⁻¹ := by
  intro hnm B' x₀ w₀
  have hm : 0 < m := lt_trans hn hmn
  obtain ⟨hcommB, ha0, hd0⟩ := (mem_nilpotentCommutator_twoJordanBlock_iff hn hmn B).mp hB
  have hB' : B' ∈ nilpotentCommutator (twoJordanBlock m n K) :=
    conj_mem_nilpotentCommutator hB hX
  obtain ⟨hcommB', ha'0, hd'0⟩ := (mem_nilpotentCommutator_twoJordanBlock_iff hn hmn B').mp hB'
  have hcommX : Commute (twoJordanBlock m n K) X.val := commute_of_mem_stabilizerSubgroup hX
  have hsfX := (commute_twoJordanBlock_iff hnm X.val).mp hcommX
  have hunitX : IsUnit (shortFormMatrix m n (coeffA X.val) (coeffB hnm X.val)
      (coeffC hnm X.val) (coeffD X.val)) := by
    rw [← hsfX]
    exact X.isUnit
  obtain ⟨hx₀, hw₀⟩ := (isUnit_shortFormMatrix_iff hn hmn _ _ _ _).mp hunitX
  have hsfB := (commute_twoJordanBlock_iff hnm B).mp hcommB
  have hsfB' := (commute_twoJordanBlock_iff hnm B').mp hcommB'
  have hXB' :
      shortFormMatrix m n (coeffA X.val) (coeffB hnm X.val) (coeffC hnm X.val) (coeffD X.val) *
        shortFormMatrix m n (coeffA B') (coeffB hnm B') (coeffC hnm B') (coeffD B') =
      shortFormMatrix m n (coeffA B) (coeffB hnm B) (coeffC hnm B) (coeffD B) *
        shortFormMatrix m n (coeffA X.val) (coeffB hnm X.val)
          (coeffC hnm X.val) (coeffD X.val) := by
    rw [← hsfX, ← hsfB', ← hsfB]
    dsimp only [B']
    calc
      X.val * (X.inv * B * X.val) =
          (X.val * X.inv) * (B * X.val) := by simp only [mul_assoc]
      _ = B * X.val := by rw [X.val_inv, one_mul]
  rw [shortFormMatrix_mul hnm, shortFormMatrix_mul hnm] at hXB'
  have h11 : ∀ k < m,
      polyMul (coeffA X.val) (coeffA B') k +
        polyShift (m - n) (polyMul (coeffB hnm X.val) (coeffC hnm B')) k =
      polyMul (coeffA B) (coeffA X.val) k +
        polyShift (m - n) (polyMul (coeffB hnm B) (coeffC hnm X.val)) k := by
    intro k hk
    have h := congrArg (fun M ↦ coeffA M k) hXB'
    rwa [coeffA_shortFormMatrix _ _ _ _ hk, coeffA_shortFormMatrix _ _ _ _ hk] at h
  have h12 : ∀ k < n,
      polyMul (coeffA X.val) (coeffB hnm B') k + polyMul (coeffB hnm X.val) (coeffD B') k =
      polyMul (coeffA B) (coeffB hnm X.val) k + polyMul (coeffB hnm B) (coeffD X.val) k := by
    intro k hk
    have h := congrArg (fun M ↦ coeffB hnm M k) hXB'
    rwa [coeffB_shortFormMatrix hnm _ _ _ _ hk, coeffB_shortFormMatrix hnm _ _ _ _ hk] at h
  have h21 : ∀ k < n,
      polyMul (coeffC hnm X.val) (coeffA B') k + polyMul (coeffD X.val) (coeffC hnm B') k =
      polyMul (coeffC hnm B) (coeffA X.val) k + polyMul (coeffD B) (coeffC hnm X.val) k := by
    intro k hk
    have h := congrArg (fun M ↦ coeffC hnm M k) hXB'
    rwa [coeffC_shortFormMatrix hnm _ _ _ _ hk, coeffC_shortFormMatrix hnm _ _ _ _ hk] at h
  have h22 : ∀ k < n,
      polyShift (m - n) (polyMul (coeffC hnm X.val) (coeffB hnm B')) k +
        polyMul (coeffD X.val) (coeffD B') k =
      polyShift (m - n) (polyMul (coeffC hnm B) (coeffB hnm X.val)) k +
        polyMul (coeffD B) (coeffD X.val) k := by
    intro k hk
    have h := congrArg (fun M ↦ coeffD M k) hXB'
    rwa [coeffD_shortFormMatrix _ _ _ _ hk, coeffD_shortFormMatrix _ _ _ _ hk] at h
  have h_le : ∀ k ≤ n - r,
      (coeffA B' k = coeffA B k ∧ coeffD B' k = coeffD B k) ∧
      (k < n - r → coeffB hnm B' k = 0 ∧ coeffC hnm B' k = 0) := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hk_lt_n : k < n := by omega
      have hk_lt_m : k < m := lt_trans hk_lt_n hmn
      have hk_lt_s : k < m - n + (n - r) := by omega
      have hsh_b : polyShift (m - n) (polyMul (coeffB hnm B) (coeffC hnm X.val)) k = 0 := by
        rw [polyShift_apply]
        split_ifs with hsk
        · exact polyMul_eq_zero_of_left_vanish (fun i hi ↦ (hvan i hi).1) (by omega)
        · rfl
      have hsh_c : polyShift (m - n) (polyMul (coeffC hnm B) (coeffB hnm X.val)) k = 0 := by
        rw [polyShift_apply]
        split_ifs with hsk
        · exact polyMul_eq_zero_of_left_vanish (fun i hi ↦ (hvan i hi).2) (by omega)
        · rfl
      have hsh_c' : polyShift (m - n) (polyMul (coeffB hnm X.val) (coeffC hnm B')) k = 0 := by
        rw [polyShift_apply]
        split_ifs with hsk
        · exact polyMul_eq_zero_of_right_vanish
            (fun i hi ↦ ((ih i (by omega) (by omega)).2 (by omega)).2) (by omega)
        · rfl
      have hsh_b' : polyShift (m - n) (polyMul (coeffC hnm X.val) (coeffB hnm B')) k = 0 := by
        rw [polyShift_apply]
        split_ifs with hsk
        · exact polyMul_eq_zero_of_right_vanish
            (fun i hi ↦ ((ih i (by omega) (by omega)).2 (by omega)).1) (by omega)
        · rfl
      have ha_eq : coeffA B' k = coeffA B k := by
        have eq11 := h11 k hk_lt_m
        rw [hsh_c', hsh_b, add_zero, add_zero] at eq11
        rw [polyMul_def, polyMul_def, Finset.sum_range_succ', Finset.sum_range_succ, Nat.sub_zero,
          Nat.sub_self] at eq11
        have hsum_eq :
            ∑ i ∈ Finset.range k, coeffA X.val (i + 1) * coeffA B' (k - (i + 1)) =
            ∑ i ∈ Finset.range k, coeffA B i * coeffA X.val (k - i) := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_lt : i < k := Finset.mem_range.mp hi
          have hsub1 : k - 1 - i + 1 = k - i := by omega
          have hsub2 : k - (k - i) = i := by omega
          rw [hsub1, hsub2, (ih i hi_lt (by omega)).1.1, mul_comm]
        rw [hsum_eq] at eq11
        have hmul_x : x₀ * coeffA B' k = x₀ * coeffA B k := by
          dsimp only [x₀]
          linear_combination eq11
        exact mul_left_cancel₀ hx₀ hmul_x
      have hd_eq : coeffD B' k = coeffD B k := by
        have eq22 := h22 k hk_lt_n
        rw [hsh_b', hsh_c, zero_add, zero_add] at eq22
        rw [polyMul_def, polyMul_def, Finset.sum_range_succ', Finset.sum_range_succ, Nat.sub_zero,
          Nat.sub_self] at eq22
        have hsum_eq :
            ∑ i ∈ Finset.range k, coeffD X.val (i + 1) * coeffD B' (k - (i + 1)) =
            ∑ i ∈ Finset.range k, coeffD B i * coeffD X.val (k - i) := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_lt : i < k := Finset.mem_range.mp hi
          have hsub1 : k - 1 - i + 1 = k - i := by omega
          have hsub2 : k - (k - i) = i := by omega
          rw [hsub1, hsub2, (ih i hi_lt (by omega)).1.2, mul_comm]
        rw [hsum_eq] at eq22
        have hmul_w : w₀ * coeffD B' k = w₀ * coeffD B k := by
          dsimp only [w₀]
          linear_combination eq22
        exact mul_left_cancel₀ hw₀ hmul_w
      refine ⟨⟨ha_eq, hd_eq⟩, fun hk_lt ↦ ?_⟩
      have had_le : ∀ j ≤ k, coeffD B' j = coeffA B j := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; rw [hd'0, ha0]
        · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
          by_cases hjk : j = k
          · subst hjk; rw [hd_eq]; exact had j hj1 (by omega)
          · rw [(ih j (by omega) (by omega)).1.2]; exact had j hj1 (by omega)
      have ha'd_le : ∀ j ≤ k, coeffA B' j = coeffD B j := by
        intro j hj
        have h1 := had_le j hj
        by_cases hj0 : j = 0
        · subst hj0; rw [ha'0, hd0]
        · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
          by_cases hjk : j = k
          · subst hjk; rw [ha_eq, ← had j hj1 (by omega)]
          · rw [(ih j (by omega) (by omega)).1.1, ← had j hj1 (by omega)]
      refine ⟨?_, ?_⟩
      · have eq12 := h12 k hk_lt_n
        have hy_cancel :
            polyMul (coeffB hnm X.val) (coeffD B') k =
              polyMul (coeffA B) (coeffB hnm X.val) k := by
          rw [polyMul_def, polyMul_def, ← Finset.sum_flip]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Nat.sub_sub_self hi_le, had_le i hi_le, mul_comm]
        have hb_rhs0 : polyMul (coeffB hnm B) (coeffD X.val) k = 0 :=
          polyMul_eq_zero_of_left_vanish (fun i hi ↦ (hvan i (by omega)).1) (Nat.lt_succ_self k)
        have hb_lhs : polyMul (coeffA X.val) (coeffB hnm B') k = x₀ * coeffB hnm B' k := by
          rw [polyMul_def, Finset.sum_eq_single 0]
          · simp [x₀]
          · intro i hi hi0
            have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [((ih (k - i) (by omega) (by omega)).2 (by omega)).1, mul_zero]
          · intro hmem
            exact False.elim (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
        rw [hy_cancel, hb_rhs0, add_zero, hb_lhs] at eq12
        have hmul_b : x₀ * coeffB hnm B' k = 0 := by linear_combination eq12
        exact (mul_eq_zero.mp hmul_b).resolve_left hx₀
      · have eq21 := h21 k hk_lt_n
        have hz_cancel :
            polyMul (coeffC hnm X.val) (coeffA B') k =
              polyMul (coeffD B) (coeffC hnm X.val) k := by
          rw [polyMul_def, polyMul_def, ← Finset.sum_flip]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Nat.sub_sub_self hi_le, ha'd_le i hi_le, mul_comm]
        have hc_rhs0 : polyMul (coeffC hnm B) (coeffA X.val) k = 0 :=
          polyMul_eq_zero_of_left_vanish (fun i hi ↦ (hvan i (by omega)).2) (Nat.lt_succ_self k)
        have hc_lhs : polyMul (coeffD X.val) (coeffC hnm B') k = w₀ * coeffC hnm B' k := by
          rw [polyMul_def, Finset.sum_eq_single 0]
          · simp [w₀]
          · intro i hi hi0
            have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [((ih (k - i) (by omega) (by omega)).2 (by omega)).2, mul_zero]
          · intro hmem
            exact False.elim (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
        rw [hz_cancel, hc_rhs0, zero_add, hc_lhs] at eq21
        have hmul_c : w₀ * coeffC hnm B' k = 0 := by linear_combination eq21
        exact (mul_eq_zero.mp hmul_c).resolve_left hw₀
  have had_nr : ∀ j ≤ n - r, coeffD B' j = coeffA B j := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; rw [hd'0, ha0]
    · rw [(h_le j hj).1.2]; exact had j (Nat.one_le_iff_ne_zero.mpr hj0) hj
  have ha'd_nr : ∀ j ≤ n - r, coeffA B' j = coeffD B j := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; rw [ha'0, hd0]
    · rw [(h_le j hj).1.1, ← had j (Nat.one_le_iff_ne_zero.mpr hj0) hj]
  have hb_lead : coeffB hnm B' (n - r) = coeffB hnm B (n - r) * w₀ * x₀⁻¹ := by
    have eq12 := h12 (n - r) (by omega)
    have hy_cancel :
        polyMul (coeffB hnm X.val) (coeffD B') (n - r) =
          polyMul (coeffA B) (coeffB hnm X.val) (n - r) := by
      rw [polyMul_def, polyMul_def, ← Finset.sum_flip]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.sub_sub_self hi_le, had_nr i hi_le, mul_comm]
    have hb_lhs : polyMul (coeffA X.val) (coeffB hnm B') (n - r) = x₀ * coeffB hnm B' (n - r) := by
      rw [polyMul_def, Finset.sum_eq_single 0]
      · simp [x₀]
      · intro i hi hi0
        have hi_le : i ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [((h_le (n - r - i) (by omega)).2 (by omega)).1, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ (n - r))))
    have hb_rhs : polyMul (coeffB hnm B) (coeffD X.val) (n - r) = coeffB hnm B (n - r) * w₀ := by
      rw [polyMul_def, Finset.sum_eq_single (n - r)]
      · simp [w₀]
      · intro i hi hne
        have hi_le : i ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [(hvan i (by omega)).1, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self (n - r))))
    rw [hy_cancel, hb_lhs, hb_rhs] at eq12
    have hmul : x₀ * coeffB hnm B' (n - r) = coeffB hnm B (n - r) * w₀ := by
      linear_combination eq12
    calc
      coeffB hnm B' (n - r) = x₀⁻¹ * (x₀ * coeffB hnm B' (n - r)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hx₀, one_mul]
      _ = x₀⁻¹ * (coeffB hnm B (n - r) * w₀) := by rw [hmul]
      _ = coeffB hnm B (n - r) * w₀ * x₀⁻¹ := by ring
  have hc_lead : coeffC hnm B' (n - r) = coeffC hnm B (n - r) * x₀ * w₀⁻¹ := by
    have eq21 := h21 (n - r) (by omega)
    have hz_cancel :
        polyMul (coeffC hnm X.val) (coeffA B') (n - r) =
          polyMul (coeffD B) (coeffC hnm X.val) (n - r) := by
      rw [polyMul_def, polyMul_def, ← Finset.sum_flip]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.sub_sub_self hi_le, ha'd_nr i hi_le, mul_comm]
    have hc_lhs : polyMul (coeffD X.val) (coeffC hnm B') (n - r) = w₀ * coeffC hnm B' (n - r) := by
      rw [polyMul_def, Finset.sum_eq_single 0]
      · simp [w₀]
      · intro i hi hi0
        have hi_le : i ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [((h_le (n - r - i) (by omega)).2 (by omega)).2, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ (n - r))))
    have hc_rhs : polyMul (coeffC hnm B) (coeffA X.val) (n - r) = coeffC hnm B (n - r) * x₀ := by
      rw [polyMul_def, Finset.sum_eq_single (n - r)]
      · simp [x₀]
      · intro i hi hne
        have hi_le : i ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [(hvan i (by omega)).2, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self (n - r))))
    rw [hz_cancel, hc_lhs, hc_rhs] at eq21
    have hmul : w₀ * coeffC hnm B' (n - r) = coeffC hnm B (n - r) * x₀ := by
      linear_combination eq21
    calc
      coeffC hnm B' (n - r) = w₀⁻¹ * (w₀ * coeffC hnm B' (n - r)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hw₀, one_mul]
      _ = w₀⁻¹ * (coeffC hnm B (n - r) * x₀) := by rw [hmul]
      _ = coeffC hnm B (n - r) * x₀ * w₀⁻¹ := by ring
  exact ⟨hx₀, hw₀, fun k hk ↦ (h_le k hk).1, fun k hk ↦ (h_le k (Nat.le_of_lt hk)).2 hk,
    hb_lead, hc_lead⟩

/-- **Lemma 2.2 (`main.tex:260-263`, Hua, `arXiv:2305.00176v1`).**
For `n < m` (`s = m - n ≥ 1`) over a field `K`, `B ∈ nilpotentCommutator (J_m ⊕ J_n)`, and
`X ∈ stabilizerSubgroup (J_m ⊕ J_n)`, the conjugate `X⁻¹ * B * X` has the same canonical rank
as `B`. -/
theorem canonicalRank_conj_eq {m n : ℕ} {K : Type*} [Field K] (hmn : n < m)
    {B : Matrix (Fin (m + n)) (Fin (m + n)) K}
    (hB : B ∈ nilpotentCommutator (twoJordanBlock m n K))
    {X : (Matrix (Fin (m + n)) (Fin (m + n)) K)ˣ}
    (hX : X ∈ stabilizerSubgroup (twoJordanBlock m n K)) :
    canonicalRank hmn (X.inv * B * X.val) = canonicalRank hmn B := by
  by_cases hn : 0 < n
  · have hsim : AreSimilarPairs (twoJordanBlock m n K) B
        (twoJordanBlock m n K) (X.inv * B * X.val) :=
      ⟨X, hX, rfl⟩
    by_cases hind : IsIndecomposablePair (twoJordanBlock m n K) B
    · have hind' : IsIndecomposablePair (twoJordanBlock m n K) (X.inv * B * X.val) :=
        (hsim.isIndecomposablePair_iff).mp hind
      obtain ⟨hr1, hrn, hne, hvan, had⟩ :=
        canonicalRank_spec_of_isIndecomposablePair hn hmn hB hind
      set r := canonicalRank hmn B
      obtain ⟨hx₀, hw₀, _, hvan', hb_lead, hc_lead⟩ :=
        stabilizerSubgroup_conj_leading_coeffs hn hmn hr1 hrn hB hvan had hX
      have hne' : coeffB (Nat.le_of_lt hmn) (X.inv * B * X.val) (n - r) ≠ 0 ∨
          coeffC (Nat.le_of_lt hmn) (X.inv * B * X.val) (n - r) ≠ 0 := by
        rcases hne with hb | hc
        · left
          rw [hb_lead]
          exact mul_ne_zero (mul_ne_zero hb hw₀) (inv_ne_zero hx₀)
        · right
          rw [hc_lead]
          exact mul_ne_zero (mul_ne_zero hc hx₀) (inv_ne_zero hw₀)
      classical
      have hex' : ∃ k < n,
          coeffB (Nat.le_of_lt hmn) (X.inv * B * X.val) k ≠ 0 ∨
            coeffC (Nat.le_of_lt hmn) (X.inv * B * X.val) k ≠ 0 :=
        ⟨n - r, by omega, hne'⟩
      have hfind' : Nat.find hex' = n - r := by
        apply le_antisymm
        · exact Nat.find_min' hex' ⟨by omega, hne'⟩
        · by_contra hlt
          have hlt' : Nat.find hex' < n - r := Nat.not_le.mp hlt
          rcases (Nat.find_spec hex').2 with hb | hc
          · exact hb (hvan' _ hlt').1
          · exact hc (hvan' _ hlt').2
      simp only [canonicalRank, ↓reduceDIte, hex', hfind']
      split_ifs
      omega
    · have hdec : IsDecomposablePair (twoJordanBlock m n K) B := not_not.mp hind
      have hdec' : IsDecomposablePair (twoJordanBlock m n K) (X.inv * B * X.val) :=
        (hsim.isDecomposablePair_iff).mp hdec
      rw [canonicalRank_eq_zero_of_isDecomposablePair hmn hdec',
        canonicalRank_eq_zero_of_isDecomposablePair hmn hdec]
  · have hn0 : n = 0 := by omega
    subst hn0
    simp [canonicalRank]

end CanonicalRankAndLemma2_2

end Papers.arxiv_2305_00176
