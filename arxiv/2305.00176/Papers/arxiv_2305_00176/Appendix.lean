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

public import Papers.arxiv_2305_00176.Uniqueness

import Mathlib.Tactic.LinearCombination

/-!
# Explicit Canonical Forms for `(m, n) = (6, 4)` and Boundary Verification

Formalizes all eight explicit canonical-form reductions for `10 × 10` matrices commuting with
`J_6 ⊕ J_4` (`r = 1, 2, 3, 4`) from the Appendix of Jiuzhao Hua, *Canonical forms for a class of
pairs of commuting nilpotent matrices under simultaneous similarity* (`arXiv:2305.00176v1`,
`main.tex:474-749`), together with boundary verification for `n = 0` (`m = 1`).

## Main declarations

* `appendix_rank1_caseI`, `appendix_rank1_caseII`: Case 1 (`r = 1`) canonical forms for `(6, 4)`.
* `appendix_rank2_caseI`, `appendix_rank2_caseII`: Case 2 (`r = 2`) canonical forms for `(6, 4)`.
* `appendix_rank3_caseI`, `appendix_rank3_caseII`: Case 3 (`r = 3`) canonical forms for `(6, 4)`.
* `appendix_rank4_caseI`, `appendix_rank4_caseII`: Case 4 (`r = 4`) canonical forms for `(6, 4)`.
* `indecomposable_twoJordanBlock_one_zero`: boundary verification at `(m, n) = (1, 0)`.
* `leading_coeffs_literal_counterexample`: counterexample to the literal leading-entry scaling
  display without `x_0` factors (`main.tex:302, 385`).
* `transformMatrixCaseII_rightAligned_counterexample`: counterexample to right-aligning `a_{m-r}`
  in Case II's reducing matrix `X` (`main.tex:439`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.00176v1`):
* Appendix (`main.tex:474-749`): explicit canonical forms for `m = 6` and `n = 4`.
* Lemma 2.1 (`main.tex:201-217`), Lemma 2.2 (`main.tex:260-303`), Theorem 3.1 (`main.tex:385`),
  and Theorem 3.2 Case II (`main.tex:431-442`): boundary and discrepancy counterexamples.
-/

public section

namespace Papers.arxiv_2305_00176

open Matrix

/-! ### 1. Polynomial intertwining identities and small-degree expansions -/

section IntertwiningIdentities

private theorem polyMul_zero_eval {R : Type*} [Semiring R] (f g : ℕ → R) :
    polyMul f g 0 = f 0 * g 0 := by
  simp [polyMul_def]

private theorem polyMul_one_eval {R : Type*} [Semiring R] (f g : ℕ → R) :
    polyMul f g 1 = f 0 * g 1 + f 1 * g 0 := by
  simp [polyMul_def, Finset.sum_range_succ]

private theorem polyMul_two_eval {R : Type*} [Semiring R] (f g : ℕ → R) :
    polyMul f g 2 = f 0 * g 2 + f 1 * g 1 + f 2 * g 0 := by
  simp [polyMul_def, Finset.sum_range_succ]

private theorem polyMul_three_eval {R : Type*} [Semiring R] (f g : ℕ → R) :
    polyMul f g 3 = f 0 * g 3 + f 1 * g 2 + f 2 * g 1 + f 3 * g 0 := by
  simp [polyMul_def, Finset.sum_range_succ]

private theorem caseI_intertwine_coeffs {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {B : Matrix (Fin (m + n)) (Fin (m + n)) K}
    (hB : B ∈ nilpotentCommutator (twoJordanBlock m n K))
    (hc : coeffC (Nat.le_of_lt hmn) B (n - r) ≠ 0) :
    let X := transformUnitCaseI hn hmn hr1 hrn (coeffA B) (coeffC (Nat.le_of_lt hmn) B) hc
    let B' := X.inv * B * X.val
    let hnm : n ≤ m := Nat.le_of_lt hmn
    let x : ℕ → K := fun i ↦ if i = 0 then 1 else 0
    let y : ℕ → K := fun i ↦ if i < r then coeffA B (m - r + i) else 0
    let w : ℕ → K := fun i ↦ if i < r then coeffC hnm B (n - r + i) else 0
    (∀ k < n,
      polyMul (coeffA B) y k + polyMul (coeffB hnm B) w k =
        polyMul x (coeffB hnm B') k + polyMul y (coeffD B') k) ∧
    (∀ k < n,
      polyShift (m - n) (polyMul (coeffC hnm B) y) k + polyMul (coeffD B) w k =
        polyMul w (coeffD B') k) := by
  intro X B' hnm x y w
  obtain ⟨hcommB, _, _⟩ := (mem_nilpotentCommutator_twoJordanBlock_iff hn hmn B).mp hB
  have hsfB := (commute_twoJordanBlock_iff hnm B).mp hcommB
  have hX_mem : X ∈ stabilizerSubgroup (twoJordanBlock m n K) :=
    transformUnitCaseI_mem_stabilizerSubgroup hn hmn hr1 hrn _ _ hc
  have hB' : B' ∈ nilpotentCommutator (twoJordanBlock m n K) :=
    conj_mem_nilpotentCommutator hB hX_mem
  obtain ⟨hcommB', _, _⟩ := (mem_nilpotentCommutator_twoJordanBlock_iff hn hmn B').mp hB'
  have hsfB' := (commute_twoJordanBlock_iff hnm B').mp hcommB'
  have hBX :
      shortFormMatrix m n (coeffA B) (coeffB hnm B) (coeffC hnm B) (coeffD B) *
        shortFormMatrix m n x y (fun _ ↦ 0) w =
      shortFormMatrix m n x y (fun _ ↦ 0) w *
        shortFormMatrix m n (coeffA B') (coeffB hnm B') (coeffC hnm B') (coeffD B') := by
    rw [← hsfB, ← hsfB']
    have hX_val : shortFormMatrix m n x y (fun _ ↦ 0) w = X.val := by
      dsimp only [X]
      rw [transformUnitCaseI_val, transformMatrixCaseI_def]
    rw [hX_val]
    dsimp only [B']
    calc
      B * X.val = (X.val * X.inv) * (B * X.val) := by rw [X.val_inv, one_mul]
      _ = X.val * (X.inv * B * X.val) := by simp only [mul_assoc]
  rw [shortFormMatrix_mul hnm, shortFormMatrix_mul hnm] at hBX
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have h12 := congrArg (fun M ↦ coeffB hnm M k) hBX
    rwa [coeffB_shortFormMatrix hnm _ _ _ _ hk, coeffB_shortFormMatrix hnm _ _ _ _ hk] at h12
  · have h22 := congrArg (fun M ↦ coeffD M k) hBX
    rw [coeffD_shortFormMatrix _ _ _ _ hk, coeffD_shortFormMatrix _ _ _ _ hk] at h22
    have hsh0 : polyShift (m - n) (polyMul (fun _ ↦ (0 : K)) (coeffB hnm B')) k = 0 := by
      rw [polyShift_apply]
      split_ifs
      · simp [polyMul_def]
      · rfl
    rwa [hsh0, zero_add] at h22

private theorem caseII_intertwine_coeffs {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {B : Matrix (Fin (m + n)) (Fin (m + n)) K}
    (hB : B ∈ nilpotentCommutator (twoJordanBlock m n K))
    (hb : coeffB (Nat.le_of_lt hmn) B (n - r) ≠ 0) :
    let X := transformUnitCaseII hn hmn hr1 hrn (coeffA B) (coeffB (Nat.le_of_lt hmn) B) hb
    let B' := X.val * B * X.inv
    let hnm : n ≤ m := Nat.le_of_lt hmn
    let x : ℕ → K := fun i ↦ if i = 0 then 1 else 0
    let z : ℕ → K := fun i ↦ if i < r then coeffA B (m - r + i) else 0
    let w : ℕ → K := fun i ↦ if i < r then coeffB hnm B (n - r + i) else 0
    (∀ k < n,
      polyMul z (coeffA B) k + polyMul w (coeffC hnm B) k =
        polyMul (coeffC hnm B') x k + polyMul (coeffD B') z k) ∧
    (∀ k < n,
      polyShift (m - n) (polyMul z (coeffB hnm B)) k + polyMul w (coeffD B) k =
        polyMul (coeffD B') w k) := by
  intro X B' hnm x z w
  obtain ⟨hcommB, _, _⟩ := (mem_nilpotentCommutator_twoJordanBlock_iff hn hmn B).mp hB
  have hsfB := (commute_twoJordanBlock_iff hnm B).mp hcommB
  have hX_mem : X ∈ stabilizerSubgroup (twoJordanBlock m n K) :=
    transformUnitCaseII_mem_stabilizerSubgroup hn hmn hr1 hrn _ _ hb
  have hB' : B' ∈ nilpotentCommutator (twoJordanBlock m n K) := by
    change (X⁻¹).inv * B * (X⁻¹).val ∈ nilpotentCommutator (twoJordanBlock m n K)
    exact conj_mem_nilpotentCommutator hB (Subgroup.inv_mem _ hX_mem)
  obtain ⟨hcommB', _, _⟩ := (mem_nilpotentCommutator_twoJordanBlock_iff hn hmn B').mp hB'
  have hsfB' := (commute_twoJordanBlock_iff hnm B').mp hcommB'
  have hXB :
      shortFormMatrix m n x (fun _ ↦ 0) z w *
        shortFormMatrix m n (coeffA B) (coeffB hnm B) (coeffC hnm B) (coeffD B) =
      shortFormMatrix m n (coeffA B') (coeffB hnm B') (coeffC hnm B') (coeffD B') *
        shortFormMatrix m n x (fun _ ↦ 0) z w := by
    rw [← hsfB, ← hsfB']
    have hX_val : shortFormMatrix m n x (fun _ ↦ 0) z w = X.val := by
      dsimp only [X]
      rw [transformUnitCaseII_val, transformMatrixCaseII_def]
    rw [hX_val]
    dsimp only [B']
    calc
      X.val * B = (X.val * B) * (X.inv * X.val) := by rw [X.inv_val, mul_one]
      _ = (X.val * B * X.inv) * X.val := by simp only [mul_assoc]
  rw [shortFormMatrix_mul hnm, shortFormMatrix_mul hnm] at hXB
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have h21 := congrArg (fun M ↦ coeffC hnm M k) hXB
    rwa [coeffC_shortFormMatrix hnm _ _ _ _ hk, coeffC_shortFormMatrix hnm _ _ _ _ hk] at h21
  · have h22 := congrArg (fun M ↦ coeffD M k) hXB
    rw [coeffD_shortFormMatrix _ _ _ _ hk, coeffD_shortFormMatrix _ _ _ _ hk] at h22
    have hsh0 : polyShift (m - n) (polyMul (coeffC hnm B') (fun _ ↦ (0 : K))) k = 0 := by
      rw [polyShift_apply]
      split_ifs
      · simp [polyMul_def]
      · rfl
    rwa [hsh0, zero_add] at h22

end IntertwiningIdentities

/-! ### 2. Explicit Appendix Canonical Forms for `(m, n) = (6, 4)` (`main.tex:474-749`) -/

section Appendix64

private theorem shortForm64_mem_nilpotentCommutator {K : Type*} [Field K]
    (a b c d : ℕ → K) (ha0 : a 0 = 0) (hd0 : d 0 = 0) :
    shortFormMatrix 6 4 a b c d ∈ nilpotentCommutator (twoJordanBlock 6 4 K) := by
  rw [mem_nilpotentCommutator_twoJordanBlock_iff (by omega) (by omega : 4 < 6)]
  refine ⟨(commute_twoJordanBlock_iff (by omega) _).mpr ?_,
    by simp [coeffA_shortFormMatrix, ha0], by simp [coeffD_shortFormMatrix, hd0]⟩
  refine shortFormMatrix_congr (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · simp [coeffA_shortFormMatrix, hk]
  · simp [coeffB_shortFormMatrix, hk]
  · simp [coeffC_shortFormMatrix, hk]
  · simp [coeffD_shortFormMatrix, hk]

private theorem conj_transformUnitCaseI_coeffD_zero {r : ℕ} {K : Type*} [Field K]
    (hr1 : 1 ≤ r) (hr4 : r ≤ 4) {B : Matrix (Fin (6 + 4)) (Fin (6 + 4)) K}
    (hB : B ∈ nilpotentCommutator (twoJordanBlock 6 4 K))
    (hc : coeffC (by omega) B (4 - r) ≠ 0) :
    let X := transformUnitCaseI (by omega) (by omega : 4 < 6) hr1 hr4
      (coeffA B) (coeffC (by omega) B) hc
    coeffD (X.inv * B * X.val) 0 = 0 := by
  intro X
  have hB' : X.inv * B * X.val ∈ nilpotentCommutator (twoJordanBlock 6 4 K) :=
    conj_mem_nilpotentCommutator hB
      (transformUnitCaseI_mem_stabilizerSubgroup (by omega) (by omega : 4 < 6) hr1 hr4 _ _ hc)
  exact ((mem_nilpotentCommutator_twoJordanBlock_iff (by omega) (by omega : 4 < 6) _).mp hB').2.2

private theorem conj_transformUnitCaseII_coeffD_zero {r : ℕ} {K : Type*} [Field K]
    (hr1 : 1 ≤ r) (hr4 : r ≤ 4) {B : Matrix (Fin (6 + 4)) (Fin (6 + 4)) K}
    (hB : B ∈ nilpotentCommutator (twoJordanBlock 6 4 K))
    (hb : coeffB (by omega) B (4 - r) ≠ 0) :
    let X := transformUnitCaseII (by omega) (by omega : 4 < 6) hr1 hr4
      (coeffA B) (coeffB (by omega) B) hb
    coeffD (X.val * B * X.inv) 0 = 0 := by
  intro X
  have hB' : (X⁻¹).inv * B * (X⁻¹).val ∈ nilpotentCommutator (twoJordanBlock 6 4 K) :=
    conj_mem_nilpotentCommutator hB
      (Subgroup.inv_mem _
        (transformUnitCaseII_mem_stabilizerSubgroup (by omega) (by omega : 4 < 6) hr1 hr4 _ _ hb))
  exact ((mem_nilpotentCommutator_twoJordanBlock_iff (by omega) (by omega : 4 < 6) _).mp hB').2.2

/-- **Appendix Case 1 (`r = 1`, `c_3 ≠ 0`, `main.tex:480-509`).** -/
theorem appendix_rank1_caseI {K : Type*} [Field K] (a b c d : ℕ → K)
    (ha0 : a 0 = 0) (hd0 : d 0 = 0)
    (hb0 : b 0 = 0) (hb1 : b 1 = 0) (hb2 : b 2 = 0)
    (hc0 : c 0 = 0) (hc1 : c 1 = 0) (hc2 : c 2 = 0) (hc3 : c 3 ≠ 0)
    (hd1 : d 1 = a 1) (hd2 : d 2 = a 2) (hd3 : d 3 = a 3) :
    let h64 : 4 < 6 := by omega
    let B := shortFormMatrix 6 4 a b c d
    let X := transformUnitCaseI (by omega) h64 (by omega : 1 ≤ 1) (by omega : 1 ≤ 4)
      (coeffA B) (coeffC (by omega) B) (by simpa [B, coeffC_shortFormMatrix] using hc3)
    X.inv * B * X.val =
      canonicalFormB (m := 6) (n := 4) 1
        a (fun k ↦ if k = 3 then b 3 * c 3 else 0) d := by
  intro h64 B X
  have hB : B ∈ nilpotentCommutator (twoJordanBlock 6 4 K) :=
    shortForm64_mem_nilpotentCommutator a b c d ha0 hd0
  have hvan : ∀ i < 4 - 1, coeffB (by omega) B i = 0 ∧ coeffC (by omega) B i = 0 := by
    intro i hi
    dsimp only [B]
    rw [coeffB_shortFormMatrix (by omega) _ _ _ _ (by omega),
      coeffC_shortFormMatrix (by omega) _ _ _ _ (by omega)]
    interval_cases i <;> simp [hb0, hb1, hb2, hc0, hc1, hc2]
  have had : ∀ i : ℕ, 1 ≤ i → i ≤ 4 - 1 → coeffD B i = coeffA B i := by
    intro i hi1 hir
    dsimp only [B]
    rw [coeffD_shortFormMatrix _ _ _ _ (by omega), coeffA_shortFormMatrix _ _ _ _ (by omega)]
    interval_cases i <;> simp [hd1, hd2, hd3]
  have hcan := (conj_transformUnitCaseI_eq_canonicalFormB (by omega) h64 (by omega : 1 ≤ 1)
    (by omega : 1 ≤ 4) hB hvan had (by simpa [B, coeffC_shortFormMatrix] using hc3)).1
  obtain ⟨h12, _⟩ := caseI_intertwine_coeffs (by omega) h64 (by omega : 1 ≤ 1)
    (by omega : 1 ≤ 4) hB (by simpa [B, coeffC_shortFormMatrix] using hc3)
  set B' := X.inv * B * X.val
  have hd'0 : coeffD B' 0 = 0 :=
    conj_transformUnitCaseI_coeffD_zero (by omega) (by omega) hB _
  have hd'3 : coeffD B' 3 = a 3 := by
    have h3 := congrArg (fun M ↦ coeffD M 3) hcan
    rw [canonicalFormB_def, coeffD_shortFormMatrix _ _ _ _ (by omega)] at h3
    simpa [B, coeffA_shortFormMatrix] using h3
  have hb'3 : coeffB (by omega) B' 3 = b 3 * c 3 := by
    have eq3 := h12 3 (by omega)
    rw [polyMul_three_eval, polyMul_three_eval, polyMul_three_eval, polyMul_three_eval] at eq3
    have eq3' : a 3 * a 5 + b 3 * c 3 = coeffB (by omega) B' 3 + a 5 * coeffD B' 3 := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffC_shortFormMatrix,
        ha0, hb0, hb1, hb2, hc0, hc1, hc2, hd'0] using eq3
    rw [hd'3] at eq3'
    linear_combination -eq3'
  rw [hcan, canonicalFormB_def, canonicalFormB_def]
  refine shortFormMatrix_congr (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl) (fun k hk ↦ ?_)
  · by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hk5 : k < 6 - 1
      · simp [hk0, hk5, B, coeffA_shortFormMatrix, hk]
      · simp [hk0, hk5]
  · interval_cases k <;> simp [hb'3]
  · interval_cases k <;> simp [B, coeffA_shortFormMatrix]

/-- **Appendix Case 1 (`r = 1`, `c_3 = 0`, `b_3 ≠ 0`, `main.tex:510-538`).** -/
theorem appendix_rank1_caseII {K : Type*} [Field K] (a b c d : ℕ → K)
    (ha0 : a 0 = 0) (hd0 : d 0 = 0)
    (hb0 : b 0 = 0) (hb1 : b 1 = 0) (hb2 : b 2 = 0) (hb3 : b 3 ≠ 0)
    (hc0 : c 0 = 0) (hc1 : c 1 = 0) (hc2 : c 2 = 0) (hc3 : c 3 = 0)
    (hd1 : d 1 = a 1) (hd2 : d 2 = a 2) (hd3 : d 3 = a 3) :
    let h64 : 4 < 6 := by omega
    let B := shortFormMatrix 6 4 a b c d
    let X := transformUnitCaseII (by omega) h64 (by omega : 1 ≤ 1) (by omega : 1 ≤ 4)
      (coeffA B) (coeffB (by omega) B) (by simpa [B, coeffB_shortFormMatrix] using hb3)
    X.val * B * X.inv =
      canonicalFormB' (m := 6) (n := 4) 1 a 0 d := by
  intro h64 B X
  have hB : B ∈ nilpotentCommutator (twoJordanBlock 6 4 K) :=
    shortForm64_mem_nilpotentCommutator a b c d ha0 hd0
  have hvan : ∀ i < 4 - 1, coeffB (by omega) B i = 0 ∧ coeffC (by omega) B i = 0 := by
    intro i hi
    dsimp only [B]
    rw [coeffB_shortFormMatrix (by omega) _ _ _ _ (by omega),
      coeffC_shortFormMatrix (by omega) _ _ _ _ (by omega)]
    interval_cases i <;> simp [hb0, hb1, hb2, hc0, hc1, hc2]
  have had : ∀ i : ℕ, 1 ≤ i → i ≤ 4 - 1 → coeffD B i = coeffA B i := by
    intro i hi1 hir
    dsimp only [B]
    rw [coeffD_shortFormMatrix _ _ _ _ (by omega), coeffA_shortFormMatrix _ _ _ _ (by omega)]
    interval_cases i <;> simp [hd1, hd2, hd3]
  have hcan := (conj_transformUnitCaseII_eq_canonicalFormB' (by omega) h64 (by omega : 1 ≤ 1)
    (by omega : 1 ≤ 4) hB hvan had (by simpa [B, coeffC_shortFormMatrix] using hc3)
    (by simpa [B, coeffB_shortFormMatrix] using hb3)).1
  rw [hcan, canonicalFormB'_def, canonicalFormB'_def]
  refine shortFormMatrix_congr (fun k hk ↦ ?_) (fun _ _ ↦ rfl) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hk5 : k < 6 - 1
      · simp [hk0, hk5, B, coeffA_shortFormMatrix, hk]
      · simp [hk0, hk5]
  · interval_cases k <;> simp
  · interval_cases k <;> simp [B, coeffA_shortFormMatrix]

/-- **Appendix Case 2 (`r = 2`, `c_2 ≠ 0`, `main.tex:540-574`).** -/
theorem appendix_rank2_caseI {K : Type*} [Field K] (a b c d : ℕ → K)
    (ha0 : a 0 = 0) (hd0 : d 0 = 0)
    (hb0 : b 0 = 0) (hb1 : b 1 = 0)
    (hc0 : c 0 = 0) (hc1 : c 1 = 0) (hc2 : c 2 ≠ 0)
    (hd1 : d 1 = a 1) (hd2 : d 2 = a 2) :
    let h64 : 4 < 6 := by omega
    let B := shortFormMatrix 6 4 a b c d
    let X := transformUnitCaseI (by omega) h64 (by omega : 1 ≤ 2) (by omega : 2 ≤ 4)
      (coeffA B) (coeffC (by omega) B) (by simpa [B, coeffC_shortFormMatrix] using hc2)
    X.inv * B * X.val =
      canonicalFormB (m := 6) (n := 4) 2
        a
        (fun k ↦ if k = 2 then b 2 * c 2
          else if k = 3 then b 2 * c 3 + b 3 * c 2 + (a 3 - d 3) * a 4 else 0)
        d := by
  intro h64 B X
  have hB : B ∈ nilpotentCommutator (twoJordanBlock 6 4 K) :=
    shortForm64_mem_nilpotentCommutator a b c d ha0 hd0
  have hvan : ∀ i < 4 - 2, coeffB (by omega) B i = 0 ∧ coeffC (by omega) B i = 0 := by
    intro i hi
    dsimp only [B]
    rw [coeffB_shortFormMatrix (by omega) _ _ _ _ (by omega),
      coeffC_shortFormMatrix (by omega) _ _ _ _ (by omega)]
    interval_cases i <;> simp [hb0, hb1, hc0, hc1]
  have had : ∀ i : ℕ, 1 ≤ i → i ≤ 4 - 2 → coeffD B i = coeffA B i := by
    intro i hi1 hir
    dsimp only [B]
    rw [coeffD_shortFormMatrix _ _ _ _ (by omega), coeffA_shortFormMatrix _ _ _ _ (by omega)]
    interval_cases i <;> simp [hd1, hd2]
  have hcan := (conj_transformUnitCaseI_eq_canonicalFormB (by omega) h64 (by omega : 1 ≤ 2)
    (by omega : 2 ≤ 4) hB hvan had (by simpa [B, coeffC_shortFormMatrix] using hc2)).1
  obtain ⟨h12, h22⟩ := caseI_intertwine_coeffs (by omega) h64 (by omega : 1 ≤ 2)
    (by omega : 2 ≤ 4) hB (by simpa [B, coeffC_shortFormMatrix] using hc2)
  set B' := X.inv * B * X.val
  have hd'0 : coeffD B' 0 = 0 :=
    conj_transformUnitCaseI_coeffD_zero (by omega) (by omega) hB _
  have hd'1 : coeffD B' 1 = a 1 := by
    have h1 := congrArg (fun M ↦ coeffD M 1) hcan
    rw [canonicalFormB_def, coeffD_shortFormMatrix _ _ _ _ (by omega)] at h1
    simpa [B, coeffA_shortFormMatrix] using h1
  have hd'2 : coeffD B' 2 = a 2 := by
    have h2 := congrArg (fun M ↦ coeffD M 2) hcan
    rw [canonicalFormB_def, coeffD_shortFormMatrix _ _ _ _ (by omega)] at h2
    simpa [B, coeffA_shortFormMatrix] using h2
  have hd'3 : coeffD B' 3 = d 3 := by
    have eq3 := h22 3 (by omega)
    rw [polyShift_apply, polyMul_one_eval, polyMul_three_eval, polyMul_three_eval] at eq3
    have eq3' : a 2 * c 3 + d 3 * c 2 = c 2 * coeffD B' 3 + c 3 * a 2 := by
      simpa [B, coeffA_shortFormMatrix, coeffC_shortFormMatrix, coeffD_shortFormMatrix,
        hc0, hc1, hd0, hd1, hd2, hd'0, hd'1, hd'2] using eq3
    have hmul : c 2 * (coeffD B' 3 - d 3) = 0 := by linear_combination -eq3'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc2)
  have hb'2 : coeffB (by omega) B' 2 = b 2 * c 2 := by
    have eq2 := h12 2 (by omega)
    rw [polyMul_two_eval, polyMul_two_eval, polyMul_two_eval, polyMul_two_eval] at eq2
    have eq2' : a 1 * a 5 + a 2 * a 4 + b 2 * c 2 =
        coeffB (by omega) B' 2 + (a 4 * coeffD B' 2 + a 5 * coeffD B' 1) := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffC_shortFormMatrix,
        ha0, hb0, hb1, hc0, hc1, hd'0] using eq2
    rw [hd'1, hd'2] at eq2'
    linear_combination -eq2'
  have hb'3 : coeffB (by omega) B' 3 = b 2 * c 3 + b 3 * c 2 + (a 3 - d 3) * a 4 := by
    have eq3 := h12 3 (by omega)
    rw [polyMul_three_eval, polyMul_three_eval, polyMul_three_eval, polyMul_three_eval] at eq3
    have eq3' : a 2 * a 5 + a 3 * a 4 + (b 2 * c 3 + b 3 * c 2) =
        coeffB (by omega) B' 3 + (a 4 * coeffD B' 3 + a 5 * coeffD B' 2) := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffC_shortFormMatrix,
        ha0, hb0, hb1, hc0, hc1, hd'0, hd'1] using eq3
    rw [hd'2, hd'3] at eq3'
    linear_combination -eq3'
  rw [hcan, canonicalFormB_def, canonicalFormB_def]
  refine shortFormMatrix_congr (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl) (fun k hk ↦ ?_)
  · by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hk4 : k < 6 - 2
      · simp [hk0, hk4, B, coeffA_shortFormMatrix, hk]
      · simp [hk0, hk4]
  · interval_cases k <;> simp [hb'2, hb'3]
  · interval_cases k <;> simp [B, coeffA_shortFormMatrix, hd'3]

/-- **Appendix Case 2 (`r = 2`, `c_2 = 0`, `b_2 ≠ 0`, `main.tex:575-606`).** -/
theorem appendix_rank2_caseII {K : Type*} [Field K] (a b c d : ℕ → K)
    (ha0 : a 0 = 0) (hd0 : d 0 = 0)
    (hb0 : b 0 = 0) (hb1 : b 1 = 0) (hb2 : b 2 ≠ 0)
    (hc0 : c 0 = 0) (hc1 : c 1 = 0) (hc2 : c 2 = 0)
    (hd1 : d 1 = a 1) (hd2 : d 2 = a 2) :
    let h64 : 4 < 6 := by omega
    let B := shortFormMatrix 6 4 a b c d
    let X := transformUnitCaseII (by omega) h64 (by omega : 1 ≤ 2) (by omega : 2 ≤ 4)
      (coeffA B) (coeffB (by omega) B) (by simpa [B, coeffB_shortFormMatrix] using hb2)
    X.val * B * X.inv =
      canonicalFormB' (m := 6) (n := 4) 2
        a (fun k ↦ if k = 3 then b 2 * c 3 + (a 3 - d 3) * a 4 else 0) d := by
  intro h64 B X
  have hB : B ∈ nilpotentCommutator (twoJordanBlock 6 4 K) :=
    shortForm64_mem_nilpotentCommutator a b c d ha0 hd0
  have hvan : ∀ i < 4 - 2, coeffB (by omega) B i = 0 ∧ coeffC (by omega) B i = 0 := by
    intro i hi
    dsimp only [B]
    rw [coeffB_shortFormMatrix (by omega) _ _ _ _ (by omega),
      coeffC_shortFormMatrix (by omega) _ _ _ _ (by omega)]
    interval_cases i <;> simp [hb0, hb1, hc0, hc1]
  have had : ∀ i : ℕ, 1 ≤ i → i ≤ 4 - 2 → coeffD B i = coeffA B i := by
    intro i hi1 hir
    dsimp only [B]
    rw [coeffD_shortFormMatrix _ _ _ _ (by omega), coeffA_shortFormMatrix _ _ _ _ (by omega)]
    interval_cases i <;> simp [hd1, hd2]
  have hcan := (conj_transformUnitCaseII_eq_canonicalFormB' (by omega) h64 (by omega : 1 ≤ 2)
    (by omega : 2 ≤ 4) hB hvan had (by simpa [B, coeffC_shortFormMatrix] using hc2)
    (by simpa [B, coeffB_shortFormMatrix] using hb2)).1
  obtain ⟨h21, h22⟩ := caseII_intertwine_coeffs (by omega) h64 (by omega : 1 ≤ 2)
    (by omega : 2 ≤ 4) hB (by simpa [B, coeffB_shortFormMatrix] using hb2)
  set B' := X.val * B * X.inv
  have hd'0 : coeffD B' 0 = 0 :=
    conj_transformUnitCaseII_coeffD_zero (by omega) (by omega) hB _
  have hd'1 : coeffD B' 1 = a 1 := by
    have h1 := congrArg (fun M ↦ coeffD M 1) hcan
    rw [canonicalFormB'_def, coeffD_shortFormMatrix _ _ _ _ (by omega)] at h1
    simpa [B, coeffA_shortFormMatrix] using h1
  have hd'2 : coeffD B' 2 = a 2 := by
    have h2 := congrArg (fun M ↦ coeffD M 2) hcan
    rw [canonicalFormB'_def, coeffD_shortFormMatrix _ _ _ _ (by omega)] at h2
    simpa [B, coeffA_shortFormMatrix] using h2
  have hd'3 : coeffD B' 3 = d 3 := by
    have eq3 := h22 3 (by omega)
    rw [polyShift_apply, polyMul_one_eval, polyMul_three_eval, polyMul_three_eval] at eq3
    have eq3' : b 2 * d 3 + b 3 * a 2 = a 2 * b 3 + coeffD B' 3 * b 2 := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffD_shortFormMatrix,
        hb0, hb1, hd0, hd1, hd2, hd'0, hd'1, hd'2] using eq3
    have hmul : (coeffD B' 3 - d 3) * b 2 = 0 := by linear_combination -eq3'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hb2)
  have hc'3 : coeffC (by omega) B' 3 = b 2 * c 3 + (a 3 - d 3) * a 4 := by
    have eq3 := h21 3 (by omega)
    rw [polyMul_three_eval, polyMul_three_eval, polyMul_three_eval, polyMul_three_eval] at eq3
    have eq3' : a 4 * a 3 + a 5 * a 2 + b 2 * c 3 =
        coeffC (by omega) B' 3 + (coeffD B' 2 * a 5 + coeffD B' 3 * a 4) := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffC_shortFormMatrix,
        ha0, hb0, hb1, hc0, hc1, hc2, hd'0, hd'1] using eq3
    rw [hd'2, hd'3] at eq3'
    linear_combination -eq3'
  rw [hcan, canonicalFormB'_def, canonicalFormB'_def]
  refine shortFormMatrix_congr (fun k hk ↦ ?_) (fun _ _ ↦ rfl) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hk4 : k < 6 - 2
      · simp [hk0, hk4, B, coeffA_shortFormMatrix, hk]
      · simp [hk0, hk4]
  · interval_cases k <;> simp [hc'3]
  · interval_cases k <;> simp [B, coeffA_shortFormMatrix, hd'3]

/-- **Appendix Case 3 (`r = 3`, `c_1 ≠ 0`, `main.tex:608-643`).** -/
theorem appendix_rank3_caseI {K : Type*} [Field K] (a b c d : ℕ → K)
    (ha0 : a 0 = 0) (hd0 : d 0 = 0)
    (hb0 : b 0 = 0) (hc0 : c 0 = 0) (hc1 : c 1 ≠ 0)
    (hd1 : d 1 = a 1) :
    let h64 : 4 < 6 := by omega
    let B := shortFormMatrix 6 4 a b c d
    let X := transformUnitCaseI (by omega) h64 (by omega : 1 ≤ 3) (by omega : 3 ≤ 4)
      (coeffA B) (coeffC (by omega) B) (by simpa [B, coeffC_shortFormMatrix] using hc1)
    X.inv * B * X.val =
      canonicalFormB (m := 6) (n := 4) 3
        a
        (fun k ↦ if k = 1 then b 1 * c 1
          else if k = 2 then b 1 * c 2 + b 2 * c 1 + (a 2 - d 2) * a 3
          else if k = 3 then b 1 * c 3 + b 2 * c 2 + b 3 * c 1 + (a 2 - d 2) * a 4 - a 3 * d 3
          else 0)
        (fun k ↦ if k = 2 then d 2 else if k = 3 then a 3 + d 3 else d k) := by
  intro h64 B X
  have hB : B ∈ nilpotentCommutator (twoJordanBlock 6 4 K) :=
    shortForm64_mem_nilpotentCommutator a b c d ha0 hd0
  have hvan : ∀ i < 4 - 3, coeffB (by omega) B i = 0 ∧ coeffC (by omega) B i = 0 := by
    intro i hi
    dsimp only [B]
    rw [coeffB_shortFormMatrix (by omega) _ _ _ _ (by omega),
      coeffC_shortFormMatrix (by omega) _ _ _ _ (by omega)]
    interval_cases i; simp [hb0, hc0]
  have had : ∀ i : ℕ, 1 ≤ i → i ≤ 4 - 3 → coeffD B i = coeffA B i := by
    intro i hi1 hir
    dsimp only [B]
    rw [coeffD_shortFormMatrix _ _ _ _ (by omega), coeffA_shortFormMatrix _ _ _ _ (by omega)]
    interval_cases i; simp [hd1]
  have hcan := (conj_transformUnitCaseI_eq_canonicalFormB (by omega) h64 (by omega : 1 ≤ 3)
    (by omega : 3 ≤ 4) hB hvan had (by simpa [B, coeffC_shortFormMatrix] using hc1)).1
  obtain ⟨h12, h22⟩ := caseI_intertwine_coeffs (by omega) h64 (by omega : 1 ≤ 3)
    (by omega : 3 ≤ 4) hB (by simpa [B, coeffC_shortFormMatrix] using hc1)
  set B' := X.inv * B * X.val
  have hd'0 : coeffD B' 0 = 0 :=
    conj_transformUnitCaseI_coeffD_zero (by omega) (by omega) hB _
  have hd'1 : coeffD B' 1 = a 1 := by
    have h1 := congrArg (fun M ↦ coeffD M 1) hcan
    rw [canonicalFormB_def, coeffD_shortFormMatrix _ _ _ _ (by omega)] at h1
    simpa [B, coeffA_shortFormMatrix] using h1
  have hd'2 : coeffD B' 2 = d 2 := by
    have eq2 := h22 2 (by omega)
    rw [polyShift_apply, polyMul_zero_eval, polyMul_two_eval, polyMul_two_eval] at eq2
    have eq2' : a 1 * c 2 + d 2 * c 1 = c 1 * coeffD B' 2 + c 2 * a 1 := by
      simpa [B, coeffC_shortFormMatrix, coeffD_shortFormMatrix,
        hc0, hd0, hd1, hd'0, hd'1] using eq2
    have hmul : c 1 * (coeffD B' 2 - d 2) = 0 := by linear_combination -eq2'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc1)
  have hd'3 : coeffD B' 3 = a 3 + d 3 := by
    have eq3 := h22 3 (by omega)
    rw [polyShift_apply, polyMul_one_eval, polyMul_three_eval, polyMul_three_eval] at eq3
    have eq3' : c 1 * a 3 + (a 1 * c 3 + d 2 * c 2 + d 3 * c 1) =
        c 1 * coeffD B' 3 + c 2 * d 2 + c 3 * a 1 := by
      simpa [B, coeffA_shortFormMatrix, coeffC_shortFormMatrix, coeffD_shortFormMatrix,
        hc0, hd0, hd1, hd'0, hd'1, hd'2] using eq3
    have hmul : c 1 * (coeffD B' 3 - (a 3 + d 3)) = 0 := by linear_combination -eq3'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc1)
  have hb'1 : coeffB (by omega) B' 1 = b 1 * c 1 := by
    have eq1 := h12 1 (by omega)
    rw [polyMul_one_eval, polyMul_one_eval, polyMul_one_eval, polyMul_one_eval] at eq1
    have eq1' : a 1 * a 3 + b 1 * c 1 = coeffB (by omega) B' 1 + a 3 * coeffD B' 1 := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffC_shortFormMatrix,
        ha0, hb0, hd'0] using eq1
    rw [hd'1] at eq1'
    linear_combination -eq1'
  have hb'2 : coeffB (by omega) B' 2 = b 1 * c 2 + b 2 * c 1 + (a 2 - d 2) * a 3 := by
    have eq2 := h12 2 (by omega)
    rw [polyMul_two_eval, polyMul_two_eval, polyMul_two_eval, polyMul_two_eval] at eq2
    have eq2' : a 1 * a 4 + a 2 * a 3 + (b 1 * c 2 + b 2 * c 1) =
        coeffB (by omega) B' 2 + (a 3 * coeffD B' 2 + a 4 * a 1) := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffC_shortFormMatrix,
        ha0, hb0, hd'0, hd'1] using eq2
    rw [hd'2] at eq2'
    linear_combination -eq2'
  have hb'3 : coeffB (by omega) B' 3 =
      b 1 * c 3 + b 2 * c 2 + b 3 * c 1 + (a 2 - d 2) * a 4 - a 3 * d 3 := by
    have eq3 := h12 3 (by omega)
    rw [polyMul_three_eval, polyMul_three_eval, polyMul_three_eval, polyMul_three_eval] at eq3
    have eq3' : a 1 * a 5 + a 2 * a 4 + a 3 * a 3 + (b 1 * c 3 + b 2 * c 2 + b 3 * c 1) =
        coeffB (by omega) B' 3 + (a 3 * coeffD B' 3 + a 4 * d 2 + a 5 * a 1) := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffC_shortFormMatrix,
        ha0, hb0, hd'0, hd'1, hd'2] using eq3
    rw [hd'3] at eq3'
    linear_combination -eq3'
  rw [hcan, canonicalFormB_def, canonicalFormB_def]
  refine shortFormMatrix_congr (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl) (fun k hk ↦ ?_)
  · by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hk3 : k < 6 - 3
      · simp [hk0, hk3, B, coeffA_shortFormMatrix, hk]
      · simp [hk0, hk3]
  · interval_cases k <;> simp [hb'1, hb'2, hb'3]
  · interval_cases k <;> simp [B, coeffA_shortFormMatrix, hd'2, hd'3]

/-- **Appendix Case 3 (`r = 3`, `c_1 = 0`, `b_1 ≠ 0`, `main.tex:644-677`).** -/
theorem appendix_rank3_caseII {K : Type*} [Field K] (a b c d : ℕ → K)
    (ha0 : a 0 = 0) (hd0 : d 0 = 0)
    (hb0 : b 0 = 0) (hb1 : b 1 ≠ 0)
    (hc0 : c 0 = 0) (hc1 : c 1 = 0)
    (hd1 : d 1 = a 1) :
    let h64 : 4 < 6 := by omega
    let B := shortFormMatrix 6 4 a b c d
    let X := transformUnitCaseII (by omega) h64 (by omega : 1 ≤ 3) (by omega : 3 ≤ 4)
      (coeffA B) (coeffB (by omega) B) (by simpa [B, coeffB_shortFormMatrix] using hb1)
    X.val * B * X.inv =
      canonicalFormB' (m := 6) (n := 4) 3
        a
        (fun k ↦ if k = 2 then b 1 * c 2 + (a 2 - d 2) * a 3
          else if k = 3 then b 1 * c 3 + b 2 * c 2 + (a 2 - d 2) * a 4 - a 3 * d 3
          else 0)
        (fun k ↦ if k = 2 then d 2 else if k = 3 then a 3 + d 3 else d k) := by
  intro h64 B X
  have hB : B ∈ nilpotentCommutator (twoJordanBlock 6 4 K) :=
    shortForm64_mem_nilpotentCommutator a b c d ha0 hd0
  have hvan : ∀ i < 4 - 3, coeffB (by omega) B i = 0 ∧ coeffC (by omega) B i = 0 := by
    intro i hi
    dsimp only [B]
    rw [coeffB_shortFormMatrix (by omega) _ _ _ _ (by omega),
      coeffC_shortFormMatrix (by omega) _ _ _ _ (by omega)]
    interval_cases i; simp [hb0, hc0]
  have had : ∀ i : ℕ, 1 ≤ i → i ≤ 4 - 3 → coeffD B i = coeffA B i := by
    intro i hi1 hir
    dsimp only [B]
    rw [coeffD_shortFormMatrix _ _ _ _ (by omega), coeffA_shortFormMatrix _ _ _ _ (by omega)]
    interval_cases i; simp [hd1]
  have hcan := (conj_transformUnitCaseII_eq_canonicalFormB' (by omega) h64 (by omega : 1 ≤ 3)
    (by omega : 3 ≤ 4) hB hvan had (by simpa [B, coeffC_shortFormMatrix] using hc1)
    (by simpa [B, coeffB_shortFormMatrix] using hb1)).1
  obtain ⟨h21, h22⟩ := caseII_intertwine_coeffs (by omega) h64 (by omega : 1 ≤ 3)
    (by omega : 3 ≤ 4) hB (by simpa [B, coeffB_shortFormMatrix] using hb1)
  set B' := X.val * B * X.inv
  have hd'0 : coeffD B' 0 = 0 :=
    conj_transformUnitCaseII_coeffD_zero (by omega) (by omega) hB _
  have hd'1 : coeffD B' 1 = a 1 := by
    have h1 := congrArg (fun M ↦ coeffD M 1) hcan
    rw [canonicalFormB'_def, coeffD_shortFormMatrix _ _ _ _ (by omega)] at h1
    simpa [B, coeffA_shortFormMatrix] using h1
  have hd'2 : coeffD B' 2 = d 2 := by
    have eq2 := h22 2 (by omega)
    rw [polyShift_apply, polyMul_zero_eval, polyMul_two_eval, polyMul_two_eval] at eq2
    have eq2' : b 1 * d 2 + b 2 * a 1 = a 1 * b 2 + coeffD B' 2 * b 1 := by
      simpa [B, coeffB_shortFormMatrix, coeffD_shortFormMatrix,
        hb0, hd0, hd1, hd'0, hd'1] using eq2
    have hmul : (coeffD B' 2 - d 2) * b 1 = 0 := by linear_combination -eq2'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hb1)
  have hd'3 : coeffD B' 3 = a 3 + d 3 := by
    have eq3 := h22 3 (by omega)
    rw [polyShift_apply, polyMul_one_eval, polyMul_three_eval, polyMul_three_eval] at eq3
    have eq3' : a 3 * b 1 + (b 1 * d 3 + b 2 * d 2 + b 3 * a 1) =
        a 1 * b 3 + d 2 * b 2 + coeffD B' 3 * b 1 := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffD_shortFormMatrix,
        hb0, hd0, hd1, hd'0, hd'1, hd'2] using eq3
    have hmul : (coeffD B' 3 - (a 3 + d 3)) * b 1 = 0 := by linear_combination -eq3'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hb1)
  have hc'2 : coeffC (by omega) B' 2 = b 1 * c 2 + (a 2 - d 2) * a 3 := by
    have eq2 := h21 2 (by omega)
    rw [polyMul_two_eval, polyMul_two_eval, polyMul_two_eval, polyMul_two_eval] at eq2
    have eq2' : a 3 * a 2 + a 4 * a 1 + b 1 * c 2 =
        coeffC (by omega) B' 2 + (a 1 * a 4 + coeffD B' 2 * a 3) := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffC_shortFormMatrix,
        ha0, hc0, hc1, hd'0, hd'1] using eq2
    rw [hd'2] at eq2'
    linear_combination -eq2'
  have hc'3 : coeffC (by omega) B' 3 =
      b 1 * c 3 + b 2 * c 2 + (a 2 - d 2) * a 4 - a 3 * d 3 := by
    have eq3 := h21 3 (by omega)
    rw [polyMul_three_eval, polyMul_three_eval, polyMul_three_eval, polyMul_three_eval] at eq3
    have eq3' : a 3 * a 3 + a 4 * a 2 + a 5 * a 1 + (b 1 * c 3 + b 2 * c 2) =
        coeffC (by omega) B' 3 + (a 1 * a 5 + d 2 * a 4 + coeffD B' 3 * a 3) := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffC_shortFormMatrix,
        ha0, hc0, hc1, hd'0, hd'1, hd'2] using eq3
    rw [hd'3] at eq3'
    linear_combination -eq3'
  rw [hcan, canonicalFormB'_def, canonicalFormB'_def]
  refine shortFormMatrix_congr (fun k hk ↦ ?_) (fun _ _ ↦ rfl) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hk3 : k < 6 - 3
      · simp [hk0, hk3, B, coeffA_shortFormMatrix, hk]
      · simp [hk0, hk3]
  · interval_cases k <;> simp [hc'2, hc'3]
  · interval_cases k <;> simp [B, coeffA_shortFormMatrix, hd'2, hd'3]

/-- **Appendix Case 4 (`r = 4`, `c_0 ≠ 0`, `main.tex:678-714`).** -/
theorem appendix_rank4_caseI {K : Type*} [Field K] (a b c d : ℕ → K)
    (ha0 : a 0 = 0) (hd0 : d 0 = 0) (hc0 : c 0 ≠ 0) :
    let h64 : 4 < 6 := by omega
    let B := shortFormMatrix 6 4 a b c d
    let X := transformUnitCaseI (by omega) h64 (by omega : 1 ≤ 4) (by omega : 4 ≤ 4)
      (coeffA B) (coeffC (by omega) B) (by simpa [B, coeffC_shortFormMatrix] using hc0)
    X.inv * B * X.val =
      canonicalFormB (m := 6) (n := 4) 4
        a
        (fun k ↦ if k = 0 then b 0 * c 0
          else if k = 1 then b 0 * c 1 + b 1 * c 0 + (a 1 - d 1) * a 2
          else if k = 2 then b 0 * c 2 + b 1 * c 1 + b 2 * c 0 + (a 1 - d 1) * a 3 - a 2 * d 2
          else if k = 3 then
            b 0 * c 3 + b 1 * c 2 + b 2 * c 1 + b 3 * c 0 +
              (a 1 - d 1) * a 4 - a 2 * d 3 - a 3 * d 2
          else 0)
        (fun k ↦ if k = 2 then a 2 + d 2 else if k = 3 then a 3 + d 3 else d k) := by
  intro h64 B X
  have hB : B ∈ nilpotentCommutator (twoJordanBlock 6 4 K) :=
    shortForm64_mem_nilpotentCommutator a b c d ha0 hd0
  have hcan := (conj_transformUnitCaseI_eq_canonicalFormB (by omega) h64 (by omega : 1 ≤ 4)
    (by omega : 4 ≤ 4) hB (fun _ hi ↦ by omega) (fun _ h1 h2 ↦ by omega)
    (by simpa [B, coeffC_shortFormMatrix] using hc0)).1
  obtain ⟨h12, h22⟩ := caseI_intertwine_coeffs (by omega) h64 (by omega : 1 ≤ 4)
    (by omega : 4 ≤ 4) hB (by simpa [B, coeffC_shortFormMatrix] using hc0)
  set B' := X.inv * B * X.val
  have hd'0 : coeffD B' 0 = 0 :=
    conj_transformUnitCaseI_coeffD_zero (by omega) (by omega) hB _
  have hd'1 : coeffD B' 1 = d 1 := by
    have eq1 := h22 1 (by omega)
    rw [polyShift_apply, polyMul_one_eval, polyMul_one_eval] at eq1
    have eq1' : d 1 * c 0 = c 0 * coeffD B' 1 := by
      simpa [B, coeffC_shortFormMatrix, coeffD_shortFormMatrix, hd0, hd'0] using eq1
    have hmul : c 0 * (coeffD B' 1 - d 1) = 0 := by linear_combination -eq1'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc0)
  have hd'2 : coeffD B' 2 = a 2 + d 2 := by
    have eq2 := h22 2 (by omega)
    rw [polyShift_apply, polyMul_zero_eval, polyMul_two_eval, polyMul_two_eval] at eq2
    have eq2' : c 0 * a 2 + (d 1 * c 1 + d 2 * c 0) =
        c 0 * coeffD B' 2 + c 1 * d 1 := by
      simpa [B, coeffA_shortFormMatrix, coeffC_shortFormMatrix, coeffD_shortFormMatrix,
        hd0, hd'0, hd'1] using eq2
    have hmul : c 0 * (coeffD B' 2 - (a 2 + d 2)) = 0 := by linear_combination -eq2'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc0)
  have hd'3 : coeffD B' 3 = a 3 + d 3 := by
    have eq3 := h22 3 (by omega)
    rw [polyShift_apply, polyMul_one_eval, polyMul_three_eval, polyMul_three_eval] at eq3
    have eq3' : c 0 * a 3 + c 1 * a 2 + (d 1 * c 2 + d 2 * c 1 + d 3 * c 0) =
        c 0 * coeffD B' 3 + c 1 * (a 2 + d 2) + c 2 * d 1 := by
      simpa [B, coeffA_shortFormMatrix, coeffC_shortFormMatrix, coeffD_shortFormMatrix,
        hd0, hd'0, hd'1, hd'2] using eq3
    have hmul : c 0 * (coeffD B' 3 - (a 3 + d 3)) = 0 := by linear_combination -eq3'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc0)
  have hb'0 : coeffB (by omega) B' 0 = b 0 * c 0 := by
    have eq0 := h12 0 (by omega)
    rw [polyMul_zero_eval, polyMul_zero_eval, polyMul_zero_eval, polyMul_zero_eval] at eq0
    have eq0' : b 0 * c 0 = coeffB (by omega) B' 0 := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffC_shortFormMatrix,
        ha0, hd'0] using eq0
    exact eq0'.symm
  have hb'1 : coeffB (by omega) B' 1 = b 0 * c 1 + b 1 * c 0 + (a 1 - d 1) * a 2 := by
    have eq1 := h12 1 (by omega)
    rw [polyMul_one_eval, polyMul_one_eval, polyMul_one_eval, polyMul_one_eval] at eq1
    have eq1' : a 1 * a 2 + (b 0 * c 1 + b 1 * c 0) = coeffB (by omega) B' 1 + a 2 * d 1 := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffC_shortFormMatrix,
        ha0, hd'0, hd'1] using eq1
    linear_combination -eq1'
  have hb'2 : coeffB (by omega) B' 2 =
      b 0 * c 2 + b 1 * c 1 + b 2 * c 0 + (a 1 - d 1) * a 3 - a 2 * d 2 := by
    have eq2 := h12 2 (by omega)
    rw [polyMul_two_eval, polyMul_two_eval, polyMul_two_eval, polyMul_two_eval] at eq2
    have eq2' : a 1 * a 3 + a 2 * a 2 + (b 0 * c 2 + b 1 * c 1 + b 2 * c 0) =
        coeffB (by omega) B' 2 + (a 2 * (a 2 + d 2) + a 3 * d 1) := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffC_shortFormMatrix,
        ha0, hd'0, hd'1, hd'2] using eq2
    linear_combination -eq2'
  have hb'3 : coeffB (by omega) B' 3 =
      b 0 * c 3 + b 1 * c 2 + b 2 * c 1 + b 3 * c 0 +
        (a 1 - d 1) * a 4 - a 2 * d 3 - a 3 * d 2 := by
    have eq3 := h12 3 (by omega)
    rw [polyMul_three_eval, polyMul_three_eval, polyMul_three_eval, polyMul_three_eval] at eq3
    have eq3' : a 1 * a 4 + a 2 * a 3 + a 3 * a 2 +
        (b 0 * c 3 + b 1 * c 2 + b 2 * c 1 + b 3 * c 0) =
        coeffB (by omega) B' 3 + (a 2 * (a 3 + d 3) + a 3 * (a 2 + d 2) + a 4 * d 1) := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffC_shortFormMatrix,
        ha0, hd'0, hd'1, hd'2, hd'3] using eq3
    linear_combination -eq3'
  rw [hcan, canonicalFormB_def, canonicalFormB_def]
  refine shortFormMatrix_congr (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl) (fun k hk ↦ ?_)
  · by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hk2 : k < 6 - 4
      · simp [hk0, hk2, B, coeffA_shortFormMatrix, hk]
      · simp [hk0, hk2]
  · interval_cases k <;> simp [hb'0, hb'1, hb'2, hb'3]
  · interval_cases k <;> simp [hd'1, hd'2, hd'3]

/-- **Appendix Case 4 (`r = 4`, `c_0 = 0`, `b_0 ≠ 0`, `main.tex:715-749`).** -/
theorem appendix_rank4_caseII {K : Type*} [Field K] (a b c d : ℕ → K)
    (ha0 : a 0 = 0) (hd0 : d 0 = 0) (hc0 : c 0 = 0) (hb0 : b 0 ≠ 0) :
    let h64 : 4 < 6 := by omega
    let B := shortFormMatrix 6 4 a b c d
    let X := transformUnitCaseII (by omega) h64 (by omega : 1 ≤ 4) (by omega : 4 ≤ 4)
      (coeffA B) (coeffB (by omega) B) (by simpa [B, coeffB_shortFormMatrix] using hb0)
    X.val * B * X.inv =
      canonicalFormB' (m := 6) (n := 4) 4
        a
        (fun k ↦ if k = 1 then b 0 * c 1 + (a 1 - d 1) * a 2
          else if k = 2 then b 0 * c 2 + b 1 * c 1 + (a 1 - d 1) * a 3 - a 2 * d 2
          else if k = 3 then
            b 0 * c 3 + b 1 * c 2 + b 2 * c 1 + (a 1 - d 1) * a 4 - a 2 * d 3 - a 3 * d 2
          else 0)
        (fun k ↦ if k = 2 then a 2 + d 2 else if k = 3 then a 3 + d 3 else d k) := by
  intro h64 B X
  have hB : B ∈ nilpotentCommutator (twoJordanBlock 6 4 K) :=
    shortForm64_mem_nilpotentCommutator a b c d ha0 hd0
  have hcan := (conj_transformUnitCaseII_eq_canonicalFormB' (by omega) h64 (by omega : 1 ≤ 4)
    (by omega : 4 ≤ 4) hB (fun _ hi ↦ by omega) (fun _ h1 h2 ↦ by omega)
    (by simpa [B, coeffC_shortFormMatrix] using hc0)
    (by simpa [B, coeffB_shortFormMatrix] using hb0)).1
  obtain ⟨h21, h22⟩ := caseII_intertwine_coeffs (by omega) h64 (by omega : 1 ≤ 4)
    (by omega : 4 ≤ 4) hB (by simpa [B, coeffB_shortFormMatrix] using hb0)
  set B' := X.val * B * X.inv
  have hd'0 : coeffD B' 0 = 0 :=
    conj_transformUnitCaseII_coeffD_zero (by omega) (by omega) hB _
  have hd'1 : coeffD B' 1 = d 1 := by
    have eq1 := h22 1 (by omega)
    rw [polyShift_apply, polyMul_one_eval, polyMul_one_eval] at eq1
    have eq1' : b 0 * d 1 = coeffD B' 1 * b 0 := by
      simpa [B, coeffB_shortFormMatrix, coeffD_shortFormMatrix, hd0, hd'0] using eq1
    have hmul : (coeffD B' 1 - d 1) * b 0 = 0 := by linear_combination -eq1'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hb0)
  have hd'2 : coeffD B' 2 = a 2 + d 2 := by
    have eq2 := h22 2 (by omega)
    rw [polyShift_apply, polyMul_zero_eval, polyMul_two_eval, polyMul_two_eval] at eq2
    have eq2' : a 2 * b 0 + (b 0 * d 2 + b 1 * d 1) =
        d 1 * b 1 + coeffD B' 2 * b 0 := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffD_shortFormMatrix,
        hd0, hd'0, hd'1] using eq2
    have hmul : (coeffD B' 2 - (a 2 + d 2)) * b 0 = 0 := by linear_combination -eq2'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hb0)
  have hd'3 : coeffD B' 3 = a 3 + d 3 := by
    have eq3 := h22 3 (by omega)
    rw [polyShift_apply, polyMul_one_eval, polyMul_three_eval, polyMul_three_eval] at eq3
    have eq3' : a 2 * b 1 + a 3 * b 0 + (b 0 * d 3 + b 1 * d 2 + b 2 * d 1) =
        d 1 * b 2 + (a 2 + d 2) * b 1 + coeffD B' 3 * b 0 := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffD_shortFormMatrix,
        hd0, hd'0, hd'1, hd'2] using eq3
    have hmul : (coeffD B' 3 - (a 3 + d 3)) * b 0 = 0 := by linear_combination -eq3'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hb0)
  have hc'1 : coeffC (by omega) B' 1 = b 0 * c 1 + (a 1 - d 1) * a 2 := by
    have eq1 := h21 1 (by omega)
    rw [polyMul_one_eval, polyMul_one_eval, polyMul_one_eval, polyMul_one_eval] at eq1
    have eq1' : a 2 * a 1 + b 0 * c 1 = coeffC (by omega) B' 1 + d 1 * a 2 := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffC_shortFormMatrix,
        ha0, hc0, hd'0, hd'1] using eq1
    linear_combination -eq1'
  have hc'2 : coeffC (by omega) B' 2 =
      b 0 * c 2 + b 1 * c 1 + (a 1 - d 1) * a 3 - a 2 * d 2 := by
    have eq2 := h21 2 (by omega)
    rw [polyMul_two_eval, polyMul_two_eval, polyMul_two_eval, polyMul_two_eval] at eq2
    have eq2' : a 2 * a 2 + a 3 * a 1 + (b 0 * c 2 + b 1 * c 1) =
        coeffC (by omega) B' 2 + (d 1 * a 3 + (a 2 + d 2) * a 2) := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffC_shortFormMatrix,
        ha0, hc0, hd'0, hd'1, hd'2] using eq2
    linear_combination -eq2'
  have hc'3 : coeffC (by omega) B' 3 =
      b 0 * c 3 + b 1 * c 2 + b 2 * c 1 + (a 1 - d 1) * a 4 - a 2 * d 3 - a 3 * d 2 := by
    have eq3 := h21 3 (by omega)
    rw [polyMul_three_eval, polyMul_three_eval, polyMul_three_eval, polyMul_three_eval] at eq3
    have eq3' : a 2 * a 3 + a 3 * a 2 + a 4 * a 1 + (b 0 * c 3 + b 1 * c 2 + b 2 * c 1) =
        coeffC (by omega) B' 3 + (d 1 * a 4 + (a 2 + d 2) * a 3 + (a 3 + d 3) * a 2) := by
      simpa [B, coeffA_shortFormMatrix, coeffB_shortFormMatrix, coeffC_shortFormMatrix,
        ha0, hc0, hd'0, hd'1, hd'2, hd'3] using eq3
    linear_combination -eq3'
  rw [hcan, canonicalFormB'_def, canonicalFormB'_def]
  refine shortFormMatrix_congr (fun k hk ↦ ?_) (fun _ _ ↦ rfl) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hk2 : k < 6 - 4
      · simp [hk0, hk2, B, coeffA_shortFormMatrix, hk]
      · simp [hk0, hk2]
  · interval_cases k <;> simp [hc'1, hc'2, hc'3]
  · interval_cases k <;> simp [hd'1, hd'2, hd'3]

end Appendix64

/-! ### 3. Boundary counterexample at `(m, n) = (1, 0)` for Lemma 2.1 / Lemma 2.2 -/

section BoundaryCheck

/-- At `(m, n) = (1, 0)` (which satisfies `s = m - n = 1 ≥ 1` without `n ≥ 1`), the pair
`(J_1 ⊕ J_0, 0)` is a commuting nilpotent pair and is indecomposable, yet no integer `r` satisfies
`1 ≤ r ≤ n`. -/
theorem indecomposable_twoJordanBlock_one_zero (R : Type*) [Semiring R] :
    IsCommutingNilpotentPair (twoJordanBlock 1 0 R) (0 : Matrix (Fin (1 + 0)) (Fin (1 + 0)) R) ∧
    IsIndecomposablePair (twoJordanBlock 1 0 R) (0 : Matrix (Fin (1 + 0)) (Fin (1 + 0)) R) ∧
    ¬ ∃ r : ℕ, 1 ≤ r ∧ r ≤ 0 := by
  refine ⟨⟨by simp, twoJordanBlock_pow_eq_zero (le_refl 1) (Nat.zero_le 1), by simp⟩, ?_, ?_⟩
  · rintro ⟨n₁, n₂, hn₁, hn₂, hsum, _⟩
    omega
  · rintro ⟨r, hr1, hr0⟩
    omega

/-- Counterexample to the literal leading-entry scaling formula
`(b'_{n-r}, c'_{n-r}) = (b_{n-r} w_0, c_{n-r} w_0^{-1})` displayed in the proofs of Lemma 2.2
(`main.tex:302`) and Theorem 3.1 (`main.tex:385`): for `(m, n) = (2, 1)` over `ℚ`, taking
`X ∈ Stab(J_2 ⊕ J_1)` with `x_0 = 2` and `w_0 = 1` yields `b'_0 = 2⁻¹ ≠ b_0 * w_0` and
`c'_0 = 2 ≠ c_0 * w_0⁻¹`. -/
theorem leading_coeffs_literal_counterexample :
    let h21 : 1 ≤ 2 := by omega
    let B : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℚ :=
      shortFormMatrix 2 1 0 (fun _ ↦ 1) (fun _ ↦ 1) 0
    let Xmat : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℚ :=
      shortFormMatrix 2 1 (fun i ↦ if i = 0 then 2 else 0) 0 0 (fun i ↦ if i = 0 then 1 else 0)
    ∃ X : (Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℚ)ˣ,
      X.val = Xmat ∧
      B ∈ nilpotentCommutator (twoJordanBlock 2 1 ℚ) ∧
      IsIndecomposablePair (twoJordanBlock 2 1 ℚ) B ∧
      X ∈ stabilizerSubgroup (twoJordanBlock 2 1 ℚ) ∧
      coeffB h21 (X.inv * B * X.val) 0 ≠ coeffB h21 B 0 * coeffD X.val 0 ∧
      coeffC h21 (X.inv * B * X.val) 0 ≠ coeffC h21 B 0 * (coeffD X.val 0)⁻¹ := by
  intro h21 B Xmat
  have hunit : IsUnit Xmat :=
    (isUnit_shortFormMatrix_iff (by omega : 0 < 1) (by omega : 1 < 2) _ _ _ _).mpr
      ⟨by norm_num, one_ne_zero⟩
  obtain ⟨X, hXval⟩ := hunit
  have hB : B ∈ nilpotentCommutator (twoJordanBlock 2 1 ℚ) := by
    refine (mem_nilpotentCommutator_twoJordanBlock_iff (by omega) (by omega) B).mpr ⟨?_, ?_, ?_⟩
    · rw [commute_twoJordanBlock_iff h21]
      exact shortFormMatrix_congr
        (fun k hk ↦ by simp [B, coeffA_shortFormMatrix _ _ _ _ hk])
        (fun k hk ↦ by simp [B, coeffB_shortFormMatrix h21 _ _ _ _ hk])
        (fun k hk ↦ by simp [B, coeffC_shortFormMatrix h21 _ _ _ _ hk])
        (fun k hk ↦ by simp [B, coeffD_shortFormMatrix _ _ _ _ hk])
    · simp [B, coeffA_shortFormMatrix _ _ _ _ (by omega : 0 < 2)]
    · simp [B, coeffD_shortFormMatrix _ _ _ _ (by omega : 0 < 1)]
  have hind : IsIndecomposablePair (twoJordanBlock 2 1 ℚ) B := by
    refine isIndecomposablePair_of_canonical_witness (by omega) (by omega : 1 < 2)
      (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) hB ?_ (fun i hi ↦ by omega)
      (fun i hi1 hi0 ↦ by omega)
    left
    simp [B, coeffB_shortFormMatrix h21 _ _ _ _ (by omega : 0 < 1)]
  have hX : X ∈ stabilizerSubgroup (twoJordanBlock 2 1 ℚ) := by
    apply mem_stabilizerSubgroup_of_commute
    rw [commute_twoJordanBlock_iff h21, hXval]
    exact shortFormMatrix_congr
      (fun k hk ↦ by simp [Xmat, coeffA_shortFormMatrix _ _ _ _ hk])
      (fun k hk ↦ by simp [Xmat, coeffB_shortFormMatrix h21 _ _ _ _ hk])
      (fun k hk ↦ by simp [Xmat, coeffC_shortFormMatrix h21 _ _ _ _ hk])
      (fun k hk ↦ by simp [Xmat, coeffD_shortFormMatrix _ _ _ _ hk])
  obtain ⟨_, _, _, _, hb_lead, hc_lead⟩ :=
    stabilizerSubgroup_conj_leading_coeffs (by omega : 0 < 1) (by omega : 1 < 2)
      (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) hB (fun i hi ↦ by omega)
      (fun i hi1 hi0 ↦ by omega) hX
  have hx0 : coeffA X.val 0 = 2 := by
    rw [hXval]; simp [Xmat, coeffA_shortFormMatrix _ _ _ _ (by omega : 0 < 2)]
  have hw0 : coeffD X.val 0 = 1 := by
    rw [hXval]; simp [Xmat, coeffD_shortFormMatrix _ _ _ _ (by omega : 0 < 1)]
  have hb0 : coeffB h21 B 0 = 1 := by
    simp [B, coeffB_shortFormMatrix h21 _ _ _ _ (by omega : 0 < 1)]
  have hc0 : coeffC h21 B 0 = 1 := by
    simp [B, coeffC_shortFormMatrix h21 _ _ _ _ (by omega : 0 < 1)]
  refine ⟨X, hXval, hB, hind, hX, ?_, ?_⟩
  · simpa only [Nat.sub_self] using by
      rw [hb_lead, hb0, hx0, hw0]
      norm_num
  · simpa only [Nat.sub_self] using by
      rw [hc_lead, hc0, hx0, hw0]
      norm_num

/-- Counterexample to right-aligning `a_{m-r}, ..., a_{m-1}` in the lower-left block of Case II's
reducing matrix `X` (`main.tex:439`): for `(m, n, r) = (3, 2, 1)` over `ℚ`, placing `a_2 = 1` at
`z_1` (leaving `z_0 = 0`) fails to reduce `a_2` to `0` under `X * B * X⁻¹`. -/
theorem transformMatrixCaseII_rightAligned_counterexample :
    let a : ℕ → ℚ := fun i ↦ if i = 2 then 1 else 0
    let b : ℕ → ℚ := fun i ↦ if i = 1 then 1 else 0
    let B : Matrix (Fin (3 + 2)) (Fin (3 + 2)) ℚ := shortFormMatrix 3 2 a b 0 0
    let Xmat : Matrix (Fin (3 + 2)) (Fin (3 + 2)) ℚ :=
      shortFormMatrix 3 2 (fun i ↦ if i = 0 then 1 else 0) 0
        (fun i ↦ if 1 ≤ i then a (1 + i) else 0)
        (fun i ↦ if i < 1 then b (1 + i) else 0)
    ∃ X : (Matrix (Fin (3 + 2)) (Fin (3 + 2)) ℚ)ˣ,
      X.val = Xmat ∧
      B ∈ nilpotentCommutator (twoJordanBlock 3 2 ℚ) ∧
      IsIndecomposablePair (twoJordanBlock 3 2 ℚ) B ∧
      X ∈ stabilizerSubgroup (twoJordanBlock 3 2 ℚ) ∧
      ¬ ∃ a' c' d' : ℕ → ℚ,
        X.val * B * X.inv = canonicalFormB' (m := 3) (n := 2) 1 a' c' d' := by
  intro a b B Xmat
  have h23 : 2 ≤ 3 := by omega
  have hunit : IsUnit Xmat :=
    (isUnit_shortFormMatrix_iff (by omega : 0 < 2) (by omega : 2 < 3) _ _ _ _).mpr
      ⟨one_ne_zero, by simp [b]⟩
  obtain ⟨X, hXval⟩ := hunit
  have hB : B ∈ nilpotentCommutator (twoJordanBlock 3 2 ℚ) := by
    refine (mem_nilpotentCommutator_twoJordanBlock_iff (by omega) (by omega) B).mpr ⟨?_, ?_, ?_⟩
    · rw [commute_twoJordanBlock_iff h23]
      exact shortFormMatrix_congr
        (fun k hk ↦ by simp [B, coeffA_shortFormMatrix _ _ _ _ hk])
        (fun k hk ↦ by simp [B, coeffB_shortFormMatrix h23 _ _ _ _ hk])
        (fun k hk ↦ by simp [B, coeffC_shortFormMatrix h23 _ _ _ _ hk])
        (fun k hk ↦ by simp [B, coeffD_shortFormMatrix _ _ _ _ hk])
    · simp [B, coeffA_shortFormMatrix _ _ _ _ (by omega : 0 < 3), a]
    · simp [B, coeffD_shortFormMatrix _ _ _ _ (by omega : 0 < 2)]
  have hind : IsIndecomposablePair (twoJordanBlock 3 2 ℚ) B := by
    refine isIndecomposablePair_of_canonical_witness (by omega) (by omega : 2 < 3)
      (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) hB ?_ ?_ ?_
    · left
      simp [B, b]
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp [B, b]
    · intro i hi1 hi1'
      have hi_eq : i = 1 := by omega
      subst hi_eq
      simp [B, a]
  have hX : X ∈ stabilizerSubgroup (twoJordanBlock 3 2 ℚ) := by
    apply mem_stabilizerSubgroup_of_commute
    rw [commute_twoJordanBlock_iff h23, hXval]
    exact shortFormMatrix_congr
      (fun k hk ↦ by simp [Xmat, coeffA_shortFormMatrix _ _ _ _ hk])
      (fun k hk ↦ by simp [Xmat, coeffB_shortFormMatrix h23 _ _ _ _ hk])
      (fun k hk ↦ by simp [Xmat, coeffC_shortFormMatrix h23 _ _ _ _ hk])
      (fun k hk ↦ by simp [Xmat, coeffD_shortFormMatrix _ _ _ _ hk])
  refine ⟨X, hXval, hB, hind, hX, ?_⟩
  rintro ⟨a', c', d', hcan⟩
  have hXB : X.val * B = canonicalFormB' (m := 3) (n := 2) 1 a' c' d' * X.val := by
    calc
      X.val * B = (X.val * B) * (X.inv * X.val) := by rw [X.inv_val, mul_one]
      _ = (X.val * B * X.inv) * X.val := by simp only [mul_assoc]
      _ = canonicalFormB' (m := 3) (n := 2) 1 a' c' d' * X.val := by rw [hcan]
  rw [hXval] at hXB
  dsimp only [B, Xmat] at hXB
  rw [canonicalFormB'_def] at hXB
  rw [shortFormMatrix_mul h23, shortFormMatrix_mul h23] at hXB
  have hA2 := congrArg (fun M ↦ coeffA M 2) hXB
  rw [coeffA_shortFormMatrix _ _ _ _ (by omega : 2 < 3),
    coeffA_shortFormMatrix _ _ _ _ (by omega : 2 < 3)] at hA2
  have hlhs :
      polyMul (fun i ↦ if i = 0 then (1 : ℚ) else 0) a 2 +
        polyShift (3 - 2) (polyMul (0 : ℕ → ℚ) (0 : ℕ → ℚ)) 2 = 1 := by
    simp [polyMul_def, Finset.sum_range_succ, polyShift_apply, a]
  have hrhs :
      polyMul (fun i ↦ if i = 0 then (0 : ℚ) else if i < 3 - 1 then a' i else 0)
          (fun i ↦ if i = 0 then 1 else 0) 2 +
        polyShift (3 - 2)
          (polyMul (fun i ↦ if i = 2 - 1 then (1 : ℚ) else 0)
            (fun i ↦ if 1 ≤ i then a (1 + i) else 0)) 2 = 0 := by
    simp [polyMul_def, Finset.sum_range_succ, polyShift_apply]
  rw [hlhs, hrhs] at hA2
  norm_num at hA2

end BoundaryCheck

end Papers.arxiv_2305_00176
