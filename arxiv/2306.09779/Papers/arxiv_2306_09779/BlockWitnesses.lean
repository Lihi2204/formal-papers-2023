module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huanyin Chen, Marjan Sheibani Abdolyousefi, "The sum of EP elements in a ring with involution",
arXiv:2306.09779 (v1), https://arxiv.org/abs/2306.09779. Original paper copyright (c) 2023
Huanyin Chen, Marjan Sheibani Abdolyousefi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
the original authors have not reviewed this adaptation (no endorsement implied). -/

public import PaperLib.RingTheory.CoreInverse.EP
public import Mathlib.Data.Matrix.Block
public import Mathlib.Basic.Complex.Basic

import Papers.arxiv_2306_09779.BlockMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Section 4 Counterexamples, Unamended Disproofs, and Positive Block Witnesses

This module provides compiling `ℂ` counterexamples, explicit universal refutations of the
unamended Section 4 claims, and non-degenerate positive witnesses for every Section 4 theorem in
`Papers.arxiv_2306_09779.BlockMatrix` (`main.tex`,
`arXiv:2306.09779v1`).

## Main declarations

- **Compiling `ℂ` counterexamples**:
  - `Papers.arxiv_2306_09779.errataCounterexampleOne_spec` (`1 × 1` blocks, `λ = -1`).
  - `Papers.arxiv_2306_09779.errataCounterexampleTwo_spec` (`2 × 2` blocks, `λ = 1`).
  - `Papers.arxiv_2306_09779.errataCounterexampleRect_spec` (`1 × 2` and `2 × 1` rectangular
    off-diagonal blocks).
- **Explicit universal refutations of the unamended statements**:
  - `Papers.arxiv_2306_09779.not_unamended_theorem_4_3`: falsity of the unamended block-matrix
    core-invertibility theorem over `ℂ`.
  - `Papers.arxiv_2306_09779.not_unamended_theorem_4_3_sq`: falsity even when `m = n` and `C * B`
    is also EP (and all of `A, D, B * C, C * B` are invertible).
  - `Papers.arxiv_2306_09779.not_unamended_theorem_4_3_isEP_CB`: falsity of the intermediate
    proof deduction `IsEP (C * B)` from the unamended hypotheses.
  - `Papers.arxiv_2306_09779.not_unamended_corollary_4_4` and
    `Papers.arxiv_2306_09779.not_unamended_corollary_4_4_sq`: falsity of the unamended
    invertible-product corollary in general and even for equal block sizes `m = n`.
  - `Papers.arxiv_2306_09779.theorem_4_3_mul_eq_zero_collapses`: proof that assuming
    `A * B = 0` (or `A * A^# * B = 0`) under the hypotheses of `Theorem 4.3` algebraically forces
    `A = 0` and `D = 0`.
- **Non-degenerate positive witnesses**:
  - `Papers.arxiv_2306_09779.witnessBlockLower_spec`,
    `Papers.arxiv_2306_09779.witnessScaledEP_spec`,
    `Papers.arxiv_2306_09779.witnessBlockEP_spec`,
    `Papers.arxiv_2306_09779.witnessBlockUnit_spec`, and
    `Papers.arxiv_2306_09779.witnessBlockMulZero_spec`: non-degenerate positive witnesses
    inhabiting every positive theorem and companion criterion in
    `Papers.arxiv_2306_09779.BlockMatrix`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.09779v1`), Section 4:

- `Theorem 4.3` (`main.tex:541`, proof `main.tex:599, 616–676`): refuted as stated by
  `Papers.arxiv_2306_09779.not_unamended_theorem_4_3`,
  `Papers.arxiv_2306_09779.not_unamended_theorem_4_3_sq`, and
  `Papers.arxiv_2306_09779.not_unamended_theorem_4_3_isEP_CB`; collapse under `A * B = 0` proved
  in `Papers.arxiv_2306_09779.theorem_4_3_mul_eq_zero_collapses`.
- `Corollary 4.4` (`main.tex:679–681`): refuted as stated by
  `Papers.arxiv_2306_09779.not_unamended_corollary_4_4` and
  `Papers.arxiv_2306_09779.not_unamended_corollary_4_4_sq`.

## Formalization Notes

See `README.md#formalization-notes` for details of the missing `IsEP (C * B)` /
`IsUnit (C * B)` and `(1, 2)` block `A * A^# * B` hypotheses in `Theorem 4.3` and
`Corollary 4.4`.
-/

public section

namespace Papers.arxiv_2306_09779

open StarRing Matrix

section WitnessHelpers

open scoped Matrix

private lemma not_isGroupInvertible_of_sq_eq_zero {R : Type*} [Ring R] {M : R}
    (hM : M ≠ 0) (hM2 : M * M = 0) : ¬ IsGroupInvertible M := by
  rintro ⟨X, hX⟩
  have h1 : M * X * M = M := by simpa only [pow_one] using hX.pow_mul_self
  have h2 : X * (M * M) = M := by
    calc X * (M * M) = (X * M) * M := (mul_assoc _ _ _).symm
      _ = (M * X) * M := by rw [hX.commute.eq]
      _ = M := h1
  rw [hM2, mul_zero] at h2
  exact hM h2.symm

private lemma not_isUnit_of_col_zero {K : Type*} [Field K]
    {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n K}
    (j0 : n) (hj : ∀ i : n, M i j0 = 0) : ¬ IsUnit M := by
  rintro ⟨u, hu⟩
  let v : n → K := fun j ↦ if j = j0 then 1 else 0
  have hv : M *ᵥ v = 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct, v, hj]
  have h1 : ((↑u⁻¹ : Matrix n n K) * M) *ᵥ v = v := by
    rw [← hu, Units.inv_mul, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero] at h1
  have h2 := congrFun h1 j0
  simp [v] at h2

private lemma not_isUnit_of_row_zero {K : Type*} [Field K]
    {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n K}
    (i0 : n) (hi : ∀ j : n, M i0 j = 0) : ¬ IsUnit M := by
  rintro ⟨u, hu⟩
  have h1 : (M * (↑u⁻¹ : Matrix n n K)) i0 i0 = (1 : Matrix n n K) i0 i0 := by
    rw [← hu, Units.mul_inv]
  simp [Matrix.mul_apply, hi] at h1

private lemma isUnit_of_finOne {K : Type*} [Field K] {x : K} (hx : x ≠ 0) :
    IsUnit (Matrix.of fun _ _ : Fin 1 ↦ x) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
  exact hx.isUnit

private lemma isCoreInvertible_half_witness {m : Type*} [Fintype m] [DecidableEq m]
    {X Z E Y : Matrix m m ℂ}
    (hXZ : X * Z = (2 : ℂ) • E) (hEsa : star E = E)
    (hXX : X * X = (2 : ℂ) • Y) (hZY : Z * Y = X) (hEZ : E * Z = Z) :
    IsCoreInvertible X := by
  have hhalf : (2 : ℂ)⁻¹ * (2 : ℂ) = 1 := by norm_num
  have hprod : X * ((2 : ℂ)⁻¹ • Z) = E := by
    rw [Matrix.mul_smul, hXZ, smul_smul, hhalf, one_smul]
  refine ⟨(2 : ℂ)⁻¹ • Z, isCoreInverseOf_iff_three_eqs.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [hprod, hEsa]
  · rw [sq, Matrix.smul_mul, hXX, Matrix.mul_smul, smul_smul, hhalf, one_smul, hZY]
  · rw [sq, ← Matrix.mul_assoc, hprod, Matrix.mul_smul, hEZ]

end WitnessHelpers

section Counterexamples

open scoped Matrix

/-- First `ℂ` counterexample (`1 × 1` blocks, `λ = -1`): `A = [[I]]`, `B = [[1]]`, `C = [[1]]`,
`D = [[-I]]`. All of `A, D, B * C, C * B` are units (hence EP with zero spectral idempotents),
`A * B = (-1) • (B * D)` and `D * C = (-1) • (C * A)`, yet `fromBlocks A B C D ≠ 0` has square `0`,
so it is neither group invertible nor core invertible. -/
theorem errataCounterexampleOne_spec :
    let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ Complex.I
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let C : Matrix (Fin 1) (Fin 1) ℂ := 1
    let D : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ -Complex.I
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := fromBlocks A B C D
    IsEP A ∧ IsEP D ∧ IsUnit (B * C) ∧ IsUnit (C * B) ∧ IsEP (B * C) ∧ IsEP (C * B) ∧
      drazinSpectralIdempotent (B * C) * A = 0 ∧
      C * drazinSpectralIdempotent (B * C) = 0 ∧
      drazinSpectralIdempotent (C * B) * D = 0 ∧
      B * drazinSpectralIdempotent (C * B) = 0 ∧
      (-1 : ℂ) ≠ 0 ∧ A * B = (-1 : ℂ) • (B * D) ∧ D * C = (-1 : ℂ) • (C * A) ∧
      ¬ IsGroupInvertible M ∧ ¬ IsCoreInvertible M := by
  intro A B C D M
  have hAu : IsUnit A := isUnit_of_finOne Complex.I_ne_zero
  have hDu : IsUnit D := isUnit_of_finOne (neg_ne_zero.mpr Complex.I_ne_zero)
  have h1u : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℂ) := isUnit_one
  have hpi : drazinSpectralIdempotent (1 : Matrix (Fin 1) (Fin 1) ℂ) = 0 :=
    drazinSpectralIdempotent_eq_zero_iff_isUnit.mpr h1u
  have hAB : A * B = (-1 : ℂ) • (B * D) := by
    ext i j; simp [A, B, D]
  have hDC : D * C = (-1 : ℂ) • (C * A) := by
    ext i j; simp [A, C, D]
  have hM_ne : M ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 (Sum.inl 0)) (Sum.inr 0)
    simp [M, B] at h01
  have hM2 : M * M = 0 := by
    dsimp only [M]
    rw [fromBlocks_multiply]
    have hAA1 : A * A + B * C = 0 := by
      ext i j; fin_cases i; fin_cases j; simp [A, B, C, Matrix.mul_apply, Complex.I_mul_I]
    have hAD : A * B + B * D = 0 := by
      ext i j; simp [A, B, D]
    have hCA : C * A + D * C = 0 := by
      ext i j; simp [A, C, D]
    have hDD1 : C * B + D * D = 0 := by
      ext i j; fin_cases i; fin_cases j; simp [B, C, D, Matrix.mul_apply, Complex.I_mul_I]
    rw [hAA1, hAD, hCA, hDD1, fromBlocks_zero]
  have hnot_gp : ¬ IsGroupInvertible M := not_isGroupInvertible_of_sq_eq_zero hM_ne hM2
  refine ⟨hAu.isEP, hDu.isEP, by simpa only [B, C, Matrix.mul_one] using h1u,
    by simpa only [B, C, Matrix.mul_one] using h1u,
    by simpa only [B, C, Matrix.mul_one] using h1u.isEP,
    by simpa only [B, C, Matrix.mul_one] using h1u.isEP, ?_, ?_, ?_, ?_,
    by norm_num, hAB, hDC, hnot_gp, fun hc ↦ hnot_gp hc.isGroupInvertible⟩ <;>
    simp [B, C, hpi]

/-- Second `ℂ` counterexample (`2 × 2` blocks, `λ = 1`): `A = I₂`, `D = I₂`,
`B = [[1, 1], [0, 1]]`, `C = I₂`. All of `A, D, B * C, C * B` are units (hence EP),
`A * B = 1 • (B * D)`, `D * C = 1 • (C * A)`, yet `M` has Drazin index `2` and is not core
invertible. -/
theorem errataCounterexampleTwo_spec :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0
    let C : Matrix (Fin 2) (Fin 2) ℂ := 1
    let D : Matrix (Fin 2) (Fin 2) ℂ := 1
    let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks A B C D
    IsEP A ∧ IsEP D ∧ IsUnit (B * C) ∧ IsUnit (C * B) ∧ IsEP (B * C) ∧ IsEP (C * B) ∧
      drazinSpectralIdempotent (B * C) * A = 0 ∧
      C * drazinSpectralIdempotent (B * C) = 0 ∧
      drazinSpectralIdempotent (C * B) * D = 0 ∧
      B * drazinSpectralIdempotent (C * B) = 0 ∧
      (1 : ℂ) ≠ 0 ∧ A * B = (1 : ℂ) • (B * D) ∧ D * C = (1 : ℂ) • (C * A) ∧
      ¬ IsGroupInvertible M ∧ ¬ IsCoreInvertible M := by
  intro A B C D M
  have hB_inv : Matrix.of (fun i j : Fin 2 ↦
      if i = j then (1 : ℂ) else if i = 0 ∧ j = 1 then -1 else 0) * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  have hB_inv' : B * Matrix.of (fun i j : Fin 2 ↦
      if i = j then (1 : ℂ) else if i = 0 ∧ j = 1 then -1 else 0) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  have hBu : IsUnit B := ⟨⟨B, _, hB_inv', hB_inv⟩, rfl⟩
  have hpiB : drazinSpectralIdempotent B = 0 :=
    drazinSpectralIdempotent_eq_zero_iff_isUnit.mpr hBu
  have hnot_gp : ¬ IsGroupInvertible M := by
    rintro ⟨X, hX⟩
    let v : Fin 2 ⊕ Fin 2 → ℂ :=
      Sum.elim (fun i ↦ if i = 0 then -1 else -2) (fun j ↦ if j = 0 then 0 else 2)
    have hMv_ne : M *ᵥ v ≠ 0 := by
      intro h0
      have hinl0 := congrFun h0 (Sum.inl 0)
      simp only [M, v, fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply, Pi.zero_apply] at hinl0
      norm_num [A, B, Matrix.mulVec, dotProduct] at hinl0
    have hM2v : (M * M) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec]
      ext (i | i) <;> fin_cases i <;>
        simp [M, v, A, B, C, D, Matrix.mulVec, dotProduct] <;> ring
    have h1 : M * X * M = M := by simpa only [pow_one] using hX.pow_mul_self
    have h2 : M *ᵥ v = (X * (M * M)) *ᵥ v := by
      rw [← Matrix.mul_assoc, ← hX.commute.eq, h1]
    rw [← Matrix.mulVec_mulVec, hM2v, Matrix.mulVec_zero] at h2
    exact hMv_ne h2
  refine ⟨isEP_one, isEP_one, by simpa only [C, Matrix.mul_one] using hBu,
    by simpa only [C, Matrix.one_mul] using hBu,
    by simpa only [C, Matrix.mul_one] using hBu.isEP,
    by simpa only [C, Matrix.one_mul] using hBu.isEP, ?_, ?_, ?_, ?_,
    one_ne_zero, by simp [A, D], by simp [A, D], hnot_gp,
    fun hc ↦ hnot_gp hc.isGroupInvertible⟩ <;>
    simp [C, hpiB]

/-- Rectangular `ℂ` counterexamples (`m = 1, n = 2`):
1. With `A = 0₁`, `D = 0₂`, `B = [[1, 0]]`, `C = [[1], [1]]`, `l = 1`, all hypotheses of the
   unamended block-matrix theorem hold (`A, D, B * C` are EP, all four spectral-idempotent
   vanishing conditions hold, `AB = BD`, `DC = CA`), yet `¬ IsEP (C * B)`.
2. With `B' = [[1, 0]]`, `C' = [[1], [0]]`, `B' * C'` is a unit yet `¬ IsUnit (C' * B')`; taking
   `A' = [[-I]]`, `D' = diag(I, 0)`, `l = -1` further gives `IsEP A'`, `IsEP D'`,
   `IsUnit (B' * C')`, `A' * B' = (-1) • (B' * D')`, `D' * C' = (-1) • (C' * A')`, yet
   `¬ IsCoreInvertible (fromBlocks A' B' C' D')`. -/
theorem errataCounterexampleRect_spec :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 0
    let B : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let C : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let D : Matrix (Fin 2) (Fin 2) ℂ := 0
    let B' : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let C' : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let A' : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ -Complex.I
    let D' : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then Complex.I else 0
    (IsEP A ∧ IsEP D ∧ IsEP (B * C) ∧
      drazinSpectralIdempotent (B * C) * A = 0 ∧
      C * drazinSpectralIdempotent (B * C) = 0 ∧
      drazinSpectralIdempotent (C * B) * D = 0 ∧
      B * drazinSpectralIdempotent (C * B) = 0 ∧
      A * B = (1 : ℂ) • (B * D) ∧ D * C = (1 : ℂ) • (C * A) ∧
      ¬ IsEP (C * B)) ∧
    (IsUnit (B' * C') ∧ ¬ IsUnit (C' * B') ∧
      IsEP A' ∧ IsEP D' ∧
      A' * B' = (-1 : ℂ) • (B' * D') ∧ D' * C' = (-1 : ℂ) • (C' * A') ∧
      ¬ IsCoreInvertible (fromBlocks A' B' C' D')) := by
  intro A B C D B' C' A' D'
  have hBC_one : B * C = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [B, C, Matrix.mul_apply]
  have hCB_idem : IsIdempotentElem (C * B) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, C, Matrix.mul_apply]
  have hCB_not_ep : ¬ IsEP (C * B) := by
    intro hep
    have hsa := hep.isStarProjection_mul_drazinInverse.isSelfAdjoint.star_eq
    rw [hCB_idem.drazinInverse_eq_self, hCB_idem.eq] at hsa
    have h01 := congrFun (congrFun hsa 0) 1
    simp [B, C, Matrix.mul_apply] at h01
  have hBC'_one : B' * C' = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [B', C', Matrix.mul_apply]
  have hCB'_not_unit : ¬ IsUnit (C' * B') :=
    not_isUnit_of_col_zero 1 (fun i ↦ by fin_cases i <;> simp [B', C', Matrix.mul_apply])
  have hD'_dr : IsDrazinInverseOf D' (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then -Complex.I else 0) 1 := by
    rw [isDrazinInverseOf_iff, pow_one]
    refine ⟨?_, ?_, ?_⟩ <;> [rw [Commute, SemiconjBy]; skip; skip] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [D', Matrix.mul_apply, Complex.I_mul_I]
  have hD'_ep : IsEP D' := by
    rw [isEP_iff_isGroupInvertible_and_isSelfAdjoint]
    refine ⟨⟨_, hD'_dr⟩, ?_⟩
    rw [← hD'_dr.eq_drazinInverse, isSelfAdjoint_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D', Matrix.mul_apply, Complex.I_mul_I]
  have hM'_ne : fromBlocks A' B' C' D' ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 (Sum.inl 0)) (Sum.inr 0)
    simp [B'] at h01
  have hM'_sq : fromBlocks A' B' C' D' * fromBlocks A' B' C' D' = 0 := by
    rw [fromBlocks_multiply]
    have h11 : A' * A' + B' * C' = 0 := by
      ext i j; fin_cases i; fin_cases j; simp [A', B', C', Matrix.mul_apply, Complex.I_mul_I]
    have h12 : A' * B' + B' * D' = 0 := by
      ext i j; fin_cases j <;> simp [A', B', D', Matrix.mul_apply]
    have h21 : C' * A' + D' * C' = 0 := by
      ext i j; fin_cases i <;> simp [A', C', D', Matrix.mul_apply]
    have h22 : C' * B' + D' * D' = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B', C', D', Matrix.mul_apply, Complex.I_mul_I]
    rw [h11, h12, h21, h22, fromBlocks_zero]
  have hM'_not_core : ¬ IsCoreInvertible (fromBlocks A' B' C' D') :=
    fun hc ↦ not_isGroupInvertible_of_sq_eq_zero hM'_ne hM'_sq hc.isGroupInvertible
  refine ⟨⟨isEP_zero, isEP_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCB_not_ep⟩,
    ⟨?_, hCB'_not_unit, (isUnit_of_finOne (neg_ne_zero.mpr Complex.I_ne_zero)).isEP,
      hD'_ep, ?_, ?_, hM'_not_core⟩⟩
  · rw [hBC_one]; exact isEP_one
  · simp [A]
  · rw [hBC_one, drazinSpectralIdempotent_eq_zero_iff_isUnit.mpr isUnit_one, Matrix.mul_zero]
  · simp [D]
  · rw [drazinSpectralIdempotent_def, hCB_idem.drazinInverse_eq_self, hCB_idem.eq,
      Matrix.mul_sub, Matrix.mul_one]
    ext i j; fin_cases j <;> simp [B, C, Matrix.mul_apply]
  · simp [A, B, D]
  · simp [A, C, D]
  · rw [hBC'_one]; exact isUnit_one
  · ext i j; fin_cases j <;> simp [A', B', D', Matrix.mul_apply]
  · ext i j; fin_cases i <;> simp [A', C', D', Matrix.mul_apply]

/-- For complex block matrices `fromBlocks A B C D`, assuming `A`, `D`, and `B * C` are EP,
`l ≠ 0`, `A * B = l • (B * D)`, `D * C = l • (C * A)`, and the four spectral-idempotent vanishing
conditions `drazinSpectralIdempotent (B * C) * A = 0`, `C * drazinSpectralIdempotent (B * C) = 0`,
`drazinSpectralIdempotent (C * B) * D = 0`, and `B * drazinSpectralIdempotent (C * B) = 0` does not
imply `IsCoreInvertible (fromBlocks A B C D)`. -/
theorem not_unamended_theorem_4_3 :
    ¬ (∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
        (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ) (l : ℂ),
        IsEP A → IsEP D → IsEP (B * C) →
        drazinSpectralIdempotent (B * C) * A = 0 →
        C * drazinSpectralIdempotent (B * C) = 0 →
        drazinSpectralIdempotent (C * B) * D = 0 →
        B * drazinSpectralIdempotent (C * B) = 0 →
        l ≠ 0 → A * B = l • (B * D) → D * C = l • (C * A) →
        IsCoreInvertible (fromBlocks A B C D)) := by
  intro h
  obtain ⟨hA, hD, _, _, hBC_ep, _, hBCA, hCBC, hCBD, hBCB, hl, hAB, hDC, _, hnot_core⟩ :=
    errataCounterexampleOne_spec
  exact hnot_core (h _ _ _ _ (-1 : ℂ) hA hD hBC_ep hBCA hCBC hCBD hBCB hl hAB hDC)

/-- Even for equal square complex block dimensions and with `IsEP (C * B)` additionally assumed
(with `A`, `D`, `B * C`, and `C * B` EP), the four spectral-idempotent vanishing conditions
`drazinSpectralIdempotent (B * C) * A = 0`, `C * drazinSpectralIdempotent (B * C) = 0`,
`drazinSpectralIdempotent (C * B) * D = 0`, and `B * drazinSpectralIdempotent (C * B) = 0`,
together with `l ≠ 0`, `A * B = l • (B * D)`, and `D * C = l • (C * A)`, do not imply
`IsCoreInvertible (fromBlocks A B C D)`. -/
theorem not_unamended_theorem_4_3_sq :
    ¬ (∀ {n : Type} [Fintype n] [DecidableEq n]
        (A B C D : Matrix n n ℂ) (l : ℂ),
        IsEP A → IsEP D → IsEP (B * C) → IsEP (C * B) →
        drazinSpectralIdempotent (B * C) * A = 0 →
        C * drazinSpectralIdempotent (B * C) = 0 →
        drazinSpectralIdempotent (C * B) * D = 0 →
        B * drazinSpectralIdempotent (C * B) = 0 →
        l ≠ 0 → A * B = l • (B * D) → D * C = l • (C * A) →
        IsCoreInvertible (fromBlocks A B C D)) := by
  intro h
  obtain ⟨hA, hD, _, _, hBC_ep, hCB_ep, hBCA, hCBC, hCBD, hBCB, hl, hAB, hDC, _, hnot_core⟩ :=
    errataCounterexampleTwo_spec
  exact hnot_core (h _ _ _ _ (1 : ℂ) hA hD hBC_ep hCB_ep hBCA hCBC hCBD hBCB hl hAB hDC)

/-- For complex block matrices `A`, `B`, `C`, `D` of arbitrary block dimensions, assuming `A`, `D`,
and `B * C` are EP together with `l ≠ 0`, `A * B = l • (B * D)`, `D * C = l • (C * A)`, and the
four spectral-idempotent vanishing conditions `drazinSpectralIdempotent (B * C) * A = 0`,
`C * drazinSpectralIdempotent (B * C) = 0`, `drazinSpectralIdempotent (C * B) * D = 0`, and
`B * drazinSpectralIdempotent (C * B) = 0` does not imply `IsEP (C * B)`. -/
theorem not_unamended_theorem_4_3_isEP_CB :
    ¬ (∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
        (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ) (l : ℂ),
        IsEP A → IsEP D → IsEP (B * C) →
        drazinSpectralIdempotent (B * C) * A = 0 →
        C * drazinSpectralIdempotent (B * C) = 0 →
        drazinSpectralIdempotent (C * B) * D = 0 →
        B * drazinSpectralIdempotent (C * B) = 0 →
        l ≠ 0 → A * B = l • (B * D) → D * C = l • (C * A) →
        IsEP (C * B)) := by
  intro h
  obtain ⟨⟨hA, hD, hBC_ep, hBCA, hCBC, hCBD, hBCB, hAB, hDC, hnot_ep⟩, _⟩ :=
    errataCounterexampleRect_spec
  exact hnot_ep (h _ _ _ _ (1 : ℂ) hA hD hBC_ep hBCA hCBC hCBD hBCB one_ne_zero hAB hDC)

/-- For complex block matrices `fromBlocks A B C D` of arbitrary block dimensions, assuming `A` and
`D` are EP, `IsUnit (B * C)`, `l ≠ 0`, `A * B = l • (B * D)`, and `D * C = l • (C * A)` does not
imply `IsCoreInvertible (fromBlocks A B C D)`. -/
theorem not_unamended_corollary_4_4 :
    ¬ (∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
        (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ) (l : ℂ),
        IsEP A → IsEP D → IsUnit (B * C) →
        l ≠ 0 → A * B = l • (B * D) → D * C = l • (C * A) →
        IsCoreInvertible (fromBlocks A B C D)) := by
  intro h
  obtain ⟨_, ⟨hBCu, _, hA, hD, hAB, hDC, hnot_core⟩⟩ := errataCounterexampleRect_spec
  exact hnot_core (h _ _ _ _ (-1 : ℂ) hA hD hBCu (by norm_num) hAB hDC)

/-- Even for equal square complex block dimensions, assuming `A` and `D` are EP,
`IsUnit (B * C)`, `l ≠ 0`, `A * B = l • (B * D)`, and `D * C = l • (C * A)` does not imply
`IsCoreInvertible (fromBlocks A B C D)`. -/
theorem not_unamended_corollary_4_4_sq :
    ¬ (∀ {n : Type} [Fintype n] [DecidableEq n]
        (A B C D : Matrix n n ℂ) (l : ℂ),
        IsEP A → IsEP D → IsUnit (B * C) →
        l ≠ 0 → A * B = l • (B * D) → D * C = l • (C * A) →
        IsCoreInvertible (fromBlocks A B C D)) := by
  intro h
  obtain ⟨hA, hD, hBCu, _, _, _, _, _, _, _, hl, hAB, hDC, _, hnot_core⟩ :=
    errataCounterexampleOne_spec
  exact hnot_core (h _ _ _ _ (-1 : ℂ) hA hD hBCu hl hAB hDC)

/-- Under the hypotheses of `Theorem 4.3` over any field `K`, assuming `A * B = 0` (equivalently
`A * A^# * B = 0` since `A` is EP) algebraically forces `A = 0` and `D = 0`, collapsing
`fromBlocks A B C D` to `fromBlocks 0 B C 0`. Thus the omitted `(1, 2)` block `A * A^# * B` in
`main.tex:628–633` cannot be vanished to recover the `Lemma 4.1` reduction without forcing both
diagonal blocks to vanish. -/
theorem theorem_4_3_mul_eq_zero_collapses {K : Type*} [Field K] [StarRing K]
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K} {l : K}
    (hA : IsEP A)
    (hBCA : drazinSpectralIdempotent (B * C) * A = 0)
    (hCBD : drazinSpectralIdempotent (C * B) * D = 0)
    (hl : l ≠ 0) (hAB : A * B = l • (B * D))
    (hAB_zero : A * B = 0) :
    A = 0 ∧ D = 0 := by
  have hA_eq : B * C * drazinInverse (B * C) * A = A := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, sub_eq_zero] at hBCA
    exact hBCA.symm
  have hA_sq : A * A = 0 := by
    calc A * A = A * (B * C * drazinInverse (B * C) * A) := by
          conv_lhs => rhs; rw [← hA_eq]
      _ = (A * B) * (C * drazinInverse (B * C) * A) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hAB_zero, Matrix.zero_mul]
  have hA_zero : A = 0 := by
    have h1 : A * drazinInverse A * A = A := by
      simpa only [pow_one] using hA.isDrazinInverseOf_drazinInverse.pow_mul_self
    calc A = A * drazinInverse A * A := h1.symm
      _ = drazinInverse A * A * A := by rw [(commute_drazinInverse A).eq]
      _ = drazinInverse A * (A * A) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hA_sq, Matrix.mul_zero]
  have hBD_zero : B * D = 0 := by
    calc B * D = (l⁻¹ * l) • (B * D) := by rw [inv_mul_cancel₀ hl, one_smul]
      _ = l⁻¹ • (l • (B * D)) := mul_smul _ _ _
      _ = l⁻¹ • (A * B) := by rw [← hAB]
      _ = 0 := by rw [hAB_zero, smul_zero]
  have hD_eq : C * B * drazinInverse (C * B) * D = D := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, sub_eq_zero] at hCBD
    exact hCBD.symm
  have hD_zero : D = 0 := by
    calc D = C * B * drazinInverse (C * B) * D := hD_eq.symm
      _ = drazinInverse (C * B) * (C * B) * D := by rw [(commute_drazinInverse (C * B)).eq]
      _ = drazinInverse (C * B) * C * (B * D) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hBD_zero, Matrix.mul_zero]
  exact ⟨hA_zero, hD_zero⟩

end Counterexamples

section PositiveWitnesses

open scoped Matrix

/-- Non-degenerate witness for `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_lower` over
`ℂ`: `A` is singular and non-EP, `D` is singular, `C ≠ 0`, `D^π * C = 0`, and
`fromBlocks A 0 C D` is core invertible. -/
theorem witnessBlockLower_spec :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let D : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    IsCoreInvertible A ∧ ¬ IsEP A ∧ ¬ IsUnit A ∧
      IsCoreInvertible D ∧ ¬ IsUnit D ∧ C ≠ 0 ∧
      drazinSpectralIdempotent D * C = 0 ∧
      IsCoreInvertible (fromBlocks A 0 C D) := by
  intro A C D
  have hA_idem : IsIdempotentElem A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hD_proj : IsStarProjection D := by
    refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply]
  have hAc : IsCoreInverseOf A D := by
    rw [isCoreInverseOf_iff_three_eqs]
    refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [A, D, sq, Matrix.mul_apply]
  have hA_not_ep : ¬ IsEP A := by
    intro hep
    have h01 := congrFun (congrFun (hep.coreInverse_eq_drazinInverse) 0) 1
    rw [← hAc.eq_coreInverse, hA_idem.drazinInverse_eq_self] at h01
    simp [A, D] at h01
  have hA_not_unit : ¬ IsUnit A :=
    not_isUnit_of_row_zero 1 (fun j ↦ by simp [A])
  have hD_not_unit : ¬ IsUnit D :=
    not_isUnit_of_col_zero 1 (fun i ↦ by fin_cases i <;> simp [D])
  have hC_ne : C ≠ 0 := by
    intro h0; have := congrFun (congrFun h0 0) 0; simp [C] at this
  have hDC : drazinSpectralIdempotent D * C = 0 := by
    rw [drazinSpectralIdempotent_def, hD_proj.isIdempotentElem.drazinInverse_eq_self,
      hD_proj.isIdempotentElem.eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, D, Matrix.mul_apply]
  exact ⟨hAc.isCoreInvertible, hA_not_ep, hA_not_unit, hD_proj.isEP.isCoreInvertible,
    hD_not_unit, hC_ne, hDC,
    isCoreInvertible_fromBlocks_lower hAc.isCoreInvertible hD_proj.isEP.isCoreInvertible hDC⟩

/-- Non-degenerate witness for
`Papers.arxiv_2306_09779.isCoreInvertible_add_of_mul_eq_smul_swap` over `ℂ`: singular `3 × 3`
EP matrices `A, B` with `A * B = (-1) • (B * A) ≠ 0` and singular core-invertible sum `A + B`. -/
theorem witnessScaledEP_spec :
    let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
    let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
    IsEP A ∧ IsEP B ∧ ¬ IsUnit A ∧ ¬ IsUnit B ∧
      A * B = (-1 : ℂ) • (B * A) ∧ A * B ≠ 0 ∧
      IsCoreInvertible (A + B) ∧ ¬ IsUnit (A + B) := by
  intro A B
  have hA_dr : IsDrazinInverseOf A A 1 := by
    rw [isDrazinInverseOf_iff, pow_one]
    refine ⟨Commute.refl A, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hB_dr : IsDrazinInverseOf B B 1 := by
    rw [isDrazinInverseOf_iff, pow_one]
    refine ⟨Commute.refl B, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_three]
  have hA_ep : IsEP A := by
    rw [isEP_iff_isGroupInvertible_and_isSelfAdjoint]
    refine ⟨⟨_, hA_dr⟩, ?_⟩
    rw [← hA_dr.eq_drazinInverse, isSelfAdjoint_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hB_ep : IsEP B := by
    rw [isEP_iff_isGroupInvertible_and_isSelfAdjoint]
    refine ⟨⟨_, hB_dr⟩, ?_⟩
    rw [← hB_dr.eq_drazinInverse, isSelfAdjoint_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  have hAB : A * B = (-1 : ℂ) • (B * A) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
  have hAB_ne : A * B ≠ 0 := by
    intro h0; have := congrFun (congrFun h0 0) 1
    simp [A, B, Matrix.mul_apply] at this
  have hsum_core : IsCoreInvertible (A * drazinInverse A * B + B * drazinInverse B * A) := by
    have hmid : A * drazinInverse A * B + B * drazinInverse B * A = A + B := by
      rw [← hA_dr.eq_drazinInverse, ← hB_dr.eq_drazinInverse]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
    let E : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0
    have hE_sa : star E = E := by ext i j; fin_cases i <;> fin_cases j <;> simp [E]
    have hS2 : (A + B) * (A + B) = (2 : ℂ) • E := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B, E, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    have hES : E * (A + B) = A + B := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, E, Matrix.mul_apply]
    have hSE : (A + B) * E = A + B := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, E, Matrix.mul_apply]
    rw [hmid]
    exact isCoreInvertible_half_witness hS2 hE_sa hS2 hSE hES
  exact ⟨hA_ep, hB_ep,
    not_isUnit_of_col_zero 2 (fun i ↦ by fin_cases i <;> simp [A]),
    not_isUnit_of_col_zero 2 (fun i ↦ by fin_cases i <;> simp [B]),
    hAB, hAB_ne,
    isCoreInvertible_add_of_mul_eq_smul_swap hA_ep hB_ep (by norm_num) hAB hsum_core,
    not_isUnit_of_col_zero 2 (fun i ↦ by fin_cases i <;> simp [A, B])⟩

/-- Non-degenerate singular non-Hermitian witness for repaired
`Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep`: `4 × 4` singular non-Hermitian EP
matrices `A, D`, singular rank-3 EP products `B * C, C * B`, nonzero spectral idempotent
`(B * C)^π ≠ 0`, nonzero off-diagonal coupling `A * A^# * B ≠ 0`, `D * D^# * C ≠ 0` strictly
distinct from `B, C`, `λ = -1`, and singular core-invertible `fromBlocks A B C D`. -/
theorem witnessBlockEP_spec :
    let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
      if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) then 1 else 0
    let D : Matrix (Fin 4) (Fin 4) ℂ := -A
    let B : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0
    let C : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0
    IsEP A ∧ IsEP D ∧ IsEP (B * C) ∧ IsEP (C * B) ∧
      ¬ IsUnit A ∧ ¬ IsUnit D ∧ ¬ IsUnit (B * C) ∧ ¬ IsUnit (C * B) ∧
      drazinSpectralIdempotent (B * C) ≠ 0 ∧
      A * drazinInverse A * B ≠ 0 ∧ D * drazinInverse D * C ≠ 0 ∧
      A * drazinInverse A * B ≠ B ∧ D * drazinInverse D * C ≠ C ∧
      IsCoreInvertible (fromBlocks A B C D) ∧ ¬ IsUnit (fromBlocks A B C D) := by
  intro A D B C
  let AInv : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else if i = 0 ∧ j = 1 then -1 else 0
  let DInv : Matrix (Fin 4) (Fin 4) ℂ := -AInv
  let E2 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0
  have hA_dr : IsDrazinInverseOf A AInv 1 := by
    rw [isDrazinInverseOf_iff, pow_one]
    refine ⟨?_, ?_, ?_⟩ <;> [rw [Commute, SemiconjBy]; skip; skip] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [A, AInv, Matrix.mul_apply, Fin.sum_univ_four]
  have hD_dr : IsDrazinInverseOf D DInv 1 := by
    rw [isDrazinInverseOf_iff, pow_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [Commute, SemiconjBy]
      simp only [D, DInv, neg_mul, mul_neg, neg_neg, hA_dr.commute.eq]
    · simp only [D, DInv, neg_mul, mul_neg, neg_neg]
      exact congrArg Neg.neg hA_dr.mul_self
    · simp only [D, DInv, neg_mul, mul_neg, neg_neg]
      exact congrArg Neg.neg (by simpa only [pow_one] using hA_dr.pow_mul_self)
  have hAE2 : A * AInv = E2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, AInv, E2, Matrix.mul_apply, Fin.sum_univ_four]
  have hA_ep : IsEP A := by
    rw [isEP_iff_isGroupInvertible_and_isSelfAdjoint]
    refine ⟨⟨_, hA_dr⟩, ?_⟩
    rw [← hA_dr.eq_drazinInverse, hAE2, isSelfAdjoint_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E2]
  have hD_ep : IsEP D := by
    rw [isEP_iff_isGroupInvertible_and_isSelfAdjoint]
    refine ⟨⟨_, hD_dr⟩, ?_⟩
    rw [← hD_dr.eq_drazinInverse]
    simp only [D, DInv, neg_mul_neg, hAE2, isSelfAdjoint_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E2]
  have hBC_proj : IsStarProjection (B * C) := by
    refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [B, C, Matrix.mul_apply, Fin.sum_univ_four]
  have hCB_eq : C * B = B * C := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, C, Matrix.mul_apply]
  have hpiBC : drazinSpectralIdempotent (B * C) =
      Matrix.of fun i j : Fin 4 ↦ if i = 3 ∧ j = 3 then 1 else 0 := by
    rw [drazinSpectralIdempotent_def, hBC_proj.isIdempotentElem.drazinInverse_eq_self,
      hBC_proj.isIdempotentElem.eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, C, Matrix.mul_apply]
  have hBCA : drazinSpectralIdempotent (B * C) * A = 0 := by
    rw [hpiBC]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_four]
  have hCBC : C * drazinSpectralIdempotent (B * C) = 0 := by
    rw [hpiBC]; ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply]
  have hCBD : drazinSpectralIdempotent (C * B) * D = 0 := by
    rw [hCB_eq]; dsimp only [D]; rw [Matrix.mul_neg, hBCA, neg_zero]
  have hBCB : B * drazinSpectralIdempotent (C * B) = 0 := by
    rw [hCB_eq, hpiBC]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  have hB_comm_A : B * A = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_four]
  have hA_comm_B : A * B = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
  have hAB : A * B = (-1 : ℂ) • (B * D) := by
    simp only [D, Matrix.mul_neg, hA_comm_B, hB_comm_A, neg_smul, one_smul, neg_neg]
  have hDC : D * C = (-1 : ℂ) • (C * A) := by
    have hCA : C * A = A := hB_comm_A
    have hAC : A * C = A := hA_comm_B
    simp only [D, Matrix.neg_mul, hAC, hCA, neg_smul, one_smul]
  have hAAB_eq : A * drazinInverse A * B = E2 := by
    rw [← hA_dr.eq_drazinInverse, hAE2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E2, B, Matrix.mul_apply]
  have hDDC_eq : D * drazinInverse D * C = E2 := by
    rw [← hD_dr.eq_drazinInverse]
    simp only [D, DInv, neg_mul_neg, hAE2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E2, C, Matrix.mul_apply]
  have hcore_sum : IsCoreInvertible (fromBlocks A E2 E2 D) := by
    have hE2_sa : star E2 = E2 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E2]
    have hE2_sq : E2 * E2 = E2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E2, Matrix.mul_apply]
    have hE2_A : E2 * A = A := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, E2, Matrix.mul_apply, Fin.sum_univ_four]
    have hA_E2 : A * E2 = A := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, E2, Matrix.mul_apply]
    have hE2_AInv : E2 * AInv = AInv := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [AInv, E2, Matrix.mul_apply, Fin.sum_univ_four]
    have hA_add_AInv : A + AInv = (2 : ℂ) • E2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, AInv, E2] <;> norm_num
    have hAA_add_E2 : A * A + E2 * E2 = (2 : ℂ) • A := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, E2, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    let X : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ := fromBlocks A E2 E2 D
    let Z : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ := fromBlocks E2 AInv AInv (-E2)
    have hXZ : X * Z = (2 : ℂ) • fromBlocks E2 0 0 E2 := by
      dsimp only [X, Z, D]
      rw [fromBlocks_multiply, fromBlocks_smul]
      have h11 : A * E2 + E2 * AInv = (2 : ℂ) • E2 := by rw [hA_E2, hE2_AInv, hA_add_AInv]
      have h12 : A * AInv + E2 * -E2 = 0 := by
        rw [hAE2, Matrix.mul_neg, hE2_sq, add_neg_cancel]
      have h21 : E2 * E2 + -A * AInv = 0 := by
        rw [hE2_sq, Matrix.neg_mul, hAE2, add_neg_cancel]
      have h22 : E2 * AInv + -A * -E2 = (2 : ℂ) • E2 := by
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hE2_AInv, hA_E2, add_comm, hA_add_AInv]
      simp only [h11, h12, h21, h22, smul_zero]
    have hX2 : X * X = (2 : ℂ) • fromBlocks A 0 0 A := by
      dsimp only [X, D]
      rw [fromBlocks_multiply, fromBlocks_smul]
      have h21 : E2 * A + -A * E2 = 0 := by rw [hE2_A, Matrix.neg_mul, hA_E2, add_neg_cancel]
      have h12 : A * E2 + E2 * -A = 0 := by rw [hA_E2, Matrix.mul_neg, hE2_A, add_neg_cancel]
      have h22 : E2 * E2 + -A * -A = (2 : ℂ) • A := by
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_comm, hAA_add_E2]
      simp only [hAA_add_E2, h12, h21, h22, smul_zero]
    have hZX : Z * fromBlocks A 0 0 A = X := by
      dsimp only [Z, X, D]
      rw [fromBlocks_multiply]
      have hAInv_A : AInv * A = E2 := (hA_dr.commute.eq).symm.trans hAE2
      simp only [Matrix.mul_zero, add_zero, zero_add, hE2_A, hAInv_A, Matrix.neg_mul]
    have hEZ : fromBlocks E2 0 0 E2 * Z = Z := by
      dsimp only [Z]
      rw [fromBlocks_multiply]
      simp only [Matrix.zero_mul, add_zero, zero_add, neg_zero, hE2_sq, hE2_AInv, Matrix.mul_neg]
    have hE_sa : star (fromBlocks E2 0 0 E2) = fromBlocks E2 0 0 E2 := by
      rw [Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero,
        ← Matrix.star_eq_conjTranspose, hE2_sa]
    exact isCoreInvertible_half_witness hXZ hE_sa hX2 hZX hEZ
  exact ⟨hA_ep, hD_ep, hBC_proj.isEP, by rw [hCB_eq]; exact hBC_proj.isEP,
    not_isUnit_of_col_zero 3 (fun i ↦ by fin_cases i <;> simp [A]),
    not_isUnit_of_col_zero 3 (fun i ↦ by fin_cases i <;> simp [D, A]),
    not_isUnit_of_col_zero 3 (fun i ↦ by fin_cases i <;> simp [B, C, Matrix.mul_apply]),
    not_isUnit_of_col_zero 3 (fun i ↦ by fin_cases i <;> simp [B, C, Matrix.mul_apply]),
    fun h0 ↦ by have h33 := congrFun (congrFun (hpiBC.symm.trans h0) 3) 3; simp at h33,
    fun h0 ↦ by have h00 := congrFun (congrFun (hAAB_eq.symm.trans h0) 0) 0; simp [E2] at h00,
    fun h0 ↦ by have h00 := congrFun (congrFun (hDDC_eq.symm.trans h0) 0) 0; simp [E2] at h00,
    fun h0 ↦ by have h22 := congrFun (congrFun (hAAB_eq.symm.trans h0) 2) 2; simp [E2, B] at h22,
    fun h0 ↦ by have h22 := congrFun (congrFun (hDDC_eq.symm.trans h0) 2) 2; simp [E2, C] at h22,
    isCoreInvertible_fromBlocks_of_ep hA_ep hD_ep hBC_proj.isEP
      (by rw [hCB_eq]; exact hBC_proj.isEP) hBCA hCBC hCBD hBCB (by norm_num) hAB hDC
      (by rw [hAAB_eq, hDDC_eq]; exact hcore_sum),
    not_isUnit_of_col_zero (Sum.inl 3) (fun x ↦ by
      rcases x with i | i <;> fin_cases i <;> simp [A, B, C, D])⟩

/-- Non-degenerate singular witness for
`Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep_of_isUnit_sq`: singular `2 × 2` EP
matrices `A, D` with `B = C = 1` (`B * C` invertible), `λ = -1`, and singular core-invertible
`fromBlocks A B C D`. -/
theorem witnessBlockUnit_spec :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := 1
    IsEP A ∧ IsEP D ∧ ¬ IsUnit A ∧ ¬ IsUnit D ∧ IsUnit (B * C) ∧
      IsCoreInvertible (fromBlocks A B C D) := by
  intro A D B C
  have hA_proj : IsStarProjection A := by
    refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hD_eq : D = -A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, D]
  have hD_dr : IsDrazinInverseOf D D 1 := by
    rw [isDrazinInverseOf_iff, pow_one]
    refine ⟨Commute.refl D, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply]
  have hD_ep : IsEP D := by
    rw [isEP_iff_isGroupInvertible_and_isSelfAdjoint]
    refine ⟨⟨_, hD_dr⟩, ?_⟩
    rw [← hD_dr.eq_drazinInverse, isSelfAdjoint_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply]
  have hAB : A * B = (-1 : ℂ) • (B * D) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, D]
  have hDC : D * C = (-1 : ℂ) • (C * A) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, C, D]
  have hAAB : A * drazinInverse A * B = A := by
    rw [hA_proj.isIdempotentElem.drazinInverse_eq_self]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
  have hDDC : D * drazinInverse D * C = A := by
    rw [← hD_dr.eq_drazinInverse]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, C, D, Matrix.mul_apply]
  have hcore_sum : IsCoreInvertible (fromBlocks A A A D) := by
    have hAsq : A * A = A := hA_proj.isIdempotentElem.eq
    have hAsa : star A = A := hA_proj.isSelfAdjoint.star_eq
    have h2A : A + A = (2 : ℂ) • A := (two_smul ℂ A).symm
    let X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks A A A (-A)
    have hX2 : X * X = (2 : ℂ) • fromBlocks A 0 0 A := by
      dsimp only [X]
      rw [fromBlocks_multiply, fromBlocks_smul]
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, hAsq, add_neg_cancel, h2A, smul_zero]
    have hAX : fromBlocks A 0 0 A * X = X := by
      dsimp only [X]
      rw [fromBlocks_multiply]
      simp only [Matrix.zero_mul, add_zero, zero_add, neg_zero, Matrix.mul_neg, hAsq]
    have hXA : X * fromBlocks A 0 0 A = X := by
      dsimp only [X]
      rw [fromBlocks_multiply]
      simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, hAsq]
    have hE_sa : star (fromBlocks A 0 0 A) = fromBlocks A 0 0 A := by
      rw [Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero,
        ← Matrix.star_eq_conjTranspose, hAsa]
    rw [hD_eq]
    exact isCoreInvertible_half_witness hX2 hE_sa hX2 hXA hAX
  have hres := isCoreInvertible_fromBlocks_of_ep_of_isUnit_sq hA_proj.isEP hD_ep
    (by simpa only [B, C, Matrix.mul_one] using isUnit_one) (by norm_num) hAB hDC
    (by rw [hAAB, hDDC]; exact hcore_sum)
  exact ⟨hA_proj.isEP, hD_ep,
    not_isUnit_of_col_zero 1 (fun i ↦ by fin_cases i <;> simp [A]),
    not_isUnit_of_col_zero 1 (fun i ↦ by fin_cases i <;> simp [D]),
    by simpa only [B, C, Matrix.mul_one] using isUnit_one, hres⟩

/-- Non-degenerate singular non-Hermitian witness for
`Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep_of_mul_eq_zero`: `4 × 4` singular
non-Hermitian EP matrices `A, D` (`A ≠ 0`, `D ≠ 0`), singular EP off-diagonal blocks `B, C`
(`B ≠ 0`, `C ≠ 0`), `A * B = 0`, `λ = -1`, and singular core-invertible `fromBlocks A B C D`. -/
theorem witnessBlockMulZero_spec :
    let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
      if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) then 1 else 0
    let D : Matrix (Fin 4) (Fin 4) ℂ := -A
    let B : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ if i = 2 ∧ j = 2 then 1 else 0
    let C : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ if i = 2 ∧ j = 2 then 1 else 0
    A ≠ 0 ∧ D ≠ 0 ∧ ¬ IsUnit A ∧ ¬ IsUnit D ∧
      B ≠ 0 ∧ C ≠ 0 ∧ A * B = 0 ∧ fromBlocks A B C D ≠ 0 ∧
      ¬ IsUnit (fromBlocks A B C D) ∧ IsCoreInvertible (fromBlocks A B C D) := by
  intro A D B C
  let AInv : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else if i = 0 ∧ j = 1 then -1 else 0
  let DInv : Matrix (Fin 4) (Fin 4) ℂ := -AInv
  let E2 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0
  have hA_dr : IsDrazinInverseOf A AInv 1 := by
    rw [isDrazinInverseOf_iff, pow_one]
    refine ⟨?_, ?_, ?_⟩ <;> [rw [Commute, SemiconjBy]; skip; skip] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [A, AInv, Matrix.mul_apply, Fin.sum_univ_four]
  have hD_dr : IsDrazinInverseOf D DInv 1 := by
    rw [isDrazinInverseOf_iff, pow_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [Commute, SemiconjBy]
      simp only [D, DInv, neg_mul, mul_neg, neg_neg, hA_dr.commute.eq]
    · simp only [D, DInv, neg_mul, mul_neg, neg_neg]
      exact congrArg Neg.neg hA_dr.mul_self
    · simp only [D, DInv, neg_mul, mul_neg, neg_neg]
      exact congrArg Neg.neg (by simpa only [pow_one] using hA_dr.pow_mul_self)
  have hAE2 : A * AInv = E2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, AInv, E2, Matrix.mul_apply, Fin.sum_univ_four]
  have hA_ep : IsEP A := by
    rw [isEP_iff_isGroupInvertible_and_isSelfAdjoint]
    refine ⟨⟨_, hA_dr⟩, ?_⟩
    rw [← hA_dr.eq_drazinInverse, hAE2, isSelfAdjoint_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E2]
  have hD_ep : IsEP D := by
    rw [isEP_iff_isGroupInvertible_and_isSelfAdjoint]
    refine ⟨⟨_, hD_dr⟩, ?_⟩
    rw [← hD_dr.eq_drazinInverse]
    simp only [D, DInv, neg_mul_neg, hAE2, isSelfAdjoint_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E2]
  have hP : IsStarProjection B := by
    refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  have hBC_eq : B * C = B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, C, Matrix.mul_apply]
  have hCB_eq : C * B = B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, C, Matrix.mul_apply]
  have hpi' : B * drazinSpectralIdempotent B = 0 := hP.isEP.mul_drazinSpectralIdempotent
  have hAB_zero : A * B = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
  have hBA_zero : B * A = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_four]
  have hDC_zero : D * C = 0 := by
    dsimp only [D]
    rw [Matrix.neg_mul, show A * C = 0 from hAB_zero, neg_zero]
  have hCA_zero : C * A = 0 := hBA_zero
  have hAB : A * B = (-1 : ℂ) • (B * D) := by
    dsimp only [D]
    rw [hAB_zero, Matrix.mul_neg, hBA_zero, neg_zero, smul_zero]
  have hDC : D * C = (-1 : ℂ) • (C * A) := by
    rw [hDC_zero, hCA_zero, smul_zero]
  have hA_ne : A ≠ 0 := fun h0 ↦ by have := congrFun (congrFun h0 0) 0; simp [A] at this
  have hD_ne : D ≠ 0 := fun h0 ↦ by have := congrFun (congrFun h0 0) 0; simp [D, A] at this
  have hB_ne : B ≠ 0 := fun h0 ↦ by have := congrFun (congrFun h0 2) 2; simp [B] at this
  have hM_ne : fromBlocks A B C D ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 (Sum.inl 0)) (Sum.inl 0); simp [A] at this
  have hcore := isCoreInvertible_fromBlocks_of_ep_of_mul_eq_zero hA_ep hD_ep
    (by rw [hBC_eq]; exact hP.isEP) (by rw [hCB_eq]; exact hP.isEP)
    (by rw [hBC_eq]; exact hpi') (by rw [hCB_eq]; exact hpi')
    (by norm_num) hAB hDC hAB_zero
  exact ⟨hA_ne, hD_ne,
    not_isUnit_of_col_zero 3 (fun i ↦ by fin_cases i <;> simp [A]),
    not_isUnit_of_col_zero 3 (fun i ↦ by fin_cases i <;> simp [D, A]),
    hB_ne, hB_ne, hAB_zero, hM_ne,
    not_isUnit_of_col_zero (Sum.inl 3) (fun x ↦ by
      rcases x with i | i <;> fin_cases i <;> simp [A, B, C, D]),
    hcore⟩

end PositiveWitnesses

end Papers.arxiv_2306_09779
