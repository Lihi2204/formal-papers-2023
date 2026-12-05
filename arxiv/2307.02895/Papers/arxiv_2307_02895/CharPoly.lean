module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Loredana Camelia Culda, Eva Kaslik, and Mihaela Neamțu, "Dynamics of a discrete-time mixed
oligopoly Cournot-type model with three time delays", arXiv:2307.02895,
https://arxiv.org/abs/2307.02895. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_02895/README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Block Determinants, Schur-Cohn Domain, and Unit-Disk Root Exclusion

Pure algebraic and complex-analytic machinery for the mixed Cournot three-delay model
(`arXiv:2307.02895`, Section 3):

1. **Exact block-shear determinants**:
   `Papers.arxiv_2307_02895.det_cournotPencilMatrix` (for the `(n + 1) × (n + 1)` characteristic
   pencil) and `Papers.arxiv_2307_02895.det_privatePencilMatrix` (for the `n × n` private-only
   pencil) over any commutative ring.
2. **Dimensionless parameters and delay-free domain**:
   `Papers.arxiv_2307_02895.cournotDenom`, `Papers.arxiv_2307_02895.eps0`,
   `Papers.arxiv_2307_02895.eps1`, `Papers.arxiv_2307_02895.eps2`,
   `Papers.arxiv_2307_02895.DelayFreeDomain`, `Papers.arxiv_2307_02895.reducedCharVal`, and
   the inequalities of Remark 1 (`remark1_ineq`).
3. **Schur-Cohn quadratic stability equivalence**:
   `Papers.arxiv_2307_02895.quadratic_roots_lt_one_iff` and
   `Papers.arxiv_2307_02895.reducedCharVal_zero_no_ge_one_iff_delayFree`.
4. **All-modulus `1 ≤ ‖λ‖` root exclusion**:
   direct unit-disk-and-exterior nonvanishing of `reducedCharVal` for `τ₂ = 0`
   (`reducedCharVal_tau2_zero_ne_zero`), `τ₀ + τ₁ = τ₂` (`reducedCharVal_equal_delays_ne_zero`),
   and unconditional `ε₂ + ε₀ ≤ 1` (`reducedCharVal_ne_zero_of_add_le_one`).
5. **Flip and Neimark-Sacker algebraic characterizations**:
   repaired `λ = -1` root equivalence (`reducedCharVal_neg_one_eq_zero_iff`) and exact
   trigonometric identities on the unit circle (`neimarkSacker_reducedCharVal_iff`,
   `neimarkSacker_im_eq`, `neimarkSacker_re_eq`, `neimarkSacker_denom_eq`).

## Main declarations

- `Papers.arxiv_2307_02895.cournotPencilMatrix`,
  `Papers.arxiv_2307_02895.det_cournotPencilMatrix`,
  `Papers.arxiv_2307_02895.privatePencilMatrix`,
  `Papers.arxiv_2307_02895.det_privatePencilMatrix`.
- `Papers.arxiv_2307_02895.cournotDenom`, `Papers.arxiv_2307_02895.eps0`,
  `Papers.arxiv_2307_02895.eps1`, `Papers.arxiv_2307_02895.eps2`,
  `Papers.arxiv_2307_02895.DelayFreeDomain`, `Papers.arxiv_2307_02895.reducedCharVal`,
  `Papers.arxiv_2307_02895.remark1_ineq`.
- `Papers.arxiv_2307_02895.quadratic_roots_lt_one_iff`,
  `Papers.arxiv_2307_02895.reducedCharVal_zero_no_ge_one_iff_delayFree`.
- `Papers.arxiv_2307_02895.reducedCharVal_tau2_zero_ne_zero`,
  `Papers.arxiv_2307_02895.reducedCharVal_equal_delays_ne_zero`,
  `Papers.arxiv_2307_02895.reducedCharVal_ne_zero_of_add_le_one`.
- `Papers.arxiv_2307_02895.reducedCharVal_neg_one_eq_zero_iff`,
  `Papers.arxiv_2307_02895.neimarkSacker_reducedCharVal_iff`,
  `Papers.arxiv_2307_02895.neimarkSacker_im_eq`,
  `Papers.arxiv_2307_02895.neimarkSacker_re_eq`,
  `Papers.arxiv_2307_02895.neimarkSacker_denom_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2307_02895

open scoped Matrix

/-! ### 1. Block-shear determinant formulas -/

section BlockDeterminants

/-- The `(n + 1) × (n + 1)` characteristic pencil matrix of the mixed Cournot linearization:
entry `(0, 0)` is `aDiag - lam`, row `0` off-diagonals are `-c₁`, column `0` off-diagonals are
`-c₀`, and the lower-right `n × n` block has `-lam` on the diagonal and `-c₂` off the diagonal.
-/
def cournotPencilMatrix {R : Type*} [Neg R] [Sub R]
    (n : ℕ) (aDiag c₀ c₁ c₂ lam : R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then aDiag - lam else -c₁
    else if j = 0 then -c₀
    else if i = j then -lam else -c₂

/-- Definitional unfolding of `cournotPencilMatrix`. -/
theorem cournotPencilMatrix_def {R : Type*} [Neg R] [Sub R]
    (n : ℕ) (aDiag c₀ c₁ c₂ lam : R) :
    cournotPencilMatrix n aDiag c₀ c₁ c₂ lam =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then aDiag - lam else -c₁
        else if j = 0 then -c₀
        else if i = j then -lam else -c₂ := rfl

/-- Entry formula for `cournotPencilMatrix`. -/
@[simp, grind =]
theorem cournotPencilMatrix_apply {R : Type*} [Neg R] [Sub R]
    (n : ℕ) (aDiag c₀ c₁ c₂ lam : R) (i j : Fin (n + 1)) :
    cournotPencilMatrix n aDiag c₀ c₁ c₂ lam i j =
      if i = 0 then
        if j = 0 then aDiag - lam else -c₁
      else if j = 0 then -c₀
      else if i = j then -lam else -c₂ := rfl

private def finTwoSumEquiv (k : ℕ) : Fin 2 ⊕ Fin k ≃ Fin (k + 2) where
  toFun := Sum.elim (fun i ↦ if i = 0 then 0 else 1) (fun r ↦ ⟨r.1 + 2, by omega⟩)
  invFun i :=
    if h0 : i.1 = 0 then Sum.inl 0
    else if h1 : i.1 = 1 then Sum.inl 1
    else Sum.inr ⟨i.1 - 2, by omega⟩
  left_inv x := by
    rcases x with i | r
    · fin_cases i <;> rfl
    · exact congrArg Sum.inr (Fin.ext (by simp))
  right_inv i := by
    dsimp
    split_ifs with h0 h1
    · exact Fin.ext h0.symm
    · exact Fin.ext h1.symm
    · exact Fin.ext (by simp; omega)

private lemma finTwoSumEquiv_inl_zero (k : ℕ) : finTwoSumEquiv k (Sum.inl 0) = 0 := rfl

private lemma finTwoSumEquiv_inl_one (k : ℕ) : finTwoSumEquiv k (Sum.inl 1) = 1 := rfl

private lemma finTwoSumEquiv_inr_ne_zero (k : ℕ) (r : Fin k) :
    finTwoSumEquiv k (Sum.inr r) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  dsimp [finTwoSumEquiv] at this
  omega

private lemma finTwoSumEquiv_inr_ne_one (k : ℕ) (r : Fin k) :
    finTwoSumEquiv k (Sum.inr r) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  dsimp [finTwoSumEquiv] at this
  have hmod : 1 % (k + 2) ≤ 1 := Nat.mod_le 1 (k + 2)
  omega

private lemma finTwoSumEquiv_inr_eq_iff (k : ℕ) (r s : Fin k) :
    finTwoSumEquiv k (Sum.inr r) = finTwoSumEquiv k (Sum.inr s) ↔ r = s := by
  constructor
  · intro h
    have := congrArg Fin.val h
    dsimp [finTwoSumEquiv] at this
    exact Fin.ext (by omega)
  · intro h; rw [h]

private lemma finTwo_zero_ne_one (k : ℕ) : (0 : Fin (k + 2)) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  simp at this

/-- **Exact block-shear determinant formula** for `cournotPencilMatrix`: for `n ≥ 1` over any
commutative ring,
`det = (-1) ^ n * (lam - c₂) ^ (n - 1) * (n * c₀ * c₁ - (lam - aDiag) * (lam + (n - 1) * c₂))`.
-/
theorem det_cournotPencilMatrix {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (aDiag c₀ c₁ c₂ lam : R) :
    (cournotPencilMatrix n aDiag c₀ c₁ c₂ lam).det =
      (-1) ^ n * (lam - c₂) ^ (n - 1) *
        ((n : R) * c₀ * c₁ - (lam - aDiag) * (lam + ((n : R) - 1) * c₂)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let M : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
    cournotPencilMatrix (k + 1) aDiag c₀ c₁ c₂ lam
  let e : Fin 2 ⊕ Fin k ≃ Fin (k + 2) := finTwoSumEquiv k
  let M' : Matrix (Fin 2 ⊕ Fin k) (Fin 2 ⊕ Fin k) R := M.submatrix e e
  have hM'_det : M'.det = M.det := Matrix.det_submatrix_equiv_self e M
  let A : Matrix (Fin 2) (Fin 2) R := M'.toBlocks₁₁
  let B : Matrix (Fin 2) (Fin k) R := M'.toBlocks₁₂
  let C : Matrix (Fin k) (Fin 2) R := M'.toBlocks₂₁
  let D : Matrix (Fin k) (Fin k) R := M'.toBlocks₂₂
  have hM'_blocks : M' = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks M').symm
  have h10 : (1 : Fin (k + 2)) ≠ 0 := (finTwo_zero_ne_one k).symm
  have hB0 : ∀ s : Fin k, B 0 s = -c₁ := fun s ↦ by
    change cournotPencilMatrix (k + 1) aDiag c₀ c₁ c₂ lam
        (finTwoSumEquiv k (Sum.inl 0)) (finTwoSumEquiv k (Sum.inr s)) = -c₁
    rw [finTwoSumEquiv_inl_zero, cournotPencilMatrix_apply]
    simp [finTwoSumEquiv_inr_ne_zero k s]
  have hB1 : ∀ s : Fin k, B 1 s = -c₂ := fun s ↦ by
    change cournotPencilMatrix (k + 1) aDiag c₀ c₁ c₂ lam
        (finTwoSumEquiv k (Sum.inl 1)) (finTwoSumEquiv k (Sum.inr s)) = -c₂
    rw [finTwoSumEquiv_inl_one, cournotPencilMatrix_apply]
    simp [h10, finTwoSumEquiv_inr_ne_zero k s, (finTwoSumEquiv_inr_ne_one k s).symm]
  have hC0 : ∀ r : Fin k, C r 0 = -c₀ := fun r ↦ by
    change cournotPencilMatrix (k + 1) aDiag c₀ c₁ c₂ lam
        (finTwoSumEquiv k (Sum.inr r)) (finTwoSumEquiv k (Sum.inl 0)) = -c₀
    rw [finTwoSumEquiv_inl_zero, cournotPencilMatrix_apply]
    simp [finTwoSumEquiv_inr_ne_zero k r]
  have hC1 : ∀ r : Fin k, C r 1 = -c₂ := fun r ↦ by
    change cournotPencilMatrix (k + 1) aDiag c₀ c₁ c₂ lam
        (finTwoSumEquiv k (Sum.inr r)) (finTwoSumEquiv k (Sum.inl 1)) = -c₂
    rw [finTwoSumEquiv_inl_one, cournotPencilMatrix_apply]
    simp [finTwoSumEquiv_inr_ne_zero k r, h10, finTwoSumEquiv_inr_ne_one k r]
  have hD : ∀ r s : Fin k, D r s = if r = s then -lam else -c₂ := fun r s ↦ by
    change cournotPencilMatrix (k + 1) aDiag c₀ c₁ c₂ lam
        (finTwoSumEquiv k (Sum.inr r)) (finTwoSumEquiv k (Sum.inr s)) =
      if r = s then -lam else -c₂
    rw [cournotPencilMatrix_apply]
    simp [finTwoSumEquiv_inr_ne_zero k r, finTwoSumEquiv_inr_ne_zero k s,
      finTwoSumEquiv_inr_eq_iff k r s]
  have hA00 : A 0 0 = aDiag - lam := by
    change cournotPencilMatrix (k + 1) aDiag c₀ c₁ c₂ lam
        (finTwoSumEquiv k (Sum.inl 0)) (finTwoSumEquiv k (Sum.inl 0)) = aDiag - lam
    rw [finTwoSumEquiv_inl_zero, cournotPencilMatrix_apply]; simp
  have hA01 : A 0 1 = -c₁ := by
    change cournotPencilMatrix (k + 1) aDiag c₀ c₁ c₂ lam
        (finTwoSumEquiv k (Sum.inl 0)) (finTwoSumEquiv k (Sum.inl 1)) = -c₁
    rw [finTwoSumEquiv_inl_zero, finTwoSumEquiv_inl_one, cournotPencilMatrix_apply]
    simp [h10]
  have hA10 : A 1 0 = -c₀ := by
    change cournotPencilMatrix (k + 1) aDiag c₀ c₁ c₂ lam
        (finTwoSumEquiv k (Sum.inl 1)) (finTwoSumEquiv k (Sum.inl 0)) = -c₀
    rw [finTwoSumEquiv_inl_zero, finTwoSumEquiv_inl_one, cournotPencilMatrix_apply]
    simp [h10]
  have hA11 : A 1 1 = -lam := by
    change cournotPencilMatrix (k + 1) aDiag c₀ c₁ c₂ lam
        (finTwoSumEquiv k (Sum.inl 1)) (finTwoSumEquiv k (Sum.inl 1)) = -lam
    rw [finTwoSumEquiv_inl_one, cournotPencilMatrix_apply]; simp [h10]
  let L : Matrix (Fin k) (Fin 2) R := Matrix.of fun _ j ↦ if j.1 = 1 then -1 else 0
  let V : Matrix (Fin k) (Fin 2) R := Matrix.of fun _ j ↦ if j.1 = 1 then 1 else 0
  let A' : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of ![![aDiag - lam, -(((k + 1 : ℕ) : R) * c₁)], ![-c₀, -(lam + (k : R) * c₂)]]
  let D' : Matrix (Fin k) (Fin k) R := (c₂ - lam) • (1 : Matrix (Fin k) (Fin k) R)
  have hshear :
      Matrix.blockLowerShear L * M' * Matrix.blockLowerShear V =
        Matrix.fromBlocks A' B 0 D' := by
    rw [hM'_blocks, Matrix.blockLowerShear_def, Matrix.blockLowerShear_def,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have h11 : A + B * V = A' := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.add_apply, Matrix.mul_apply, V, A', hA00, hA01, hA10, hA11, hB0, hB1] <;>
        ring
    have h21 : L * A + C + (L * B + D) * V = 0 := by
      ext r j
      fin_cases j
      · simp [Matrix.add_apply, Matrix.mul_apply, L, V, hA10, hC0]
      · simp only [Matrix.add_apply, Matrix.mul_apply, L, V, Fin.sum_univ_two, Fin.isValue,
          Matrix.of_apply, Fin.val_zero, zero_ne_one, ↓reduceIte, zero_mul, neg_mul, one_mul,
          zero_add, Fin.val_one, mul_one, Matrix.zero_apply, hB1, hD]
        change -A 1 1 + C r 1 + ∑ x : Fin k, (- -c₂ + if r = x then -lam else -c₂) = 0
        rw [hA11, hC1, Finset.sum_eq_single r (fun x _ hxr ↦ by simp [hxr.symm])
          (fun hr ↦ (hr (Finset.mem_univ r)).elim)]
        simp
    have h22 : L * B + D = D' := by
      ext r s
      simp only [Matrix.add_apply, Matrix.mul_apply, L, D', Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Fin.val_zero, zero_ne_one, ↓reduceIte, zero_mul, neg_mul, one_mul,
        zero_add, Fin.val_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hB1, hD]
      by_cases hrs : r = s
      · subst hrs; simp; ring
      · simp [hrs]
    have h21' : L * A + C + D' * V = 0 := by rwa [← h22]
    simp [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, h11, h22, h21']
  have hdet := congrArg Matrix.det hshear
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_blockLowerShear, Matrix.det_blockLowerShear,
    one_mul, mul_one, hM'_det, Matrix.det_fromBlocks_zero₂₁] at hdet
  have hA'_det : A'.det =
      -(((k + 1 : ℕ) : R) * c₀ * c₁ - (lam - aDiag) * (lam + ((k + 1 : ℕ) - 1) * c₂)) := by
    rw [Matrix.det_fin_two]
    simp only [A', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  have hD'_det : D'.det = (-1) ^ k * (lam - c₂) ^ k := by
    rw [show D' = (c₂ - lam) • (1 : Matrix (Fin k) (Fin k) R) from rfl, Matrix.det_smul,
      Matrix.det_one, mul_one, Fintype.card_fin, show c₂ - lam = (-1) * (lam - c₂) by ring,
      mul_pow]
  rw [hA'_det, hD'_det] at hdet
  rw [hdet, Nat.add_sub_cancel]
  push_cast
  ring

/-- The `n × n` characteristic pencil matrix in the absence of the public firm: diagonal `-lam`
and off-diagonal `-c₂`. -/
def privatePencilMatrix {R : Type*} [Neg R] (n : ℕ) (c₂ lam : R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = j then -lam else -c₂

/-- Definitional unfolding of `privatePencilMatrix`. -/
theorem privatePencilMatrix_def {R : Type*} [Neg R] (n : ℕ) (c₂ lam : R) :
    privatePencilMatrix n c₂ lam = Matrix.of fun i j ↦ if i = j then -lam else -c₂ := rfl

/-- Entry formula for `privatePencilMatrix`. -/
@[simp, grind =]
theorem privatePencilMatrix_apply {R : Type*} [Neg R] (n : ℕ) (c₂ lam : R) (i j : Fin n) :
    privatePencilMatrix n c₂ lam i j = if i = j then -lam else -c₂ := rfl

private def finOneSumEquiv (k : ℕ) : Fin 1 ⊕ Fin k ≃ Fin (k + 1) where
  toFun := Sum.elim (fun _ ↦ 0) (fun r ↦ ⟨r.1 + 1, by omega⟩)
  invFun i :=
    if h0 : i.1 = 0 then Sum.inl 0
    else Sum.inr ⟨i.1 - 1, by omega⟩
  left_inv x := by
    rcases x with i | r
    · fin_cases i; rfl
    · exact congrArg Sum.inr (Fin.ext (by simp))
  right_inv i := by
    dsimp
    split_ifs with h0
    · exact Fin.ext h0.symm
    · exact Fin.ext (by simp; omega)

private lemma finOneSumEquiv_inl_zero (k : ℕ) : finOneSumEquiv k (Sum.inl 0) = 0 := rfl

private lemma finOneSumEquiv_inr_ne_zero (k : ℕ) (r : Fin k) :
    finOneSumEquiv k (Sum.inr r) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  dsimp [finOneSumEquiv] at this
  omega

private lemma finOneSumEquiv_inr_eq_iff (k : ℕ) (r s : Fin k) :
    finOneSumEquiv k (Sum.inr r) = finOneSumEquiv k (Sum.inr s) ↔ r = s := by
  constructor
  · intro h
    have := congrArg Fin.val h
    dsimp [finOneSumEquiv] at this
    exact Fin.ext (by omega)
  · intro h; rw [h]

/-- **Exact block-shear determinant formula** for the private-only pencil `privatePencilMatrix`:
for `n ≥ 1`, `det = (-1) ^ n * (lam - c₂) ^ (n - 1) * (lam + (n - 1) * c₂)`. -/
theorem det_privatePencilMatrix {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (c₂ lam : R) :
    (privatePencilMatrix n c₂ lam).det =
      (-1) ^ n * (lam - c₂) ^ (n - 1) * (lam + ((n : R) - 1) * c₂) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) R := privatePencilMatrix (k + 1) c₂ lam
  let e : Fin 1 ⊕ Fin k ≃ Fin (k + 1) := finOneSumEquiv k
  let M' : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) R := M.submatrix e e
  have hM'_det : M'.det = M.det := Matrix.det_submatrix_equiv_self e M
  let A : Matrix (Fin 1) (Fin 1) R := M'.toBlocks₁₁
  let B : Matrix (Fin 1) (Fin k) R := M'.toBlocks₁₂
  let C : Matrix (Fin k) (Fin 1) R := M'.toBlocks₂₁
  let D : Matrix (Fin k) (Fin k) R := M'.toBlocks₂₂
  have hM'_blocks : M' = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks M').symm
  have hA00 : A 0 0 = -lam := by
    change privatePencilMatrix (k + 1) c₂ lam
        (finOneSumEquiv k (Sum.inl 0)) (finOneSumEquiv k (Sum.inl 0)) = -lam
    rw [finOneSumEquiv_inl_zero, privatePencilMatrix_apply]; simp
  have hB0 : ∀ s : Fin k, B 0 s = -c₂ := fun s ↦ by
    change privatePencilMatrix (k + 1) c₂ lam
        (finOneSumEquiv k (Sum.inl 0)) (finOneSumEquiv k (Sum.inr s)) = -c₂
    rw [finOneSumEquiv_inl_zero, privatePencilMatrix_apply]
    simp [(finOneSumEquiv_inr_ne_zero k s).symm]
  have hC0 : ∀ r : Fin k, C r 0 = -c₂ := fun r ↦ by
    change privatePencilMatrix (k + 1) c₂ lam
        (finOneSumEquiv k (Sum.inr r)) (finOneSumEquiv k (Sum.inl 0)) = -c₂
    rw [finOneSumEquiv_inl_zero, privatePencilMatrix_apply]
    simp [finOneSumEquiv_inr_ne_zero k r]
  have hD : ∀ r s : Fin k, D r s = if r = s then -lam else -c₂ := fun r s ↦ by
    change privatePencilMatrix (k + 1) c₂ lam
        (finOneSumEquiv k (Sum.inr r)) (finOneSumEquiv k (Sum.inr s)) =
      if r = s then -lam else -c₂
    rw [privatePencilMatrix_apply]
    simp [finOneSumEquiv_inr_eq_iff k r s]
  let L : Matrix (Fin k) (Fin 1) R := Matrix.of fun _ _ ↦ -1
  let V : Matrix (Fin k) (Fin 1) R := Matrix.of fun _ _ ↦ 1
  let A' : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ ↦ -(lam + (k : R) * c₂)
  let D' : Matrix (Fin k) (Fin k) R := (c₂ - lam) • (1 : Matrix (Fin k) (Fin k) R)
  have hshear :
      Matrix.blockLowerShear L * M' * Matrix.blockLowerShear V =
        Matrix.fromBlocks A' B 0 D' := by
    rw [hM'_blocks, Matrix.blockLowerShear_def, Matrix.blockLowerShear_def,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have h11 : A + B * V = A' := by
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.add_apply, Matrix.mul_apply, V, A', hA00, hB0]
      ring
    have h21 : L * A + C + (L * B + D) * V = 0 := by
      ext r j
      obtain rfl := Fin.eq_zero j
      simp only [Matrix.add_apply, Matrix.mul_apply, L, V, Fin.sum_univ_one, Fin.isValue,
        Matrix.of_apply, neg_mul, one_mul, mul_one, Matrix.zero_apply, hB0, hD]
      change -A 0 0 + C r 0 + ∑ x : Fin k, (- -c₂ + if r = x then -lam else -c₂) = 0
      rw [hA00, hC0, Finset.sum_eq_single r (fun x _ hxr ↦ by simp [hxr.symm])
        (fun hr ↦ (hr (Finset.mem_univ r)).elim)]
      simp
    have h22 : L * B + D = D' := by
      ext r s
      simp only [Matrix.add_apply, Matrix.mul_apply, L, D', Fin.sum_univ_one, Fin.isValue,
        Matrix.of_apply, neg_mul, one_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        hB0, hD]
      by_cases hrs : r = s
      · subst hrs; simp; ring
      · simp [hrs]
    have h21' : L * A + C + D' * V = 0 := by rwa [← h22]
    simp [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, h11, h22, h21']
  have hdet := congrArg Matrix.det hshear
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_blockLowerShear, Matrix.det_blockLowerShear,
    one_mul, mul_one, hM'_det, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique A'] at hdet
  have hD'_det : D'.det = (-1) ^ k * (lam - c₂) ^ k := by
    rw [show D' = (c₂ - lam) • (1 : Matrix (Fin k) (Fin k) R) from rfl, Matrix.det_smul,
      Matrix.det_one, mul_one, Fintype.card_fin, show c₂ - lam = (-1) * (lam - c₂) by ring,
      mul_pow]
  rw [hD'_det] at hdet
  rw [hdet, Nat.add_sub_cancel]
  simp only [A', Matrix.of_apply, Fin.default_eq_zero]
  push_cast
  ring

end BlockDeterminants

/-! ### 2. Dimensionless parameters, reduced characteristic equation, and Remark 1 -/

section ParametersAndRemark1

/-- Shared positive denominator `2 + (n - 1) * δ - n * δ ^ 2` of the positive equilibrium. -/
def cournotDenom (n : ℕ) (δ : ℝ) : ℝ :=
  2 + ((n : ℝ) - 1) * δ - (n : ℝ) * δ ^ 2

/-- Definitional unfolding of `cournotDenom`. -/
theorem cournotDenom_def (n : ℕ) (δ : ℝ) :
    cournotDenom n δ = 2 + ((n : ℝ) - 1) * δ - (n : ℝ) * δ ^ 2 := rfl

/-- Whenever `1 ≤ n` and `0 < δ < 1`, both `2 + (n - 1) * δ` and `cournotDenom n δ` are strictly
positive. -/
theorem cournotDenom_pos {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < cournotDenom n δ := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hsq : δ ^ 2 < δ := by nlinarith
  have hmul : (n : ℝ) * δ ^ 2 < (n : ℝ) * δ := mul_lt_mul_of_pos_left hsq (by positivity)
  rw [cournotDenom_def]
  linarith

/-- Dimensionless coupling coefficient `ε₀ = n * δ ^ 2 / 2`. -/
noncomputable def eps0 (n : ℕ) (δ : ℝ) : ℝ :=
  (n : ℝ) * δ ^ 2 / 2

/-- Definitional unfolding of `eps0`. -/
theorem eps0_def (n : ℕ) (δ : ℝ) : eps0 n δ = (n : ℝ) * δ ^ 2 / 2 := rfl

/-- Dimensionless adjustment parameter
`ε₁ = α * ((2 + (n - 1) * δ) * a₀ - n * δ * a₁) / cournotDenom n δ - 1`. -/
noncomputable def eps1 (n : ℕ) (a₀ a₁ δ α : ℝ) : ℝ :=
  α * ((2 + ((n : ℝ) - 1) * δ) * a₀ - (n : ℝ) * δ * a₁) / cournotDenom n δ - 1

/-- Definitional unfolding of `eps1`. -/
theorem eps1_def (n : ℕ) (a₀ a₁ δ α : ℝ) :
    eps1 n a₀ a₁ δ α =
      α * ((2 + ((n : ℝ) - 1) * δ) * a₀ - (n : ℝ) * δ * a₁) / cournotDenom n δ - 1 := rfl

/-- Dimensionless private-competition parameter `ε₂ = (n - 1) * δ / 2`. -/
noncomputable def eps2 (n : ℕ) (δ : ℝ) : ℝ :=
  ((n : ℝ) - 1) * δ / 2

/-- Definitional unfolding of `eps2`. -/
theorem eps2_def (n : ℕ) (δ : ℝ) : eps2 n δ = ((n : ℝ) - 1) * δ / 2 := rfl

/-- Positivity of `eps0` for `1 ≤ n` and `0 < δ`. -/
theorem eps0_pos {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) : 0 < eps0 n δ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [eps0_def]
  positivity

/-- Nonnegativity of `eps2` for `1 ≤ n` and `0 ≤ δ`. -/
theorem eps2_nonneg {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ) : 0 ≤ eps2 n δ := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  rw [eps2_def]
  have h1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr hn'
  positivity

/-- Strict positivity of `eps2` when `2 ≤ n` and `0 < δ`. -/
theorem eps2_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) : 0 < eps2 n δ := by
  have hn' : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  rw [eps2_def]
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  positivity

/-- Identity `1 + eps2 n δ - eps0 n δ = cournotDenom n δ / 2`. -/
theorem one_add_eps2_sub_eps0 (n : ℕ) (δ : ℝ) :
    1 + eps2 n δ - eps0 n δ = cournotDenom n δ / 2 := by
  rw [eps2_def, eps0_def, cournotDenom_def]
  ring

/-- Positivity `eps0 n δ < 1 + eps2 n δ` whenever `1 ≤ n` and `0 < δ < 1`. -/
theorem eps0_lt_one_add_eps2 {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    eps0 n δ < 1 + eps2 n δ := by
  have hpos := cournotDenom_pos hn hδ0 hδ1
  linarith [one_add_eps2_sub_eps0 n δ]

/-- Positivity `0 < eps1 n a₀ a₁ δ α + 1` under `(A.1)` (`n * δ * a₁ < (2 + (n - 1) * δ) * a₀`)
and `0 < α`. -/
theorem eps1_add_one_pos {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ δ α : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 0 < α)
    (hA1 : (n : ℝ) * δ * a₁ < (2 + ((n : ℝ) - 1) * δ) * a₀) :
    0 < eps1 n a₀ a₁ δ α + 1 := by
  rw [eps1_def, sub_add_cancel]
  exact div_pos (mul_pos hα (sub_pos.mpr hA1)) (cournotDenom_pos hn hδ0 hδ1)

/-- The delay-free stability domain `\eqref{ineq.stab.dom}`:
`ε₂ < 1 ∧ ε₁ < (1 - ε₂ - ε₀) / (1 - ε₂ + ε₀)`. -/
def DelayFreeDomain (ε₀ ε₁ ε₂ : ℝ) : Prop :=
  ε₂ < 1 ∧ ε₁ < (1 - ε₂ - ε₀) / (1 - ε₂ + ε₀)

/-- Definitional unfolding of `DelayFreeDomain`. -/
theorem delayFreeDomain_def (ε₀ ε₁ ε₂ : ℝ) :
    DelayFreeDomain ε₀ ε₁ ε₂ = (ε₂ < 1 ∧ ε₁ < (1 - ε₂ - ε₀) / (1 - ε₂ + ε₀)) := rfl

/-- Characterization of `DelayFreeDomain`. -/
@[simp, grind =]
theorem delayFreeDomain_iff {ε₀ ε₁ ε₂ : ℝ} :
    DelayFreeDomain ε₀ ε₁ ε₂ ↔ ε₂ < 1 ∧ ε₁ < (1 - ε₂ - ε₀) / (1 - ε₂ + ε₀) := Iff.rfl

/-- Under `DelayFreeDomain`, `ε₁ < 1` and `(1 - ε₁) * (1 - ε₂) > ε₀ * (ε₁ + 1)`. -/
theorem remark1_ineq {ε₀ ε₁ ε₂ : ℝ} (hε₀ : 0 < ε₀) (hdom : DelayFreeDomain ε₀ ε₁ ε₂) :
    ε₁ < 1 ∧ ε₀ * (ε₁ + 1) < (1 - ε₁) * (1 - ε₂) := by
  obtain ⟨h2, h1⟩ := hdom
  have hden : 0 < 1 - ε₂ + ε₀ := by linarith
  have hlt_one : (1 - ε₂ - ε₀) / (1 - ε₂ + ε₀) < 1 := by
    rw [div_lt_one hden]
    linarith
  have hmul : ε₁ * (1 - ε₂ + ε₀) < 1 - ε₂ - ε₀ := (lt_div_iff₀ hden).mp h1
  exact ⟨h1.trans hlt_one, by linarith⟩

/-- Reduced characteristic expression
`ε₀ * (ε₁ + 1) * lam ^ (-(τ₀ + τ₁ : ℤ)) - (lam + ε₁) * (lam + ε₂ * lam ^ (-(τ₂ : ℤ)))`. -/
noncomputable def reducedCharVal (ε₀ ε₁ ε₂ : ℝ) (τ₀ τ₁ τ₂ : ℕ) (lam : ℂ) : ℂ :=
  (ε₀ : ℂ) * ((ε₁ : ℂ) + 1) * lam ^ (-((τ₀ + τ₁ : ℕ) : ℤ)) -
    (lam + (ε₁ : ℂ)) * (lam + (ε₂ : ℂ) * lam ^ (-(τ₂ : ℤ)))

/-- Definitional unfolding of `reducedCharVal`. -/
theorem reducedCharVal_def (ε₀ ε₁ ε₂ : ℝ) (τ₀ τ₁ τ₂ : ℕ) (lam : ℂ) :
    reducedCharVal ε₀ ε₁ ε₂ τ₀ τ₁ τ₂ lam =
      (ε₀ : ℂ) * ((ε₁ : ℂ) + 1) * lam ^ (-((τ₀ + τ₁ : ℕ) : ℤ)) -
        (lam + (ε₁ : ℂ)) * (lam + (ε₂ : ℂ) * lam ^ (-(τ₂ : ℤ))) := rfl

/-- Zero-delay specialization of `reducedCharVal`. -/
@[simp]
theorem reducedCharVal_zero (ε₀ ε₁ ε₂ : ℝ) (lam : ℂ) :
    reducedCharVal ε₀ ε₁ ε₂ 0 0 0 lam =
      -(lam ^ 2 + ((ε₁ + ε₂ : ℝ) : ℂ) * lam + ((ε₁ * ε₂ - ε₀ * (ε₁ + 1) : ℝ) : ℂ)) := by
  rw [reducedCharVal_def]
  simp only [Nat.add_zero, CharP.cast_eq_zero, neg_zero, zpow_zero, mul_one]
  push_cast
  ring

end ParametersAndRemark1

/-! ### 3. Schur-Cohn quadratic criterion (Theorem 2 algebraic core) -/

section SchurCohn

private lemma quadratic_no_ge_one_of_jury {B C : ℝ}
    (hC : C < 1) (hP1 : 0 < 1 + B + C) (hPm1 : 0 < 1 - B + C)
    {lam : ℂ} (hlam : 1 ≤ ‖lam‖) :
    lam ^ 2 + (B : ℂ) * lam + (C : ℂ) ≠ 0 := by
  intro hroot
  by_cases him : lam.im = 0
  · let r : ℝ := lam.re
    have hlam_eq : lam = (r : ℂ) := Complex.ext rfl him
    rw [hlam_eq] at hroot hlam
    have hreal : r ^ 2 + B * r + C = 0 := by
      have hcast : (((r ^ 2 + B * r + C : ℝ) : ℂ)) = 0 := by
        push_cast; exact hroot
      exact Complex.ofReal_eq_zero.mp hcast
    have hr_abs : 1 ≤ |r| := by simpa [Complex.norm_real, Real.norm_eq_abs] using hlam
    rcases le_or_gt 0 r with hr0 | hr0
    · have hr1 : 1 ≤ r := by rwa [abs_of_nonneg hr0] at hr_abs
      have h1 : 0 ≤ (r - 1) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (B + 2) * (r - 1) := mul_nonneg (by linarith) (sub_nonneg.mpr hr1)
      linarith [show (r - 1) ^ 2 + (B + 2) * (r - 1) + (1 + B + C) = r ^ 2 + B * r + C by ring]
    · have hrm1 : 1 ≤ -r := by rwa [abs_of_neg hr0] at hr_abs
      have h1 : 0 ≤ (-r - 1) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (2 - B) * (-r - 1) := mul_nonneg (by linarith) (sub_nonneg.mpr hrm1)
      linarith [show (-r - 1) ^ 2 + (2 - B) * (-r - 1) + (1 - B + C) = r ^ 2 + B * r + C by ring]
  · have him_eq := congrArg Complex.im hroot
    have hre_eq := congrArg Complex.re hroot
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.zero_im, zero_mul, add_zero, sq, Complex.add_re, Complex.mul_re,
      Complex.zero_re] at him_eq hre_eq
    have h2re : 2 * lam.re + B = 0 :=
      (mul_eq_zero.mp (by linarith : lam.im * (2 * lam.re + B) = 0)).resolve_left him
    have hnsq : Complex.normSq lam = C := by
      rw [Complex.normSq_apply]; nlinarith
    have hnorm_sq : ‖lam‖ ^ 2 = C := by rw [Complex.sq_norm, hnsq]
    nlinarith

private lemma jury_of_quadratic_no_ge_one {B C : ℝ}
    (hno : ∀ lam : ℂ, 1 ≤ ‖lam‖ → lam ^ 2 + (B : ℂ) * lam + (C : ℂ) ≠ 0) :
    C < 1 ∧ 0 < 1 + B + C ∧ 0 < 1 - B + C := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2 + B * t + C
  have hfcont : Continuous f := by fun_prop
  let M : ℝ := max 2 (|B| + |C| + 2)
  have hM2 : (2 : ℝ) ≤ M := le_max_left _ _
  have hMB : |B| + |C| + 2 ≤ M := le_max_right _ _
  have hBM : -(|B| * M) ≤ B * M := by
    have h := neg_abs_le (B * M)
    rwa [abs_mul, abs_of_nonneg (by linarith : 0 ≤ M)] at h
  have hC_ge : -|C| ≤ C := neg_abs_le C
  have hM_mul : M * (|B| + |C| + 2) ≤ M ^ 2 := by nlinarith
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hP1 : 0 < 1 + B + C := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hno 1 (by simp) (by
        rw [show (1 : ℂ) ^ 2 + (B : ℂ) * 1 + (C : ℂ) = ((1 + B + C : ℝ) : ℂ) by
          push_cast; ring, heq, Complex.ofReal_zero])
    · have hMpos : 0 < f M := by dsimp [f]; nlinarith
      obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc (by linarith : (1 : ℝ) ≤ M)
        hfcont.continuousOn ⟨by dsimp [f]; linarith, hMpos.le⟩
      exact hno (r : ℂ)
        (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])]; exact hr.1)
        (by rw [show (r : ℂ) ^ 2 + (B : ℂ) * r + C = ((f r : ℝ) : ℂ) by
          dsimp [f]; push_cast; ring, hfr, Complex.ofReal_zero])
  have hPm1 : 0 < 1 - B + C := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hno (-1) (by simp) (by
        rw [show (-1 : ℂ) ^ 2 + (B : ℂ) * (-1) + (C : ℂ) = ((1 - B + C : ℝ) : ℂ) by
          push_cast; ring, heq, Complex.ofReal_zero])
    · have hBmM : -(|B| * M) ≤ B * (-M) := by
        have h := neg_abs_le (B * (-M))
        rwa [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ M)] at h
      have hMpos : 0 < f (-M) := by dsimp [f]; nlinarith
      obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' (by linarith : -M ≤ -1)
        hfcont.continuousOn ⟨by dsimp [f]; linarith, hMpos.le⟩
      exact hno (r : ℂ)
        (by rw [Complex.norm_real, Real.norm_of_nonpos (by linarith [hr.2])]; linarith [hr.2])
        (by rw [show (r : ℂ) ^ 2 + (B : ℂ) * r + C = ((f r : ℝ) : ℂ) by
          dsimp [f]; push_cast; ring, hfr, Complex.ofReal_zero])
  have hC : C < 1 := by
    by_cases hdisc : B ^ 2 < 4 * C
    · let lam : ℂ := ⟨-B / 2, √(4 * C - B ^ 2) / 2⟩
      have him_sq : (√(4 * C - B ^ 2) / 2) ^ 2 = (4 * C - B ^ 2) / 4 := by
        rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
      have hnsq : Complex.normSq lam = C := by rw [Complex.normSq_apply]; dsimp [lam]; linarith
      have hroot : lam ^ 2 + (B : ℂ) * lam + (C : ℂ) = 0 := by
        apply Complex.ext
        · simp only [Complex.add_re, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.zero_re]
          dsimp [lam]; linarith
        · simp only [Complex.add_im, sq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, Complex.zero_im]
          dsimp [lam]; ring
      by_contra! hC1
      exact hno lam
        (le_of_sq_le_sq (by rw [one_pow, Complex.sq_norm, hnsq]; exact hC1) (norm_nonneg lam))
        hroot
    · push Not at hdisc
      let d : ℝ := √(B ^ 2 - 4 * C)
      have hd : d ^ 2 = B ^ 2 - 4 * C := Real.sq_sqrt (by linarith)
      let r₁ : ℝ := (-B + d) / 2
      let r₂ : ℝ := (-B - d) / 2
      have hr₁ : f r₁ = 0 := calc
        f r₁ = (d ^ 2 - (B ^ 2 - 4 * C)) / 4 := by dsimp [f, r₁]; ring
        _ = 0 := by rw [hd]; ring
      have hr₂ : f r₂ = 0 := calc
        f r₂ = (d ^ 2 - (B ^ 2 - 4 * C)) / 4 := by dsimp [f, r₂]; ring
        _ = 0 := by rw [hd]; ring
      have hlt1 : |r₁| < 1 := by
        by_contra! hge
        exact hno (r₁ : ℂ) (by simpa [Complex.norm_real] using hge)
          (by rw [show (r₁ : ℂ) ^ 2 + (B : ℂ) * r₁ + C = ((f r₁ : ℝ) : ℂ) by
            dsimp [f]; push_cast; ring, hr₁, Complex.ofReal_zero])
      have hlt2 : |r₂| < 1 := by
        by_contra! hge
        exact hno (r₂ : ℂ) (by simpa [Complex.norm_real] using hge)
          (by rw [show (r₂ : ℂ) ^ 2 + (B : ℂ) * r₂ + C = ((f r₂ : ℝ) : ℂ) by
            dsimp [f]; push_cast; ring, hr₂, Complex.ofReal_zero])
      have hprod : r₁ * r₂ = C := calc
        r₁ * r₂ = (B ^ 2 - d ^ 2) / 4 := by dsimp [r₁, r₂]; ring
        _ = C := by rw [hd]; ring
      calc C ≤ |C| := le_abs_self C
        _ = |r₁| * |r₂| := by rw [← hprod, abs_mul]
        _ < 1 * 1 := mul_lt_mul_of_nonneg hlt1 hlt2 (abs_nonneg r₁) (abs_nonneg r₂)
        _ = 1 := mul_one 1
  exact ⟨hC, hP1, hPm1⟩

/-- **Schur-Cohn criterion for real monic quadratics**: `lam ^ 2 + B * lam + C` has no complex
root with `1 ≤ ‖lam‖` if and only if `C < 1`, `0 < 1 + B + C`, and `0 < 1 - B + C`. -/
theorem quadratic_roots_lt_one_iff {B C : ℝ} :
    (∀ lam : ℂ, 1 ≤ ‖lam‖ → lam ^ 2 + (B : ℂ) * lam + (C : ℂ) ≠ 0) ↔
      C < 1 ∧ 0 < 1 + B + C ∧ 0 < 1 - B + C :=
  ⟨jury_of_quadratic_no_ge_one,
    fun ⟨hC, h1, hm1⟩ _ hlam ↦ quadratic_no_ge_one_of_jury hC h1 hm1 hlam⟩

/-- **Theorem 2 algebraic core**: under `0 < ε₀`, `0 < ε₁ + 1`, `0 ≤ ε₂`, and `ε₀ < 1 + ε₂`,
the zero-delay reduced characteristic equation has no root `1 ≤ ‖lam‖` if and only if
`DelayFreeDomain ε₀ ε₁ ε₂`. -/
theorem reducedCharVal_zero_no_ge_one_iff_delayFree {ε₀ ε₁ ε₂ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁ + 1) (hε₂ : 0 ≤ ε₂) (hsum : ε₀ < 1 + ε₂) :
    (∀ lam : ℂ, 1 ≤ ‖lam‖ → reducedCharVal ε₀ ε₁ ε₂ 0 0 0 lam ≠ 0) ↔
      DelayFreeDomain ε₀ ε₁ ε₂ := by
  simp_rw [reducedCharVal_zero, neg_ne_zero]
  rw [quadratic_roots_lt_one_iff]
  constructor
  · rintro ⟨hC, -, hPm1⟩
    have hfactor : (1 - ε₂) * (1 - ε₁) = (1 - (ε₁ + ε₂) + (ε₁ * ε₂ - ε₀ * (ε₁ + 1))) +
        ε₀ * (ε₁ + 1) := by ring
    have hprod_pos : 0 < (1 - ε₂) * (1 - ε₁) := by linarith [mul_pos hε₀ hε₁]
    have hsum_pos : 0 < (1 - ε₁) + (1 - ε₂) := by linarith
    have h1m2 : 0 < 1 - ε₂ := by
      by_contra! hle
      have h1m1 : 1 - ε₁ < 0 := by nlinarith
      linarith
    have hden : 0 < 1 - ε₂ + ε₀ := by linarith
    refine ⟨by linarith, (lt_div_iff₀ hden).mpr ?_⟩
    linarith
  · intro hdom
    have ⟨hε₁_lt, _⟩ := remark1_ineq hε₀ hdom
    have h2 : ε₂ < 1 := hdom.1
    have hC : ε₁ * ε₂ - ε₀ * (ε₁ + 1) < 1 := by
      have hpos_prod : 0 < ε₀ * (ε₁ + 1) := mul_pos hε₀ hε₁
      have hle : ε₁ * ε₂ < 1 := by
        rcases le_or_gt ε₁ 0 with hneg | hpos
        · exact (mul_nonpos_of_nonpos_of_nonneg hneg hε₂).trans_lt zero_lt_one
        · nlinarith
      linarith
    have hP1 : 0 < 1 + (ε₁ + ε₂) + (ε₁ * ε₂ - ε₀ * (ε₁ + 1)) := by
      have hid : 1 + (ε₁ + ε₂) + (ε₁ * ε₂ - ε₀ * (ε₁ + 1)) =
          (ε₁ + 1) * (1 + ε₂ - ε₀) := by ring
      rw [hid]
      exact mul_pos hε₁ (sub_pos.mpr hsum)
    have hPm1 : 0 < 1 - (ε₁ + ε₂) + (ε₁ * ε₂ - ε₀ * (ε₁ + 1)) := by
      have hden : 0 < 1 - ε₂ + ε₀ := by linarith
      have hmul : ε₁ * (1 - ε₂ + ε₀) < 1 - ε₂ - ε₀ := (lt_div_iff₀ hden).mp hdom.2
      linarith
    exact ⟨hC, hP1, hPm1⟩

end SchurCohn

/-! ### 4. Unit-disk-and-exterior root exclusion (Theorems 3 & 4 core) -/

section RootExclusion

private lemma unit_add_ofReal_sq_norm {u : ℂ} (hu : ‖u‖ = 1) (ε : ℝ) :
    ‖u + (ε : ℂ)‖ ^ 2 = 2 * ε * u.re + ε ^ 2 + 1 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have husq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hu
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
    nlinarith
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  nlinarith

private lemma norm_add_real_ge_unit {ε : ℝ} (hε : |ε| < 1) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖z / ‖z‖ + (ε : ℂ)‖ ≤ ‖z + (ε : ℂ)‖ := by
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz
  let u : ℂ := z / ‖z‖
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz_pos, div_self hz_pos.ne']
  have hzu : z = (‖z‖ : ℂ) * u := by
    dsimp [u]
    have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
    field_simp [hne]
  have hnsq_z : ‖z + (ε : ℂ)‖ ^ 2 = ‖z‖ ^ 2 + 2 * ‖z‖ * ε * u.re + ε ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (z + (ε : ℂ)).re = ‖z‖ * u.re + ε := by conv_lhs => rw [hzu]; simp
    have him : (z + (ε : ℂ)).im = ‖z‖ * u.im := by conv_lhs => rw [hzu]; simp
    have husq : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hu_norm
      rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
      nlinarith
    rw [hre, him]
    nlinarith
  have h1 : -1 < ε * u.re := by
    have habs : |ε * u.re| ≤ |ε| * 1 :=
      (abs_mul ε u.re).le.trans
        (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm u).trans_eq hu_norm) (abs_nonneg ε))
    linarith [neg_abs_le (ε * u.re)]
  have hfactor : ‖z + (ε : ℂ)‖ ^ 2 - ‖u + (ε : ℂ)‖ ^ 2 =
      (‖z‖ - 1) * (‖z‖ + 1 + 2 * ε * u.re) := by
    rw [hnsq_z, unit_add_ofReal_sq_norm hu_norm ε]; ring
  exact le_of_sq_le_sq
    (by linarith [mul_nonneg (sub_nonneg.mpr hz) (by linarith : 0 ≤ ‖z‖ + 1 + 2 * ε * u.re)])
    (norm_nonneg _)

/-- **Theorem 3 algebraic core**: when `τ₂ = 0`, under `0 < ε₀`, `0 < ε₁ + 1`, `0 ≤ ε₂`,
`ε₀ < 1 + ε₂`, and `DelayFreeDomain ε₀ ε₁ ε₂`, `reducedCharVal` has no root `1 ≤ ‖lam‖` for any
`τ₀, τ₁ : ℕ`. -/
theorem reducedCharVal_tau2_zero_ne_zero {ε₀ ε₁ ε₂ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁ + 1) (hε₂ : 0 ≤ ε₂) (hsum : ε₀ < 1 + ε₂)
    (hdom : DelayFreeDomain ε₀ ε₁ ε₂) (τ₀ τ₁ : ℕ) {lam : ℂ} (hlam : 1 ≤ ‖lam‖) :
    reducedCharVal ε₀ ε₁ ε₂ τ₀ τ₁ 0 lam ≠ 0 := by
  have ⟨hε₁_lt, hrem1⟩ := remark1_ineq hε₀ hdom
  have hε₂_lt : ε₂ < 1 := hdom.1
  have habs1 : |ε₁| < 1 := abs_lt.mpr ⟨by linarith, hε₁_lt⟩
  have habs2 : |ε₂| < 1 := abs_lt.mpr ⟨by linarith, hε₂_lt⟩
  let u : ℂ := lam / ‖lam‖
  have hu_norm : ‖u‖ = 1 := by
    have hpos : 0 < ‖lam‖ := zero_lt_one.trans_le hlam
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_self hpos.ne']
  have h1 : ‖u + (ε₁ : ℂ)‖ ≤ ‖lam + (ε₁ : ℂ)‖ := norm_add_real_ge_unit habs1 hlam
  have h2 : ‖u + (ε₂ : ℂ)‖ ≤ ‖lam + (ε₂ : ℂ)‖ := norm_add_real_ge_unit habs2 hlam
  let c : ℝ := u.re
  have hc_lo : -1 ≤ c := by
    have := neg_abs_le u.re
    linarith [(Complex.abs_re_le_norm u).trans_eq hu_norm]
  have hc_hi : c ≤ 1 := (Complex.abs_re_le_norm u).trans_eq hu_norm |> le_trans (le_abs_self _)
  have hu_sq1 : ‖u + (ε₁ : ℂ)‖ ^ 2 = 2 * ε₁ * c + ε₁ ^ 2 + 1 := unit_add_ofReal_sq_norm hu_norm ε₁
  have hu_sq2 : ‖u + (ε₂ : ℂ)‖ ^ 2 = 2 * ε₂ * c + ε₂ ^ 2 + 1 := unit_add_ofReal_sq_norm hu_norm ε₂
  have hP_m1 : (ε₀ * (ε₁ + 1)) ^ 2 < (-2 * ε₁ + ε₁ ^ 2 + 1) * (-2 * ε₂ + ε₂ ^ 2 + 1) := by
    rw [show -2 * ε₁ + ε₁ ^ 2 + 1 = (1 - ε₁) ^ 2 by ring,
      show -2 * ε₂ + ε₂ ^ 2 + 1 = (1 - ε₂) ^ 2 by ring, ← mul_pow]
    exact sq_lt_sq'
      (by linarith [mul_pos hε₀ hε₁, mul_pos (sub_pos.mpr hε₁_lt) (sub_pos.mpr hε₂_lt)]) hrem1
  have hP_p1 : (ε₀ * (ε₁ + 1)) ^ 2 < (2 * ε₁ + ε₁ ^ 2 + 1) * (2 * ε₂ + ε₂ ^ 2 + 1) := by
    rw [show 2 * ε₁ + ε₁ ^ 2 + 1 = (1 + ε₁) ^ 2 by ring,
      show 2 * ε₂ + ε₂ ^ 2 + 1 = (1 + ε₂) ^ 2 by ring, ← mul_pow]
    exact sq_lt_sq' (by linarith [mul_pos hε₀ hε₁, mul_pos hε₁ (by linarith : 0 < 1 + ε₂)])
      (by nlinarith)
  have hP_c : (ε₀ * (ε₁ + 1)) ^ 2 < (2 * ε₁ * c + ε₁ ^ 2 + 1) * (2 * ε₂ * c + ε₂ ^ 2 + 1) := by
    rcases le_or_gt 0 ε₁ with hε₁_nn | hε₁_neg
    · exact hP_m1.trans_le (mul_le_mul (by nlinarith) (by nlinarith)
        (by nlinarith [sq_nonneg (1 - ε₂)]) (by nlinarith [sq_nonneg (1 - ε₁)]))
    · let f : ℝ → ℝ := fun x ↦ (2 * ε₁ * x + ε₁ ^ 2 + 1) * (2 * ε₂ * x + ε₂ ^ 2 + 1)
      have hident : f c = ((1 - c) / 2) * f (-1) + ((1 + c) / 2) * f 1 +
          (-4 * ε₁ * ε₂) * (1 - c ^ 2) := by dsimp [f]; ring
      have hc1 : 0 ≤ (1 - c) / 2 := by linarith
      have hc2 : 0 ≤ (1 + c) / 2 := by linarith
      have hconc : 0 ≤ (-4 * ε₁ * ε₂) * (1 - c ^ 2) :=
        mul_nonneg (mul_nonneg (by linarith) hε₂) (by nlinarith [sq_nonneg c])
      have hmin : min (f (-1)) (f 1) ≤ ((1 - c) / 2) * f (-1) + ((1 + c) / 2) * f 1 := by
        calc min (f (-1)) (f 1)
            = ((1 - c) / 2 + (1 + c) / 2) * min (f (-1)) (f 1) := by ring
          _ ≤ ((1 - c) / 2) * f (-1) + ((1 + c) / 2) * f 1 := by
              rw [add_mul]
              exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hc1)
                (mul_le_mul_of_nonneg_left (min_le_right _ _) hc2)
      have hlt_min : (ε₀ * (ε₁ + 1)) ^ 2 < min (f (-1)) (f 1) :=
        lt_min (by simpa [f] using hP_m1) (by simpa [f] using hP_p1)
      dsimp [f] at hident
      linarith
  have hprod_lt : ε₀ * (ε₁ + 1) < ‖lam + (ε₁ : ℂ)‖ * ‖lam + (ε₂ : ℂ)‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    have hsq_u : (‖u + (ε₁ : ℂ)‖ * ‖u + (ε₂ : ℂ)‖) ^ 2 =
        (2 * ε₁ * c + ε₁ ^ 2 + 1) * (2 * ε₂ * c + ε₂ ^ 2 + 1) := by rw [mul_pow, hu_sq1, hu_sq2]
    have hsq_le := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)) 2
    linarith
  intro h0
  rw [reducedCharVal_def] at h0
  simp only [CharP.cast_eq_zero, neg_zero, zpow_zero, mul_one] at h0
  have hnorm_eq := congrArg norm (sub_eq_zero.mp h0)
  rw [norm_mul, norm_mul, norm_mul, norm_zpow,
    show ‖(ε₀ : ℂ)‖ = ε₀ by rw [Complex.norm_real, Real.norm_of_nonneg hε₀.le],
    show ‖(ε₁ : ℂ) + 1‖ = ε₁ + 1 by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg hε₁.le]] at hnorm_eq
  have hzpow_le : ‖lam‖ ^ (-((τ₀ + τ₁ : ℕ) : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hlam)
  have hle_rhs : ε₀ * (ε₁ + 1) * ‖lam‖ ^ (-((τ₀ + τ₁ : ℕ) : ℤ)) ≤ ε₀ * (ε₁ + 1) :=
    mul_le_of_le_one_right (mul_nonneg hε₀.le hε₁.le) hzpow_le
  linarith

private lemma real_root_lower_bound {ε : ℝ} {z : ℂ} {μ : ℝ}
    (hε : |ε| < 1) (hz : 1 ≤ ‖z‖) (hre : (z + (ε : ℂ)).re = μ * ‖z + (ε : ℂ)‖) :
    ε * μ + √(ε ^ 2 * μ ^ 2 + 1 - ε ^ 2) ≤ ‖z + (ε : ℂ)‖ := by
  let u : ℂ := z + (ε : ℂ)
  have hu_re : u.re = μ * ‖u‖ := by simpa [u] using hre
  have hnsq : ‖z‖ ^ 2 = ‖u‖ ^ 2 - 2 * ε * u.re + ε ^ 2 := by
    rw [show z = u - (ε : ℂ) by ring, Complex.sq_norm, Complex.normSq_apply,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  rw [hu_re] at hnsq
  have hdisc_nn : 0 ≤ ε ^ 2 * μ ^ 2 + 1 - ε ^ 2 := by nlinarith [abs_lt.mp hε, sq_nonneg (ε * μ)]
  have hquad_ge : ‖z‖ ^ 2 ≥ 1 := one_le_pow₀ hz
  have hsq_eq : (‖u‖ - ε * μ) ^ 2 = ε ^ 2 * μ ^ 2 + ‖z‖ ^ 2 - ε ^ 2 := by linarith
  have hpos_diff : 0 < ‖u‖ - ε * μ := by
    by_contra! hle
    have hneg_sq : (‖u‖ - ε * μ) ^ 2 ≤ (ε * μ) ^ 2 := by nlinarith [norm_nonneg u]
    nlinarith [abs_lt.mp hε]
  have hsq_ge : (√(ε ^ 2 * μ ^ 2 + 1 - ε ^ 2)) ^ 2 ≤ (‖u‖ - ε * μ) ^ 2 := by
    rw [Real.sq_sqrt hdisc_nn, hsq_eq]; linarith
  linarith [le_of_sq_le_sq hsq_ge hpos_diff.le]

private lemma cauchy_formula_monotone_bound {ε₁ ε₂ μ : ℝ}
    (h1 : |ε₁| < 1) (h2 : |ε₂| < 1) (hμlo : -1 ≤ μ) (hμhi : μ ≤ 1) :
    min ((1 - ε₁) * (1 - ε₂)) ((1 + ε₁) * (1 + ε₂)) ≤
      (ε₁ * μ + √(ε₁ ^ 2 * μ ^ 2 + 1 - ε₁ ^ 2)) *
        (ε₂ * μ + √(ε₂ ^ 2 * μ ^ 2 + 1 - ε₂ ^ 2)) := by
  let g : ℝ → ℝ → ℝ := fun e x ↦ e * x + √(e ^ 2 * x ^ 2 + 1 - e ^ 2)
  have hg_pos : ∀ e x : ℝ, |e| < 1 → -1 ≤ x → x ≤ 1 → 0 < g e x := fun e x he hx1 hx2 ↦ by
    dsimp [g]
    have hex : (e * x) ^ 2 < e ^ 2 * x ^ 2 + 1 - e ^ 2 := by nlinarith [abs_lt.mp he]
    have hlt : |e * x| < √(e ^ 2 * x ^ 2 + 1 - e ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by rwa [sq_abs])
    linarith [neg_abs_le (e * x)]
  have hg_deriv : ∀ e x : ℝ, |e| < 1 →
      HasDerivAt (fun t ↦ g e t) (e * g e x / √(e ^ 2 * x ^ 2 + 1 - e ^ 2)) x := fun e x he ↦ by
    have hinner_pos : 0 < e ^ 2 * x ^ 2 + 1 - e ^ 2 := by
      nlinarith [sq_nonneg x, sq_nonneg e, abs_lt.mp he]
    have h1d : HasDerivAt (fun t ↦ e * t) e x := by simpa using (hasDerivAt_id x).const_mul e
    have hpoly : HasDerivAt (fun t ↦ e ^ 2 * t ^ 2 + 1 - e ^ 2) (2 * e ^ 2 * x) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      exact (((hsq.const_mul (e ^ 2)).add_const 1).sub_const (e ^ 2)).congr_deriv (by ring)
    refine (h1d.add (hpoly.sqrt hinner_pos.ne')).congr_deriv ?_
    dsimp [g]
    field_simp [hinner_pos.ne', (Real.sqrt_pos.mpr hinner_pos).ne']
    ring
  let h : ℝ → ℝ := fun x ↦ g ε₁ x * g ε₂ x
  have hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt h (h x * (ε₁ / √(ε₁ ^ 2 * x ^ 2 + 1 - ε₁ ^ 2) +
        ε₂ / √(ε₂ ^ 2 * x ^ 2 + 1 - ε₂ ^ 2))) x := fun x _ ↦ by
    have hp1 : 0 < √(ε₁ ^ 2 * x ^ 2 + 1 - ε₁ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (ε₁ * x), abs_lt.mp h1])
    have hp2 : 0 < √(ε₂ ^ 2 * x ^ 2 + 1 - ε₂ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (ε₂ * x), abs_lt.mp h2])
    refine ((hg_deriv ε₁ x h1).mul (hg_deriv ε₂ x h2)).congr_deriv ?_
    dsimp [h]
    field_simp [hp1.ne', hp2.ne']
  have hs_le : ∀ a b x : ℝ, 0 ≤ a → a ≤ b → b < 1 → -1 ≤ x → x ≤ 1 →
      a / √(a ^ 2 * x ^ 2 + 1 - a ^ 2) ≤ b / √(b ^ 2 * x ^ 2 + 1 - b ^ 2) := by
    intro a b x ha hab hb hx1 hx2
    have hpa : 0 < a ^ 2 * x ^ 2 + 1 - a ^ 2 := by nlinarith [sq_nonneg (a * x)]
    have hpb : 0 < b ^ 2 * x ^ 2 + 1 - b ^ 2 := by nlinarith [sq_nonneg (b * x)]
    refine le_of_sq_le_sq ?_ (div_nonneg (ha.trans hab) (Real.sqrt_nonneg _))
    rw [div_pow, div_pow, Real.sq_sqrt hpa.le, Real.sq_sqrt hpb.le, div_le_div_iff₀ hpa hpb]
    nlinarith [mul_nonneg (by nlinarith : 0 ≤ 1 - x ^ 2)
      (sub_nonneg.mpr (sq_le_sq' (by linarith) hab)),
      show a ^ 2 * (b ^ 2 * x ^ 2 + 1 - b ^ 2) =
        a ^ 2 * b ^ 2 * x ^ 2 + a ^ 2 * (1 - b ^ 2) by ring,
      show b ^ 2 * (a ^ 2 * x ^ 2 + 1 - a ^ 2) =
        a ^ 2 * b ^ 2 * x ^ 2 + b ^ 2 * (1 - a ^ 2) by ring,
      show b ^ 2 * (1 - a ^ 2) - a ^ 2 * (1 - b ^ 2) = (b - a) * (b + a) by ring]
  rcases le_or_gt 0 (ε₁ + ε₂) with hsum_nn | hsum_neg
  · have hmono : MonotoneOn h (Set.Icc (-1) 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-1) 1)
        (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
      have hx' := interior_subset hx
      refine mul_nonneg (mul_pos (hg_pos ε₁ x h1 hx'.1 hx'.2)
        (hg_pos ε₂ x h2 hx'.1 hx'.2)).le ?_
      rcases le_or_gt 0 ε₁ with h1nn | h1neg
      · rcases le_or_gt 0 ε₂ with h2_pos | h2_neg
        · positivity
        · have hcmp := hs_le (-ε₂) ε₁ x (by linarith) (by linarith) (abs_lt.mp h1).2 hx'.1 hx'.2
          rw [neg_sq, neg_div] at hcmp; linarith
      · have hcmp := hs_le (-ε₁) ε₂ x (by linarith) (by linarith) (abs_lt.mp h2).2 hx'.1 hx'.2
        rw [neg_sq, neg_div] at hcmp; linarith
    have hle := hmono (by constructor <;> norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1) ⟨hμlo, hμhi⟩ hμlo
    have hm1 : h (-1) = (1 - ε₁) * (1 - ε₂) := by
      dsimp [h, g]
      rw [show ε₁ ^ 2 * (-1) ^ 2 + 1 - ε₁ ^ 2 = 1 by ring,
        show ε₂ ^ 2 * (-1) ^ 2 + 1 - ε₂ ^ 2 = 1 by ring, Real.sqrt_one]; ring
    exact (min_le_left _ _).trans (hm1 ▸ hle)
  · have hanti : AntitoneOn h (Set.Icc (-1) 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (-1) 1)
        (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
      have hx' := interior_subset hx
      refine mul_nonpos_of_nonneg_of_nonpos
        (mul_pos (hg_pos ε₁ x h1 hx'.1 hx'.2) (hg_pos ε₂ x h2 hx'.1 hx'.2)).le ?_
      rcases le_or_gt ε₁ 0 with h1np | h1pos
      · rcases le_or_gt ε₂ 0 with h2np | h2pos
        · exact add_nonpos (div_nonpos_of_nonpos_of_nonneg h1np (Real.sqrt_nonneg _))
            (div_nonpos_of_nonpos_of_nonneg h2np (Real.sqrt_nonneg _))
        · have hcmp :=
            hs_le ε₂ (-ε₁) x h2pos.le (by linarith) (by linarith [abs_lt.mp h1]) hx'.1 hx'.2
          rw [neg_sq, neg_div] at hcmp; linarith
      · have hcmp :=
          hs_le ε₁ (-ε₂) x h1pos.le (by linarith) (by linarith [abs_lt.mp h2]) hx'.1 hx'.2
        rw [neg_sq, neg_div] at hcmp; linarith
    have hle := hanti ⟨hμlo, hμhi⟩ (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1) hμhi
    have hp1 : h 1 = (1 + ε₁) * (1 + ε₂) := by
      dsimp [h, g]
      rw [show ε₁ ^ 2 * (1 : ℝ) ^ 2 + 1 - ε₁ ^ 2 = 1 by ring,
        show ε₂ ^ 2 * (1 : ℝ) ^ 2 + 1 - ε₂ ^ 2 = 1 by ring, Real.sqrt_one]; ring
    exact (min_le_right _ _).trans (hp1 ▸ hle)

/-- **Theorem 4 algebraic core**: when `τ₀ + τ₁ = τ₂`, under `0 < ε₀`, `0 < ε₁ + 1`, `0 ≤ ε₂`,
`ε₀ < 1 + ε₂`, and `DelayFreeDomain ε₀ ε₁ ε₂`, `reducedCharVal` has no root `1 ≤ ‖lam‖`. -/
theorem reducedCharVal_equal_delays_ne_zero {ε₀ ε₁ ε₂ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁ + 1) (hε₂ : 0 ≤ ε₂) (hsum : ε₀ < 1 + ε₂)
    (hdom : DelayFreeDomain ε₀ ε₁ ε₂) {τ₀ τ₁ τ₂ : ℕ} (htau : τ₀ + τ₁ = τ₂)
    {lam : ℂ} (hlam : 1 ≤ ‖lam‖) :
    reducedCharVal ε₀ ε₁ ε₂ τ₀ τ₁ τ₂ lam ≠ 0 := by
  have ⟨hε₁_lt, hrem1⟩ := remark1_ineq hε₀ hdom
  have hε₂_lt : ε₂ < 1 := hdom.1
  have habs1 : |ε₁| < 1 := abs_lt.mpr ⟨by linarith, hε₁_lt⟩
  have habs2 : |ε₂| < 1 := abs_lt.mpr ⟨by linarith, hε₂_lt⟩
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by simp [h0] at hlam; linarith
  intro h0
  rw [reducedCharVal_def] at h0
  have heq : (lam + (ε₁ : ℂ)) * (lam ^ (τ₂ + 1) + (ε₂ : ℂ)) = (ε₀ : ℂ) * ((ε₁ : ℂ) + 1) := by
    have hm := congrArg (· * lam ^ (τ₂ : ℤ)) (sub_eq_zero.mp h0).symm
    have hexp1 : lam ^ (-((τ₀ + τ₁ : ℕ) : ℤ)) * lam ^ (τ₂ : ℤ) = 1 := by
      rw [htau, ← zpow_add₀ hlam_ne, neg_add_cancel, zpow_zero]
    have hexp2 : lam ^ (-(τ₂ : ℤ)) * lam ^ (τ₂ : ℤ) = 1 := by
      rw [← zpow_add₀ hlam_ne, neg_add_cancel, zpow_zero]
    calc (lam + (ε₁ : ℂ)) * (lam ^ (τ₂ + 1) + (ε₂ : ℂ))
        = (lam + (ε₁ : ℂ)) * ((lam + (ε₂ : ℂ) * lam ^ (-(τ₂ : ℤ))) * lam ^ (τ₂ : ℤ)) := by
          congr 1; rw [add_mul, mul_assoc, hexp2, mul_one, zpow_natCast, pow_succ']
      _ = (lam + (ε₁ : ℂ)) * (lam + (ε₂ : ℂ) * lam ^ (-(τ₂ : ℤ))) * lam ^ (τ₂ : ℤ) := by ring
      _ = (ε₀ : ℂ) * ((ε₁ : ℂ) + 1) * lam ^ (-((τ₀ + τ₁ : ℕ) : ℤ)) * lam ^ (τ₂ : ℤ) := hm
      _ = (ε₀ : ℂ) * ((ε₁ : ℂ) + 1) * (lam ^ (-((τ₀ + τ₁ : ℕ) : ℤ)) * lam ^ (τ₂ : ℤ)) := by ring
      _ = (ε₀ : ℂ) * ((ε₁ : ℂ) + 1) := by rw [hexp1, mul_one]
  have hrhs_pos : 0 < ε₀ * (ε₁ + 1) := mul_pos hε₀ hε₁
  have hrhs_lt_p1 : ε₀ * (ε₁ + 1) < (1 + ε₁) * (1 + ε₂) := by nlinarith
  have hrhs_lt_min : ε₀ * (ε₁ + 1) < min ((1 - ε₁) * (1 - ε₂)) ((1 + ε₁) * (1 + ε₂)) :=
    lt_min hrem1 hrhs_lt_p1
  by_cases him : lam.im = 0
  · let r : ℝ := lam.re
    have hlam_eq : lam = (r : ℂ) := Complex.ext rfl him
    have hr_abs : 1 ≤ |r| := by simpa [hlam_eq, Complex.norm_real] using hlam
    have hnorm_eq := congrArg norm heq
    rw [norm_mul, hlam_eq] at hnorm_eq
    have h1_eq : ‖(r : ℂ) + (ε₁ : ℂ)‖ = |r + ε₁| := by
      rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    have h2_eq : ‖(r : ℂ) ^ (τ₂ + 1) + (ε₂ : ℂ)‖ = |r ^ (τ₂ + 1) + ε₂| := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    have hrhs_norm : ‖(ε₀ : ℂ) * ((ε₁ : ℂ) + 1)‖ = ε₀ * (ε₁ + 1) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg hrhs_pos.le]
    rw [h1_eq, h2_eq, hrhs_norm] at hnorm_eq
    rcases le_or_gt 0 r with hr0 | hr0
    · have hr1 : 1 ≤ r := by rwa [abs_of_nonneg hr0] at hr_abs
      have hp1 : 1 ≤ r ^ (τ₂ + 1) := one_le_pow₀ hr1
      have h1_ge : 1 + ε₁ ≤ |r + ε₁| := by rw [abs_of_nonneg (by linarith)]; linarith
      have h2_ge : 1 + ε₂ ≤ |r ^ (τ₂ + 1) + ε₂| := by rw [abs_of_nonneg (by linarith)]; linarith
      have hprod_ge : (1 + ε₁) * (1 + ε₂) ≤ |r + ε₁| * |r ^ (τ₂ + 1) + ε₂| :=
        mul_le_mul h1_ge h2_ge (by linarith) (abs_nonneg _)
      linarith
    · have hrm1 : 1 ≤ -r := by rwa [abs_of_neg hr0] at hr_abs
      have h1_ge : 1 - ε₁ ≤ |r + ε₁| := by rw [abs_of_neg (by linarith)]; linarith
      have hpow_abs : 1 ≤ |r ^ (τ₂ + 1)| := by rw [abs_pow]; exact one_le_pow₀ hr_abs
      have h2_ge : 1 - ε₂ ≤ |r ^ (τ₂ + 1) + ε₂| := by
        rcases le_or_gt 0 (r ^ (τ₂ + 1)) with hp0 | hp0
        · have hp1 : 1 ≤ r ^ (τ₂ + 1) := by rwa [abs_of_nonneg hp0] at hpow_abs
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hpm1 : 1 ≤ -(r ^ (τ₂ + 1)) := by rwa [abs_of_neg hp0] at hpow_abs
          rw [abs_of_neg (by linarith)]; linarith
      have hprod_ge : (1 - ε₁) * (1 - ε₂) ≤ |r + ε₁| * |r ^ (τ₂ + 1) + ε₂| :=
        mul_le_mul h1_ge h2_ge (sub_pos.mpr hε₂_lt).le (abs_nonneg _)
      linarith
  · let u : ℂ := lam + (ε₁ : ℂ)
    let v : ℂ := lam ^ (τ₂ + 1) + (ε₂ : ℂ)
    have hu_ne : u ≠ 0 := fun h0 ↦ him (by simpa [u] using congrArg Complex.im h0)
    have huv : u * v = ((ε₀ * (ε₁ + 1) : ℝ) : ℂ) := by simpa [u, v] using heq
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      rw [hv0, mul_zero] at huv
      have : ε₀ * (ε₁ + 1) = 0 := by simpa using (congrArg Complex.re huv).symm
      linarith
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hv_conj : v = ((ε₀ * (ε₁ + 1) / Complex.normSq u : ℝ) : ℂ) * star u := by
      have hc : ((ε₀ * (ε₁ + 1) / Complex.normSq u : ℝ) : ℂ) =
          ((ε₀ * (ε₁ + 1) : ℝ) : ℂ) / ((Complex.normSq u : ℝ) : ℂ) := by push_cast; rfl
      calc v = u⁻¹ * (u * v) := by rw [← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]
        _ = (star u / ((Complex.normSq u : ℝ) : ℂ)) * ((ε₀ * (ε₁ + 1) : ℝ) : ℂ) := by
            rw [Complex.inv_def, huv, Complex.star_def]; push_cast; ring
        _ = ((ε₀ * (ε₁ + 1) / Complex.normSq u : ℝ) : ℂ) * star u := by rw [hc]; ring
    let μ : ℝ := u.re / ‖u‖
    have hμ_u : u.re = μ * ‖u‖ := by dsimp [μ]; field_simp [hu_norm_pos.ne']
    have hμ_v : v.re = μ * ‖v‖ := by
      let c : ℝ := ε₀ * (ε₁ + 1) / Complex.normSq u
      have hc_pos : 0 < c := div_pos hrhs_pos (Complex.normSq_pos.mpr hu_ne)
      have hv_re : v.re = c * u.re := by simpa [c] using congrArg Complex.re hv_conj
      have hv_norm : ‖v‖ = c * ‖u‖ := by
        rw [hv_conj, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
          Complex.star_def, Complex.norm_conj]
      rw [hv_re, hv_norm, hμ_u]; ring
    have hμ_lo : -1 ≤ μ := by
      rw [le_div_iff₀ hu_norm_pos, neg_one_mul]
      linarith [neg_abs_le u.re, Complex.abs_re_le_norm u]
    have hμ_hi : μ ≤ 1 := by
      rw [div_le_iff₀ hu_norm_pos, one_mul]
      exact (le_abs_self u.re).trans (Complex.abs_re_le_norm u)
    have hbound_u := real_root_lower_bound habs1 hlam hμ_u
    have hbound_v := real_root_lower_bound habs2 (by rw [norm_pow]; exact one_le_pow₀ hlam) hμ_v
    have hbound_prod := cauchy_formula_monotone_bound habs1 habs2 hμ_lo hμ_hi
    have hv_lower_pos : 0 ≤ ε₂ * μ + √(ε₂ ^ 2 * μ ^ 2 + 1 - ε₂ ^ 2) := by
      have hex : (ε₂ * μ) ^ 2 ≤ ε₂ ^ 2 * μ ^ 2 + 1 - ε₂ ^ 2 := by nlinarith [abs_lt.mp habs2]
      have hsqrt : |ε₂ * μ| ≤ √(ε₂ ^ 2 * μ ^ 2 + 1 - ε₂ ^ 2) :=
        Real.le_sqrt_of_sq_le (by rwa [sq_abs])
      linarith [neg_abs_le (ε₂ * μ), hsqrt]
    have hnorm_uv : ‖u‖ * ‖v‖ = ε₀ * (ε₁ + 1) := by
      have := congrArg norm huv
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrhs_pos.le] at this
    have hprod_le : min ((1 - ε₁) * (1 - ε₂)) ((1 + ε₁) * (1 + ε₂)) ≤ ‖u‖ * ‖v‖ :=
      hbound_prod.trans (mul_le_mul hbound_u hbound_v hv_lower_pos (norm_nonneg u))
    linarith

/-- Whenever `ε₂ + ε₀ ≤ 1` in addition to `ε₀ < 1 + ε₂` and `DelayFreeDomain ε₀ ε₁ ε₂`,
`reducedCharVal` has no root `1 ≤ ‖lam‖` for **arbitrary** delays `(τ₀, τ₁, τ₂)`. -/
theorem reducedCharVal_ne_zero_of_add_le_one {ε₀ ε₁ ε₂ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁ + 1) (hε₂ : 0 ≤ ε₂) (hsum : ε₀ < 1 + ε₂) (hadd : ε₂ + ε₀ ≤ 1)
    (hdom : DelayFreeDomain ε₀ ε₁ ε₂) (τ₀ τ₁ τ₂ : ℕ) {lam : ℂ} (hlam : 1 ≤ ‖lam‖) :
    reducedCharVal ε₀ ε₁ ε₂ τ₀ τ₁ τ₂ lam ≠ 0 := by
  have ⟨hε₁_lt, hrem1⟩ := remark1_ineq hε₀ hdom
  have hε₂_lt : ε₂ < 1 := hdom.1
  have h1 : 1 - |ε₁| ≤ ‖lam + (ε₁ : ℂ)‖ := by
    calc 1 - |ε₁| ≤ ‖lam‖ - ‖-(ε₁ : ℂ)‖ := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using sub_le_sub_right hlam |(ε₁ : ℝ)|
      _ ≤ ‖lam - (-(ε₁ : ℂ))‖ := norm_sub_norm_le _ _
      _ = ‖lam + (ε₁ : ℂ)‖ := by ring_nf
  have hpow : ‖(ε₂ : ℂ) * lam ^ (-(τ₂ : ℤ))‖ ≤ ε₂ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε₂, norm_zpow, zpow_neg, zpow_natCast]
    exact mul_le_of_le_one_right hε₂ (inv_le_one_of_one_le₀ (one_le_pow₀ hlam))
  have h2 : 1 - ε₂ ≤ ‖lam + (ε₂ : ℂ) * lam ^ (-(τ₂ : ℤ))‖ := by
    calc 1 - ε₂ ≤ ‖lam‖ - ‖-((ε₂ : ℂ) * lam ^ (-(τ₂ : ℤ)))‖ := by
          rw [norm_neg]; exact sub_le_sub hlam hpow
      _ ≤ ‖lam - (-((ε₂ : ℂ) * lam ^ (-(τ₂ : ℤ))))‖ := norm_sub_norm_le _ _
      _ = ‖lam + (ε₂ : ℂ) * lam ^ (-(τ₂ : ℤ))‖ := by ring_nf
  intro h0
  by_cases hlam1 : lam = 1
  · subst hlam1
    rw [reducedCharVal_def] at h0
    simp only [one_zpow, mul_one] at h0
    have hreal : ε₀ * (ε₁ + 1) - (1 + ε₁) * (1 + ε₂) = 0 := by
      have hcast : (((ε₀ * (ε₁ + 1) - (1 + ε₁) * (1 + ε₂) : ℝ) : ℂ)) = 0 := by
        push_cast; linear_combination h0
      exact Complex.ofReal_eq_zero.mp hcast
    nlinarith
  · have hprod_strict : ε₀ * (ε₁ + 1) <
        ‖lam + (ε₁ : ℂ)‖ * ‖lam + (ε₂ : ℂ) * lam ^ (-(τ₂ : ℤ))‖ := by
      rcases le_or_gt 0 ε₁ with hpos | hneg
      · have h1' : 1 - ε₁ ≤ ‖lam + (ε₁ : ℂ)‖ := by rwa [abs_of_nonneg hpos] at h1
        exact hrem1.trans_le (mul_le_mul h1' h2 (sub_pos.mpr hε₂_lt).le (norm_nonneg _))
      · have h1_strict : 1 + ε₁ < ‖lam + (ε₁ : ℂ)‖ := by
          have h1' : 1 + ε₁ ≤ ‖lam + (ε₁ : ℂ)‖ := by
            simpa [abs_of_neg hneg, sub_neg_eq_add] using h1
          refine lt_of_le_of_ne h1' fun heq_norm ↦ hlam1 ?_
          have hlam_le : ‖lam‖ ≤ 1 := by
            calc ‖lam‖ = ‖(lam + (ε₁ : ℂ)) - (ε₁ : ℂ)‖ := by ring_nf
              _ ≤ ‖lam + (ε₁ : ℂ)‖ + ‖(ε₁ : ℂ)‖ := norm_sub_le _ _
              _ = (1 + ε₁) + (-ε₁) := by
                  rw [← heq_norm, Complex.norm_real, Real.norm_of_nonpos hneg.le]
              _ = 1 := by ring
          have hre_le : lam.re ≤ 1 :=
            ((le_abs_self _).trans (Complex.abs_re_le_norm lam)).trans hlam_le
          have hnorm_sq : ‖lam + (ε₁ : ℂ)‖ ^ 2 = (1 + ε₁) ^ 2 := by rw [← heq_norm]
          rw [Complex.sq_norm, Complex.normSq_apply] at hnorm_sq
          simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
            add_zero] at hnorm_sq
          have hlam_sq : 1 ≤ lam.re ^ 2 + lam.im ^ 2 := by
            have hsq := sq_le_sq' (by linarith) hlam
            rwa [one_pow, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
          have hdiff : lam.re ^ 2 + lam.im ^ 2 - 1 = 2 * ε₁ * (1 - lam.re) := by nlinarith
          have h1m : 1 - lam.re = 0 := by nlinarith
          have hre_eq : lam.re = 1 := by linarith
          have him_sq : lam.im ^ 2 = 0 := by nlinarith
          exact Complex.ext hre_eq (sq_eq_zero_iff.mp him_sq)
        have hpos2 : 0 < 1 - ε₂ := sub_pos.mpr hε₂_lt
        have hle_lhs : ε₀ * (ε₁ + 1) ≤ (1 + ε₁) * (1 - ε₂) := by nlinarith
        have hmul1 : (1 + ε₁) * (1 - ε₂) < ‖lam + (ε₁ : ℂ)‖ * (1 - ε₂) :=
          mul_lt_mul_of_pos_right h1_strict hpos2
        have hmul2 : ‖lam + (ε₁ : ℂ)‖ * (1 - ε₂) ≤
            ‖lam + (ε₁ : ℂ)‖ * ‖lam + (ε₂ : ℂ) * lam ^ (-(τ₂ : ℤ))‖ :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        exact hle_lhs.trans_lt (hmul1.trans_le hmul2)
    rw [reducedCharVal_def] at h0
    have heq := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_mul, norm_mul, norm_mul, norm_zpow,
      show ‖(ε₀ : ℂ)‖ = ε₀ by rw [Complex.norm_real, Real.norm_of_nonneg hε₀.le],
      show ‖(ε₁ : ℂ) + 1‖ = ε₁ + 1 by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg hε₁.le]] at heq
    have hlam_pow_le : ‖lam‖ ^ (-((τ₀ + τ₁ : ℕ) : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hlam)
    have hlhs_le : ε₀ * (ε₁ + 1) * ‖lam‖ ^ (-((τ₀ + τ₁ : ℕ) : ℤ)) ≤ ε₀ * (ε₁ + 1) :=
      mul_le_of_le_one_right (mul_nonneg hε₀.le hε₁.le) hlam_pow_le
    linarith

end RootExclusion

/-! ### 5. Flip and Neimark-Sacker spectral characterizations -/

section Bifurcations

/-- Exact characterization of the flip eigenvalue `lam = -1` for `reducedCharVal`:
`reducedCharVal ε₀ ε₁ ε₂ τ₀ τ₁ τ₂ (-1) = 0` holds if and only if
`1 - ε₂ * (-1)^τ₂ + ε₀ * (-1)^(τ₀ + τ₁) ≠ 0` and
`ε₁ = (1 - ε₂ * (-1)^τ₂ - ε₀ * (-1)^(τ₀ + τ₁)) / (1 - ε₂ * (-1)^τ₂ + ε₀ * (-1)^(τ₀ + τ₁))`. -/
theorem reducedCharVal_neg_one_eq_zero_iff {ε₀ ε₁ ε₂ : ℝ} (hε₀ : 0 < ε₀) (τ₀ τ₁ τ₂ : ℕ) :
    reducedCharVal ε₀ ε₁ ε₂ τ₀ τ₁ τ₂ (-1) = 0 ↔
      (1 - ε₂ * (-1 : ℝ) ^ τ₂ + ε₀ * (-1 : ℝ) ^ (τ₀ + τ₁) ≠ 0 ∧
        ε₁ = (1 - ε₂ * (-1 : ℝ) ^ τ₂ - ε₀ * (-1 : ℝ) ^ (τ₀ + τ₁)) /
          (1 - ε₂ * (-1 : ℝ) ^ τ₂ + ε₀ * (-1 : ℝ) ^ (τ₀ + τ₁))) := by
  have hzpow : ∀ k : ℕ, ((-1 : ℂ) ^ (-(k : ℤ))) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := fun k ↦ by
    rw [zpow_neg, zpow_natCast]
    rcases Nat.even_or_odd k with hk | hk
    · simp [hk.neg_one_pow]
    · simp [hk.neg_one_pow]
  rw [reducedCharVal_def, hzpow (τ₀ + τ₁), hzpow τ₂]
  have hcomplex :
      ((ε₀ : ℂ) * ((ε₁ : ℂ) + 1) * (((-1 : ℝ) ^ (τ₀ + τ₁) : ℝ) : ℂ) -
          (-1 + (ε₁ : ℂ)) * (-1 + (ε₂ : ℂ) * (((-1 : ℝ) ^ τ₂ : ℝ) : ℂ)) = 0) ↔
        ε₁ * (1 - ε₂ * (-1 : ℝ) ^ τ₂ + ε₀ * (-1 : ℝ) ^ (τ₀ + τ₁)) =
          1 - ε₂ * (-1 : ℝ) ^ τ₂ - ε₀ * (-1 : ℝ) ^ (τ₀ + τ₁) := by
    have heq :
        ((ε₀ : ℂ) * ((ε₁ : ℂ) + 1) * (((-1 : ℝ) ^ (τ₀ + τ₁) : ℝ) : ℂ) -
            (-1 + (ε₁ : ℂ)) * (-1 + (ε₂ : ℂ) * (((-1 : ℝ) ^ τ₂ : ℝ) : ℂ))) =
          (((ε₀ * (ε₁ + 1) * (-1 : ℝ) ^ (τ₀ + τ₁) -
            (-1 + ε₁) * (-1 + ε₂ * (-1 : ℝ) ^ τ₂) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [heq, Complex.ofReal_eq_zero]
    constructor <;> intro h <;> linarith
  rw [hcomplex]
  let D : ℝ := 1 - ε₂ * (-1 : ℝ) ^ τ₂ + ε₀ * (-1 : ℝ) ^ (τ₀ + τ₁)
  let N : ℝ := 1 - ε₂ * (-1 : ℝ) ^ τ₂ - ε₀ * (-1 : ℝ) ^ (τ₀ + τ₁)
  change ε₁ * D = N ↔ D ≠ 0 ∧ ε₁ = N / D
  constructor
  · intro h
    have hD : D ≠ 0 := by
      intro hD0
      have hN0 : N = 0 := by rw [← h, hD0, mul_zero]
      have hpow_ne : ((-1 : ℝ) ^ (τ₀ + τ₁)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hdiff : D - N = 2 * ε₀ * (-1 : ℝ) ^ (τ₀ + τ₁) := by dsimp [D, N]; ring
      rw [hD0, hN0, sub_zero] at hdiff
      rcases mul_eq_zero.mp hdiff.symm with h20 | hpow0
      · linarith
      · exact hpow_ne hpow0
    exact ⟨hD, eq_div_of_mul_eq hD h⟩
  · rintro ⟨hD, rfl⟩
    exact div_mul_cancel₀ N hD

/-- Complex algebraic form of the Neimark-Sacker condition `\eqref{ec.epsilon1.NS}` for
`lam = Complex.exp (θ * I)` and `τ = τ₀ + τ₁`:
`reducedCharVal ε₀ ε₁ ε₂ τ₀ τ₁ τ₂ lam = 0` holds iff `(ε₁ : ℂ) * (ε₀ - H) = lam * H - ε₀`,
where `H = exp(τ θ I) * (exp(θ I) + ε₂ * exp(-τ₂ θ I))`. -/
theorem neimarkSacker_reducedCharVal_iff (ε₀ ε₁ ε₂ : ℝ) (τ₀ τ₁ τ₂ : ℕ) (θ : ℝ) :
    let lam : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let H : ℂ := Complex.exp ((((τ₀ + τ₁ : ℕ) : ℝ) : ℂ) * θ * Complex.I) *
      (lam + (ε₂ : ℂ) * Complex.exp (-((τ₂ : ℝ) : ℂ) * θ * Complex.I))
    reducedCharVal ε₀ ε₁ ε₂ τ₀ τ₁ τ₂ lam = 0 ↔
      (ε₁ : ℂ) * ((ε₀ : ℂ) - H) = lam * H - (ε₀ : ℂ) := by
  intro lam H
  have hlam_ne : lam ≠ 0 := Complex.exp_ne_zero _
  have hexp_tau_pos : lam ^ (τ₀ + τ₁) =
      Complex.exp ((((τ₀ + τ₁ : ℕ) : ℝ) : ℂ) * θ * Complex.I) := by
    dsimp [lam]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hexp_tau : lam ^ (-((τ₀ + τ₁ : ℕ) : ℤ)) =
      Complex.exp (-((((τ₀ + τ₁ : ℕ) : ℝ) : ℂ) * θ * Complex.I)) := by
    rw [zpow_neg, zpow_natCast, hexp_tau_pos, ← Complex.exp_neg]
  have hexp_tau2 : lam ^ (-(τ₂ : ℤ)) =
      Complex.exp (-((τ₂ : ℝ) : ℂ) * θ * Complex.I) := by
    dsimp [lam]; rw [zpow_neg, zpow_natCast, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1; ring
  rw [reducedCharVal_def, hexp_tau, hexp_tau2]
  have hmul : lam ^ (τ₀ + τ₁) ≠ 0 := pow_ne_zero _ hlam_ne
  calc (ε₀ : ℂ) * ((ε₁ : ℂ) + 1) * Complex.exp (-((((τ₀ + τ₁ : ℕ) : ℝ) : ℂ) * θ * Complex.I)) -
        (lam + (ε₁ : ℂ)) * (lam + (ε₂ : ℂ) * Complex.exp (-((τ₂ : ℝ) : ℂ) * θ * Complex.I)) = 0
      ↔ (lam ^ (τ₀ + τ₁)) *
          ((ε₀ : ℂ) * ((ε₁ : ℂ) + 1) *
            Complex.exp (-((((τ₀ + τ₁ : ℕ) : ℝ) : ℂ) * θ * Complex.I)) -
            (lam + (ε₁ : ℂ)) *
              (lam + (ε₂ : ℂ) * Complex.exp (-((τ₂ : ℝ) : ℂ) * θ * Complex.I))) = 0 :=
        ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left hmul⟩
    _ ↔ (ε₁ : ℂ) * ((ε₀ : ℂ) - H) = lam * H - (ε₀ : ℂ) := by
        have hid : lam ^ (τ₀ + τ₁) *
            Complex.exp (-((((τ₀ + τ₁ : ℕ) : ℝ) : ℂ) * θ * Complex.I)) = 1 := by
          rw [hexp_tau_pos, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        have hterm1 : lam ^ (τ₀ + τ₁) *
            ((ε₀ : ℂ) * ((ε₁ : ℂ) + 1) *
              Complex.exp (-((((τ₀ + τ₁ : ℕ) : ℝ) : ℂ) * θ * Complex.I))) =
            (ε₀ : ℂ) * ((ε₁ : ℂ) + 1) := by
          calc lam ^ (τ₀ + τ₁) *
                ((ε₀ : ℂ) * ((ε₁ : ℂ) + 1) *
                  Complex.exp (-((((τ₀ + τ₁ : ℕ) : ℝ) : ℂ) * θ * Complex.I)))
              = (ε₀ : ℂ) * ((ε₁ : ℂ) + 1) * (lam ^ (τ₀ + τ₁) *
                  Complex.exp (-((((τ₀ + τ₁ : ℕ) : ℝ) : ℂ) * θ * Complex.I))) := by ring
            _ = (ε₀ : ℂ) * ((ε₁ : ℂ) + 1) := by rw [hid, mul_one]
        have hLHS : lam ^ (τ₀ + τ₁) *
            ((ε₀ : ℂ) * ((ε₁ : ℂ) + 1) *
              Complex.exp (-((((τ₀ + τ₁ : ℕ) : ℝ) : ℂ) * θ * Complex.I)) -
              (lam + (ε₁ : ℂ)) *
                (lam + (ε₂ : ℂ) * Complex.exp (-((τ₂ : ℝ) : ℂ) * θ * Complex.I))) =
            (ε₀ : ℂ) - lam * H - (ε₁ : ℂ) * (H - (ε₀ : ℂ)) := by
          rw [mul_sub, hterm1, hexp_tau_pos]
          dsimp [H]; ring
        rw [hLHS]
        constructor <;> intro h <;> linear_combination h

private lemma exp_re_im (φ : ℝ) :
    (Complex.exp ((φ : ℂ) * Complex.I)).re = Real.cos φ ∧
      (Complex.exp ((φ : ℂ) * Complex.I)).im = Real.sin φ := by
  rw [Complex.exp_mul_I]
  simp [Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im]

private lemma normSq_exp_mul_I (φ : ℝ) :
    Complex.normSq (Complex.exp ((φ : ℂ) * Complex.I)) = 1 := by
  rw [Complex.normSq_apply]
  obtain ⟨hc, hs⟩ := exp_re_im φ
  rw [hc, hs]
  simpa [sq] using Real.cos_sq_add_sin_sq φ

private lemma ns_H_normSq (ε₂ : ℝ) (τ τ₂ : ℕ) (θ : ℝ) :
    Complex.normSq
        (Complex.exp (((τ : ℝ) : ℂ) * θ * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) +
            (ε₂ : ℂ) * Complex.exp (-((τ₂ : ℝ) : ℂ) * θ * Complex.I))) =
      1 + ε₂ ^ 2 + 2 * ε₂ * Real.cos (((τ₂ : ℝ) + 1) * θ) := by
  let e1 : ℂ := Complex.exp (((τ : ℝ) * θ : ℝ) * Complex.I)
  let e2 : ℂ := Complex.exp ((-((τ₂ : ℝ) * θ) : ℝ) * Complex.I)
  let e3 : ℂ := Complex.exp ((((τ₂ : ℝ) + 1) * θ : ℝ) * Complex.I)
  have he1 : Complex.exp (((τ : ℝ) : ℂ) * θ * Complex.I) = e1 := by
    dsimp [e1]; congr 1; push_cast; ring
  have he2 : Complex.exp (-((τ₂ : ℝ) : ℂ) * θ * Complex.I) = e2 := by
    dsimp [e2]; congr 1; push_cast; ring
  have hlam : Complex.exp ((θ : ℂ) * Complex.I) = e2 * e3 := by
    dsimp [e2, e3]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hH :
      Complex.exp (((τ : ℝ) : ℂ) * θ * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) +
            (ε₂ : ℂ) * Complex.exp (-((τ₂ : ℝ) : ℂ) * θ * Complex.I)) =
        (e1 * e2) * (e3 + (ε₂ : ℂ)) := by
    rw [he1, he2, hlam]; ring
  rw [hH, Complex.normSq_mul, Complex.normSq_mul, normSq_exp_mul_I, normSq_exp_mul_I,
    one_mul, one_mul, Complex.normSq_apply]
  obtain ⟨hrc, his⟩ := exp_re_im (((τ₂ : ℝ) + 1) * θ)
  dsimp only [e3]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  rw [hrc, his]
  nlinarith [Real.cos_sq_add_sin_sq (((τ₂ : ℝ) + 1) * θ)]

private lemma ns_H_exp (ε₂ : ℝ) (τ τ₂ : ℕ) (θ : ℝ) :
    Complex.exp (((τ : ℝ) : ℂ) * θ * Complex.I) *
        (Complex.exp ((θ : ℂ) * Complex.I) +
          (ε₂ : ℂ) * Complex.exp (-((τ₂ : ℝ) : ℂ) * θ * Complex.I)) =
      Complex.exp ((((τ : ℝ) + 1) * θ : ℝ) * Complex.I) +
        (ε₂ : ℂ) * Complex.exp ((((τ : ℝ) - (τ₂ : ℝ)) * θ : ℝ) * Complex.I) := by
  rw [mul_add, ← Complex.exp_add, mul_left_comm (Complex.exp _) (ε₂ : ℂ) _, ← Complex.exp_add]
  have h1 : ((τ : ℝ) : ℂ) * (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I =
      ((((τ : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : ((τ : ℝ) : ℂ) * (θ : ℂ) * Complex.I + -((τ₂ : ℝ) : ℂ) * (θ : ℂ) * Complex.I =
      ((((τ : ℝ) - (τ₂ : ℝ)) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2]

private lemma ns_lam_mul_H_exp (ε₂ : ℝ) (τ τ₂ : ℕ) (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) *
        (Complex.exp (((τ : ℝ) : ℂ) * θ * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) +
            (ε₂ : ℂ) * Complex.exp (-((τ₂ : ℝ) : ℂ) * θ * Complex.I))) =
      Complex.exp ((((τ : ℝ) + 2) * θ : ℝ) * Complex.I) +
        (ε₂ : ℂ) * Complex.exp ((((τ : ℝ) - (τ₂ : ℝ) + 1) * θ : ℝ) * Complex.I) := by
  rw [ns_H_exp, mul_add, ← Complex.exp_add, mul_left_comm (Complex.exp _) (ε₂ : ℂ) _,
    ← Complex.exp_add]
  have h1 : (θ : ℂ) * Complex.I + ((((τ : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I =
      ((((τ : ℝ) + 2) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : (θ : ℂ) * Complex.I + ((((τ : ℝ) - (τ₂ : ℝ)) * θ : ℝ) : ℂ) * Complex.I =
      ((((τ : ℝ) - (τ₂ : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2]

private lemma ns_star_prod (lam H : ℂ) (ε₀ : ℝ) :
    (lam * H - (ε₀ : ℂ)) * star ((ε₀ : ℂ) - H) =
      (ε₀ : ℂ) * (lam * H + star H) - lam * ((Complex.normSq H : ℝ) : ℂ) - ((ε₀ ^ 2 : ℝ) : ℂ) := by
  have hHs : H * star H = ((Complex.normSq H : ℝ) : ℂ) := Complex.mul_conj H
  calc (lam * H - (ε₀ : ℂ)) * star ((ε₀ : ℂ) - H)
      = (ε₀ : ℂ) * (lam * H) + (ε₀ : ℂ) * star H - lam * (H * star H) -
          (ε₀ : ℂ) * (ε₀ : ℂ) := by
        simp only [star_sub, Complex.star_def, Complex.conj_ofReal]; ring
    _ = (ε₀ : ℂ) * (lam * H + star H) - lam * ((Complex.normSq H : ℝ) : ℂ) -
          ((ε₀ ^ 2 : ℝ) : ℂ) := by
        rw [hHs]; push_cast; ring

/-- Exact imaginary part identity for `(lam * H - ε₀) * star (ε₀ - H)` in Remark 4:
`Im((exp(θ I) * H - ε₀) * star(ε₀ - H)) =
  2 * sin(θ/2) * (ε₀ * cos((τ + 3/2)θ) + ε₀ * ε₂ * cos((τ - τ₂ + 1/2)θ) -
    cos(θ/2) * (1 + ε₂^2 + 2 * ε₂ * cos((τ₂ + 1)θ)))`. -/
theorem neimarkSacker_im_eq (ε₀ ε₂ : ℝ) (τ τ₂ : ℕ) (θ : ℝ) :
    let lam : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let H : ℂ := Complex.exp (((τ : ℝ) : ℂ) * θ * Complex.I) *
      (lam + (ε₂ : ℂ) * Complex.exp (-((τ₂ : ℝ) : ℂ) * θ * Complex.I))
    ((lam * H - (ε₀ : ℂ)) * star ((ε₀ : ℂ) - H)).im =
      2 * Real.sin (θ / 2) *
        (ε₀ * Real.cos (((τ : ℝ) + 3 / 2) * θ) +
          ε₀ * ε₂ * Real.cos (((τ : ℝ) - (τ₂ : ℝ) + 1 / 2) * θ) -
          Real.cos (θ / 2) * (1 + ε₂ ^ 2 + 2 * ε₂ * Real.cos (((τ₂ : ℝ) + 1) * θ))) := by
  intro lam H
  rw [ns_star_prod]
  have him_norm : (lam * ((Complex.normSq H : ℝ) : ℂ)).im =
      2 * Real.sin (θ / 2) * Real.cos (θ / 2) *
        (1 + ε₂ ^ 2 + 2 * ε₂ * Real.cos (((τ₂ : ℝ) + 1) * θ)) := by
    rw [show Complex.normSq H = 1 + ε₂ ^ 2 + 2 * ε₂ * Real.cos (((τ₂ : ℝ) + 1) * θ) from
      ns_H_normSq ε₂ τ τ₂ θ]
    dsimp only [lam]
    rw [Complex.mul_im, (exp_re_im θ).2, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
    ring_nf
  have him_sum : (lam * H + star H).im =
      2 * Real.sin (θ / 2) *
        (Real.cos (((τ : ℝ) + 3 / 2) * θ) +
          ε₂ * Real.cos (((τ : ℝ) - (τ₂ : ℝ) + 1 / 2) * θ)) := by
    rw [show lam * H = _ from ns_lam_mul_H_exp ε₂ τ τ₂ θ,
      show H = _ from ns_H_exp ε₂ τ τ₂ θ]
    simp only [Complex.add_im, Complex.star_def, Complex.conj_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [(exp_re_im (((τ : ℝ) + 2) * θ)).2, (exp_re_im (((τ : ℝ) - (τ₂ : ℝ) + 1) * θ)).2,
      (exp_re_im (((τ : ℝ) + 1) * θ)).2, (exp_re_im (((τ : ℝ) - (τ₂ : ℝ)) * θ)).2]
    have hs1 : Real.sin (((τ : ℝ) + 2) * θ) - Real.sin (((τ : ℝ) + 1) * θ) =
        2 * Real.sin (θ / 2) * Real.cos (((τ : ℝ) + 3 / 2) * θ) := by
      have h := Real.sin_sub_sin (((τ : ℝ) + 2) * θ) (((τ : ℝ) + 1) * θ)
      rw [show (((τ : ℝ) + 2) * θ - ((τ : ℝ) + 1) * θ) / 2 = θ / 2 by ring,
          show (((τ : ℝ) + 2) * θ + ((τ : ℝ) + 1) * θ) / 2 = ((τ : ℝ) + 3 / 2) * θ by ring] at h
      exact h
    have hs2 : Real.sin (((τ : ℝ) - (τ₂ : ℝ) + 1) * θ) - Real.sin (((τ : ℝ) - (τ₂ : ℝ)) * θ) =
        2 * Real.sin (θ / 2) * Real.cos (((τ : ℝ) - (τ₂ : ℝ) + 1 / 2) * θ) := by
      have h := Real.sin_sub_sin (((τ : ℝ) - (τ₂ : ℝ) + 1) * θ) (((τ : ℝ) - (τ₂ : ℝ)) * θ)
      rw [show (((τ : ℝ) - (τ₂ : ℝ) + 1) * θ - ((τ : ℝ) - (τ₂ : ℝ)) * θ) / 2 = θ / 2 by ring,
          show (((τ : ℝ) - (τ₂ : ℝ) + 1) * θ + ((τ : ℝ) - (τ₂ : ℝ)) * θ) / 2 =
            ((τ : ℝ) - (τ₂ : ℝ) + 1 / 2) * θ by ring] at h
      exact h
    linear_combination hs1 + ε₂ * hs2
  rw [Complex.sub_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.mul_im (ε₀ : ℂ),
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him_sum, him_norm]
  ring

/-- Exact real part identity for `(lam * H - ε₀) * star (ε₀ - H)` in Remark 4:
`Re((exp(θ I) * H - ε₀) * star(ε₀ - H)) =
  2 * cos(θ/2) * (ε₀ * cos((τ + 3/2)θ) + ε₀ * ε₂ * cos((τ - τ₂ + 1/2)θ)) -
    cos θ * (1 + ε₂^2 + 2 * ε₂ * cos((τ₂ + 1)θ)) - ε₀^2`. -/
theorem neimarkSacker_re_eq (ε₀ ε₂ : ℝ) (τ τ₂ : ℕ) (θ : ℝ) :
    let lam : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let H : ℂ := Complex.exp (((τ : ℝ) : ℂ) * θ * Complex.I) *
      (lam + (ε₂ : ℂ) * Complex.exp (-((τ₂ : ℝ) : ℂ) * θ * Complex.I))
    ((lam * H - (ε₀ : ℂ)) * star ((ε₀ : ℂ) - H)).re =
      2 * Real.cos (θ / 2) *
        (ε₀ * Real.cos (((τ : ℝ) + 3 / 2) * θ) +
          ε₀ * ε₂ * Real.cos (((τ : ℝ) - (τ₂ : ℝ) + 1 / 2) * θ)) -
        Real.cos θ * (1 + ε₂ ^ 2 + 2 * ε₂ * Real.cos (((τ₂ : ℝ) + 1) * θ)) - ε₀ ^ 2 := by
  intro lam H
  rw [ns_star_prod]
  have hre_norm : (lam * ((Complex.normSq H : ℝ) : ℂ)).re =
      Real.cos θ * (1 + ε₂ ^ 2 + 2 * ε₂ * Real.cos (((τ₂ : ℝ) + 1) * θ)) := by
    rw [show Complex.normSq H = 1 + ε₂ ^ 2 + 2 * ε₂ * Real.cos (((τ₂ : ℝ) + 1) * θ) from
      ns_H_normSq ε₂ τ τ₂ θ]
    dsimp only [lam]
    rw [Complex.mul_re, (exp_re_im θ).1, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hre_sum : (lam * H + star H).re =
      2 * Real.cos (θ / 2) *
        (Real.cos (((τ : ℝ) + 3 / 2) * θ) +
          ε₂ * Real.cos (((τ : ℝ) - (τ₂ : ℝ) + 1 / 2) * θ)) := by
    rw [show lam * H = _ from ns_lam_mul_H_exp ε₂ τ τ₂ θ,
      show H = _ from ns_H_exp ε₂ τ τ₂ θ]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [(exp_re_im (((τ : ℝ) + 2) * θ)).1, (exp_re_im (((τ : ℝ) - (τ₂ : ℝ) + 1) * θ)).1,
      (exp_re_im (((τ : ℝ) + 1) * θ)).1, (exp_re_im (((τ : ℝ) - (τ₂ : ℝ)) * θ)).1]
    have hc1 : Real.cos (((τ : ℝ) + 2) * θ) + Real.cos (((τ : ℝ) + 1) * θ) =
        2 * Real.cos (((τ : ℝ) + 3 / 2) * θ) * Real.cos (θ / 2) := by
      have h := Real.cos_add_cos (((τ : ℝ) + 2) * θ) (((τ : ℝ) + 1) * θ)
      rw [show (((τ : ℝ) + 2) * θ + ((τ : ℝ) + 1) * θ) / 2 = ((τ : ℝ) + 3 / 2) * θ by ring,
          show (((τ : ℝ) + 2) * θ - ((τ : ℝ) + 1) * θ) / 2 = θ / 2 by ring] at h
      exact h
    have hc2 : Real.cos (((τ : ℝ) - (τ₂ : ℝ) + 1) * θ) + Real.cos (((τ : ℝ) - (τ₂ : ℝ)) * θ) =
        2 * Real.cos (((τ : ℝ) - (τ₂ : ℝ) + 1 / 2) * θ) * Real.cos (θ / 2) := by
      have h := Real.cos_add_cos (((τ : ℝ) - (τ₂ : ℝ) + 1) * θ) (((τ : ℝ) - (τ₂ : ℝ)) * θ)
      rw [show (((τ : ℝ) - (τ₂ : ℝ) + 1) * θ + ((τ : ℝ) - (τ₂ : ℝ)) * θ) / 2 =
            ((τ : ℝ) - (τ₂ : ℝ) + 1 / 2) * θ by ring,
          show (((τ : ℝ) - (τ₂ : ℝ) + 1) * θ - ((τ : ℝ) - (τ₂ : ℝ)) * θ) / 2 = θ / 2 by ring] at h
      exact h
    linear_combination hc1 + ε₂ * hc2
  rw [Complex.sub_re, Complex.sub_re,
    show (((ε₀ ^ 2 : ℝ) : ℂ)).re = ε₀ ^ 2 from Complex.ofReal_re _,
    Complex.mul_re (ε₀ : ℂ), Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hre_sum, hre_norm]
  ring

/-- Exact squared modulus `Complex.normSq (ε₀ - H)` appearing in the denominator of Remark 4. -/
theorem neimarkSacker_denom_eq (ε₀ ε₂ : ℝ) (τ τ₂ : ℕ) (θ : ℝ) :
    let lam : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let H : ℂ := Complex.exp (((τ : ℝ) : ℂ) * θ * Complex.I) *
      (lam + (ε₂ : ℂ) * Complex.exp (-((τ₂ : ℝ) : ℂ) * θ * Complex.I))
    Complex.normSq ((ε₀ : ℂ) - H) =
      ε₀ ^ 2 + ε₂ ^ 2 + 2 * ε₂ * Real.cos (((τ₂ : ℝ) + 1) * θ) -
        2 * ε₀ * Real.cos (((τ : ℝ) + 1) * θ) -
        2 * ε₀ * ε₂ * Real.cos (((τ : ℝ) - (τ₂ : ℝ)) * θ) + 1 := by
  intro lam H
  have hH_re : H.re = Real.cos (((τ : ℝ) + 1) * θ) + ε₂ * Real.cos (((τ : ℝ) - (τ₂ : ℝ)) * θ) := by
    rw [show H = _ from ns_H_exp ε₂ τ τ₂ θ]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    rw [(exp_re_im (((τ : ℝ) + 1) * θ)).1, (exp_re_im (((τ : ℝ) - (τ₂ : ℝ)) * θ)).1]
  rw [Complex.normSq_sub, Complex.normSq_ofReal, ns_H_normSq ε₂ τ τ₂ θ]
  simp [hH_re]
  ring

end Bifurcations

end Papers.arxiv_2307_02895
