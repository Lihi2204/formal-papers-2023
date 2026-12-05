module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Futorny, Mikhail Neklyudov,
   Kaiming Zhao, "Stretching maps for tensors", arXiv:2302.03160,
   https://arxiv.org/abs/2302.03160. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03160.JordanClassification
public import Papers.arxiv_2302_03160.JordanForm

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Jordan Form Corollaries, Non-Commutativity, and Non-Degenerate Witnesses

This leaf module completes the Section 4 Jordan-form formalization of Vyacheslav Futorny,
Mikhail Neklyudov, and Kaiming Zhao, *Stretching maps for tensors* (`arXiv:2302.03160`):

1. **Counterexample for Part (3) of the Jordan classification theorem**:
   `erratum_jordan_left_zero_eig_false`, showing for `p = 2, q = 2, b = 1` that
   `\rho_{2,2}(J_2(0) \otimes J_2(1))` is not similar to `J_2(1) \oplus J_2(1)`.
2. **General non-commutativity for equal-size Jordan blocks (Remark after `thm:JF`)**:
   `tensorProductMap_upperJordanBlock_ne_of_two_le`, proving that for any `m \ge 2`,
   any commutative ring `R`, and any distinct `a \neq b` in `R`,
   `\rho_{m,m}(J_m(a) \otimes J_m(b)) \neq \rho_{m,m}(J_m(b) \otimes J_m(a))`.
3. **Multi-factor Jordan canonical form existence**:
   `exists_isSimilar_jordanNormalMatrix_tensorProductMap`, establishing existence of a
   positive-block-size `Matrix.jordanNormalMatrix` similar to
   `\rho_{n_1, \dots, n_l}(C_1 \otimes \dots \otimes C_l)` over `ℂ` for any tuple of square
   complex matrices `(C_s)_{s : Fin l}`.
4. **Non-degenerate witnesses**:
   `isSimilar_tensorProductMap_jordan_mul_ne_zero_witness`,
   `isSimilar_tensorProductMap_jordan_right_zero_witness`, and
   `isSimilar_tensorProductMap_jordan_nilpotent_witness`.

## Main declarations

* `Papers.«arxiv-2302.03160».erratum_jordan_left_zero_eig_false`:
  Part (3) eigenvalue counterexample.
* `Papers.«arxiv-2302.03160».tensorProductMap_upperJordanBlock_ne_of_two_le`: general Remark
  after `thm:JF` (`m \ge 2`, `a \neq b`).
* `Papers.«arxiv-2302.03160».exists_isSimilar_jordanNormalMatrix_tensorProductMap`: multi-factor
  Jordan canonical form existence over `ℂ`.
* `Papers.«arxiv-2302.03160».isSimilar_tensorProductMap_jordan_mul_ne_zero_witness`,
  `Papers.«arxiv-2302.03160».isSimilar_tensorProductMap_jordan_right_zero_witness`,
  `Papers.«arxiv-2302.03160».isSimilar_tensorProductMap_jordan_nilpotent_witness`:
  non-degenerate witnesses for the Jordan classification theorem.
-/

public section

namespace Papers.arxiv_2302_03160

open scoped Matrix TensorProduct

/-! ### 1. Counterexample for Part (3) of the Jordan classification theorem -/

/-- Counterexample showing that for `p = 2, q = 2, b = 1`, `\rho_{2,2}(J_2(0) \otimes J_2(1))` is
not similar to `J_2(1) \oplus J_2(1)` (their traces are `0` and `4` respectively), confirming that
the eigenvalue in Part (3) of the Jordan-form theorem in `arXiv:2302.03160v1` is `0`. -/
theorem erratum_jordan_left_zero_eig_false :
    let h4 : ∑ _i : Fin 2, (2 : ℕ) = ∏ s : Fin 2, ![2, 2] s := by decide
    ¬ Matrix.IsSimilar
      (tensorProductMap ![2, 2]
        (⨂ₜ[ℂ] s : Fin 2,
          twoMat (Matrix.upperJordanBlock 2 (0 : ℂ)) (Matrix.upperJordanBlock 2 (1 : ℂ)) s))
      (Matrix.jordanNormalMatrix (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ (1 : ℂ)) h4) := by
  intro h4 hsim
  have htr := hsim.trace_eq
  have htr_lhs :
      (tensorProductMap ![2, 2]
        (⨂ₜ[ℂ] s : Fin 2,
          twoMat (Matrix.upperJordanBlock 2 (0 : ℂ)) (Matrix.upperJordanBlock 2 (1 : ℂ)) s)).trace =
        0 := by
    simp only [Matrix.trace, Matrix.diag_apply, tensorProductMap_tprod_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Fin.prod_univ_two]
    have h0 :
        twoMat (Matrix.upperJordanBlock 2 (0 : ℂ)) (Matrix.upperJordanBlock 2 (1 : ℂ)) 0
          ((Matrix.colMajorEquiv ![2, 2]).symm i 0)
          ((Matrix.colMajorEquiv ![2, 2]).symm i 0) = 0 := by
      rw [twoMat_zero, Matrix.upperJordanBlock_zero]
      let c0 : Fin 2 := Fin.cast (by simp) ((Matrix.colMajorEquiv ![2, 2]).symm i 0)
      change TauCeti.superdiagonalShift 2 c0 c0 = 0
      simp [TauCeti.superdiagonalShift_apply]
    rw [h0, zero_mul]
  have htr_rhs :
      (Matrix.jordanNormalMatrix (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ (1 : ℂ)) h4).trace = 4 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    let e4 : (Σ _ : Fin 2, Fin 2) ≃ Fin (∏ s : Fin 2, ![2, 2] s) :=
      Equiv.trans (@finSigmaFinEquiv 2 (fun _ : Fin 2 ↦ (2 : ℕ)))
        (finCongr h4 : Fin (∑ _i : Fin 2, (2 : ℕ)) ≃ Fin (∏ s : Fin 2, ![2, 2] s))
    rw [← e4.sum_comp]
    simp only [e4, Equiv.trans_apply, finCongr_apply, Matrix.jordanNormalMatrix_apply_same,
      Matrix.upperJordanBlock_apply_diag, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  rw [htr_lhs, htr_rhs] at htr
  exact absurd htr (by norm_num)

/-! ### 2. General non-commutativity for equal-size Jordan blocks (Remark after `thm:JF`) -/

/-- **Remark after Theorem `thm:JF`**: For any integer `m \ge 2`, any commutative ring `R`, and any
two distinct elements `a \neq b` in `R`,
`\rho_{m,m}(J_m(a) \otimes J_m(b)) \neq \rho_{m,m}(J_m(b) \otimes J_m(a))`. -/
theorem tensorProductMap_upperJordanBlock_ne_of_two_le (m : ℕ) (hm : 2 ≤ m)
    {R : Type*} [CommRing R] {a b : R} (hab : a ≠ b) :
    tensorProductMap ![m, m]
        (⨂ₜ[R] t : Fin 2,
          twoMat (Matrix.upperJordanBlock m a) (Matrix.upperJordanBlock m b) t) ≠
      tensorProductMap ![m, m]
        (⨂ₜ[R] t : Fin 2,
          twoMat (Matrix.upperJordanBlock m b) (Matrix.upperJordanBlock m a) t) := by
  intro h
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let idx0 : Fin (∏ s : Fin 2, ![m, m] s) := Matrix.colMajorEquiv ![m, m] (twoIdx i0 i0)
  let idx1 : Fin (∏ s : Fin 2, ![m, m] s) := Matrix.colMajorEquiv ![m, m] (twoIdx i1 i0)
  have h01 := congrFun (congrFun h idx0) idx1
  simp only [idx0, idx1, tensorProductMap_tprod_apply, Equiv.symm_apply_apply,
    Fin.prod_univ_two, twoMat_zero, twoMat_one, twoIdx_zero, twoIdx_one,
    Matrix.upperJordanBlock_apply] at h01
  have hne : i0 ≠ i1 := fun heq ↦ by have := congrArg Fin.val heq; simp [i0, i1] at this
  have hsup : (i1 : ℕ) = (i0 : ℕ) + 1 := by simp [i0, i1]
  simp only [hne, ↓reduceIte, hsup, one_mul] at h01
  exact hab.symm h01

/-! ### 3. Multi-factor Jordan canonical form existence -/

/-- **Multi-factor Jordan canonical form existence**: for any tuple of square complex matrices
`C : \forall s : Fin l, Matrix (Fin (n s)) (Fin (n s)) ℂ`, `\rho_{n_1, \dots, n_l}(C_1 \otimes
\dots \otimes C_l)` is similar to a `Matrix.jordanNormalMatrix` with positive block sizes. -/
theorem exists_isSimilar_jordanNormalMatrix_tensorProductMap {l : ℕ} (n : Fin l → ℕ)
    (C : ∀ s : Fin l, Matrix (Fin (n s)) (Fin (n s)) ℂ) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = ∏ s, n s),
      (∀ i, 0 < r i) ∧
        Matrix.IsSimilar (tensorProductMap n (⨂ₜ[ℂ] s, C s))
          (Matrix.jordanNormalMatrix r μ hsum) :=
  Matrix.exists_isSimilar_jordanNormalMatrix (tensorProductMap n (⨂ₜ[ℂ] s, C s))

/-! ### 4. Non-degenerate witnesses for the Jordan classification theorem -/

/-- Non-degenerate witness for `isSimilar_tensorProductMap_jordan_mul_ne_zero` (Part 1) with
`p = 2, q = 2, a = 2, b = 3`, showing `\rho_{2,2}(J_2(2) \otimes J_2(3)) \sim J_3(6) \oplus
J_1(6)`. -/
theorem isSimilar_tensorProductMap_jordan_mul_ne_zero_witness :
    let a : ℂ := 2
    let b : ℂ := 3
    a * b ≠ 0 ∧
      Matrix.IsSimilar
        (tensorProductMap ![2, 2]
          (⨂ₜ[ℂ] s : Fin 2,
            twoMat (Matrix.upperJordanBlock 2 a) (Matrix.upperJordanBlock 2 b) s))
        (Matrix.jordanNormalMatrix
          (fun k : Fin (min 2 2) ↦ 2 + 2 - 2 * (k : ℕ) - 1)
          (fun _ : Fin (min 2 2) ↦ a * b)
          (sum_min_jordanSizes 2 2)) := by
  have hab : (2 : ℂ) * 3 ≠ 0 := by norm_num
  exact ⟨hab, isSimilar_tensorProductMap_jordan_mul_ne_zero 2 2 hab⟩

/-- Non-degenerate witness for `isSimilar_tensorProductMap_jordan_right_zero` (Part 2) with
`p = 2, q = 3, a = 5`, showing `\rho_{2,3}(J_2(5) \otimes J_3(0)) \sim J_3(0) \oplus J_3(0)`. -/
theorem isSimilar_tensorProductMap_jordan_right_zero_witness :
    let a : ℂ := 5
    a ≠ 0 ∧
      Matrix.IsSimilar
        (tensorProductMap ![2, 3]
          (⨂ₜ[ℂ] s : Fin 2,
            twoMat (Matrix.upperJordanBlock 2 a) (Matrix.upperJordanBlock 3 (0 : ℂ)) s))
        (Matrix.jordanNormalMatrix (fun _ : Fin 2 ↦ 3) (fun _ : Fin 2 ↦ (0 : ℂ))
          (by simp [Fin.prod_univ_two])) := by
  have ha : (5 : ℂ) ≠ 0 := by norm_num
  exact ⟨ha, isSimilar_tensorProductMap_jordan_right_zero 2 3 ha⟩

/-- Non-degenerate witness for `isSimilar_tensorProductMap_jordan_left_zero` (Part 3) with
`p = 3, q = 2, b = 5`, showing `\rho_{3,2}(J_3(0) \otimes J_2(5)) \sim J_3(0) \oplus J_3(0)`. -/
theorem isSimilar_tensorProductMap_jordan_left_zero_witness :
    let b : ℂ := 5
    b ≠ 0 ∧
      Matrix.IsSimilar
        (tensorProductMap ![3, 2]
          (⨂ₜ[ℂ] s : Fin 2,
            twoMat (Matrix.upperJordanBlock 3 (0 : ℂ)) (Matrix.upperJordanBlock 2 b) s))
        (Matrix.jordanNormalMatrix (fun _ : Fin 2 ↦ 3) (fun _ : Fin 2 ↦ (0 : ℂ))
          (by simp [Fin.prod_univ_two])) := by
  have hb : (5 : ℂ) ≠ 0 := by norm_num
  exact ⟨hb, isSimilar_tensorProductMap_jordan_left_zero 3 2 hb⟩

/-- Non-degenerate witness for `isSimilar_tensorProductMap_jordan_nilpotent` (Part 4) with
`p = 2, q = 3`, showing `\rho_{2,3}(J_2(0) \otimes J_3(0)) \sim J_1(0) \oplus J_1(0) \oplus J_2(0)
\oplus J_2(0)`. -/
theorem isSimilar_tensorProductMap_jordan_nilpotent_witness :
    let r := min 2 3
    let d := Int.natAbs ((2 : ℤ) - (3 : ℤ))
    let m := 2 * (r - 1) + (d + 1)
    let sizes : Fin m → ℕ := fun idx ↦
      if idx.1 < 2 * (r - 1) then idx.1 / 2 + 1 else r
    ∃ hsum : ∑ idx, sizes idx = ∏ s : Fin 2, ![2, 3] s,
      Matrix.IsSimilar
        (tensorProductMap ![2, 3]
          (⨂ₜ[ℂ] s : Fin 2,
            twoMat (Matrix.upperJordanBlock 2 (0 : ℂ)) (Matrix.upperJordanBlock 3 (0 : ℂ)) s))
        (Matrix.jordanNormalMatrix sizes (fun _ ↦ (0 : ℂ)) hsum) :=
  ⟨_, isSimilar_tensorProductMap_jordan_nilpotent 2 3⟩

end Papers.arxiv_2302_03160
