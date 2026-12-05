module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Welzel, Raphael A. Hauser,
   "Approximating Higher-Order Derivative Tensors Using Secant Updates", arXiv:2301.11678 (v2),
   https://arxiv.org/abs/2301.11678, DOI: https://doi.org/10.1137/23M1549687 (SIAM J. Optim.
   2024). Original paper copyright (c) 2023-2024 Karl Welzel and Raphael A. Hauser, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11678.Characterization

import Mathlib.GroupTheory.Perm.Fin

/-!
# Concrete Higher-Order Secant Update Examples

Formalization of Example 4.2 (`work.tex:300–493`) of `arXiv:2301.11678v2`, illustrating
Theorem 4.1 with `C_bullet = 0`, all-ones `C_tilde`, `W = I`, and `s = v = e_1`
(`EuclideanSpace.single 0 1`):

- **Matrix case (`p = 2, n = 3`, `work.tex:305–366`)**: exact update
  `!![1, 1, 1; 1, 0, 0; 1, 0, 0]`, two-term sum (Eq. (4.12)), Frobenius minimality, low-rank form
  `P_sym((1, 2, 2)^T ⊗ e_1)`, and recursive slice identity (Eq. (4.14)).
- **3-tensor case (`p = 3, n = 2`, `work.tex:368–492`)**: exact `2 × 2 × 2` entries (`1` if
  `0 ∈ {i, j, k}`, `0` at `(1, 1, 1)`), three-term sum (Eq. (4.16)), Frobenius minimality, low-rank
  form `P_sym(!![1, 3/2; 3/2, 3] ⊗ e_1)`, recursive slice identity, and discrepancy witness for
  Eq. (4.16c) (`work.tex:437`).

## Main declarations

- `Papers.«arxiv-2301.11678».exampleP2Target`, `Papers.«arxiv-2301.11678».exampleP2Target_def`,
  `Papers.«arxiv-2301.11678».exampleP2Target_eq_ofMatrix`,
  `Papers.«arxiv-2301.11678».exampleP2_update_eq_ofMatrix`,
  `Papers.«arxiv-2301.11678».exampleP2_update_basis`,
  `Papers.«arxiv-2301.11678».exampleP2_explicit_decomp`,
  `Papers.«arxiv-2301.11678».exampleP2_lowRank`,
  `Papers.«arxiv-2301.11678».exampleP2_isHosuMinimizer`,
  `Papers.«arxiv-2301.11678».exampleP2_recursive`.
- `Papers.«arxiv-2301.11678».exampleP3Target`, `Papers.«arxiv-2301.11678».exampleP3Target_def`,
  `Papers.«arxiv-2301.11678».exampleP3Target_basis`,
  `Papers.«arxiv-2301.11678».exampleP3_update_basis`,
  `Papers.«arxiv-2301.11678».exampleP3_lowRank`,
  `Papers.«arxiv-2301.11678».exampleP3_isHosuMinimizer`,
  `Papers.«arxiv-2301.11678».exampleP3_recursive`,
  `Papers.«arxiv-2301.11678».exampleP3_explicit_decomp`,
  `Papers.«arxiv-2301.11678».exampleP3_firstSummand_basis`,
  `Papers.«arxiv-2301.11678».exampleP3_firstSummand_erratum_v2`.

## Source correspondence

- `arXiv:2301.11678v2`, Example 4.2 (`work.tex:300–493`):
  - `work.tex:305–366` (`p = 2, n = 3`, Eqs. (4.11)–(4.14)): `exampleP2Target`,
    `exampleP2Target_eq_ofMatrix`, `exampleP2_update_eq_ofMatrix`, `exampleP2_update_basis`,
    `exampleP2_explicit_decomp`, `exampleP2_lowRank`, `exampleP2_isHosuMinimizer`,
    `exampleP2_recursive`.
  - `work.tex:368–492` (`p = 3, n = 2`, Eqs. (4.15)–(4.17)): `exampleP3Target`,
    `exampleP3Target_basis`, `exampleP3_update_basis`, `exampleP3_lowRank`,
    `exampleP3_isHosuMinimizer`, `exampleP3_recursive`, `exampleP3_explicit_decomp`,
    `exampleP3_firstSummand_basis`, `exampleP3_firstSummand_erratum_v2`.

## Formalization notes

- `arXiv:2301.11678v2`, Example 4.2, Eq. (4.16c) (`work.tex:437`): in the first summand
  `3 P_{\mathrm{sym}}(e_1 \otimes \widetilde{C}[e_1])` (`p = 3, n = 2`), the `(2, 2, 2)`
  (0-indexed `(1, 1, 1)`) entry is printed as `1`; the exact value is `0`
  (`exampleP3_firstSummand_basis`, `exampleP3_firstSummand_erratum_v2`).
-/

public section

namespace Papers.arxiv_2301_11678

open scoped Matrix InnerProductSpace

/-! ### Basis evaluation and low-order symmetrization helpers -/

section Helpers

private lemma inner_single_single {n : ℕ} (i j : Fin n) :
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      if i = j then 1 else 0 := by
  simp [EuclideanSpace.inner_single_left, EuclideanSpace.single]

private lemma inner_allOnes_single {n : ℕ} (i : Fin n) :
    ⟪WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 1 := by
  rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp

private lemma ofMatrix_basis {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ofMatrix B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] = B i j := by
  simp only [ofMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro k _ hk; simp [EuclideanSpace.single, hk]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma tensor_eq_of_basis_two {n : ℕ} {T₁ T₂ : Tensor n 2}
    (h : ∀ i j : Fin n, T₁ ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      T₂ ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) : T₁ = T₂ := by
  refine tensorToRealTensor.injective ?_
  ext I; rw [tensorToRealTensor_apply, tensorToRealTensor_apply]
  have hI : (fun m : Fin 2 ↦ EuclideanSpace.single (I m) (1 : ℝ)) =
      ![EuclideanSpace.single (I 0) 1, EuclideanSpace.single (I 1) 1] := by
    ext m; fin_cases m <;> rfl
  rw [hI]; exact h (I 0) (I 1)

private lemma tensor_eq_of_basis_three {n : ℕ} {T₁ T₂ : Tensor n 3}
    (h : ∀ i j k : Fin n,
      T₁ ![EuclideanSpace.single i 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1] =
        T₂ ![EuclideanSpace.single i 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1]) :
    T₁ = T₂ := by
  refine tensorToRealTensor.injective ?_
  ext I; rw [tensorToRealTensor_apply, tensorToRealTensor_apply]
  have hI : (fun m : Fin 3 ↦ EuclideanSpace.single (I m) (1 : ℝ)) =
      ![EuclideanSpace.single (I 0) 1, EuclideanSpace.single (I 1) 1,
        EuclideanSpace.single (I 2) 1] := by ext m; fin_cases m <;> rfl
  rw [hI]; exact h (I 0) (I 1) (I 2)

private lemma outerProd_vecTensor_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (B : Tensor n 1)
    (x y : EuclideanSpace ℝ (Fin n)) :
    outerProd (vecTensor v) B ![x, y] = ⟪v, x⟫_ℝ * B ![y] := by
  rw [outerProd_apply (p₁ := 1) (p₂ := 1), vecTensor_apply]
  congr 2; ext j; fin_cases j; rfl

private lemma hosuUpdate_allOnes_single_zero_basis {n p : ℕ} [NeZero n] (I : Fin p → Fin n) :
    let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
    hosuUpdate (0 : Tensor n p) (outerPow p ones) 1 s (fun m ↦ EuclideanSpace.single (I m) 1) =
      if ∃ m, I m = 0 then 1 else 0 := by
  intro ones s
  have hproj : ∀ j : Fin n, (orthComplProj s).toEuclideanLin (EuclideanSpace.single j 1) =
      if j = 0 then 0 else EuclideanSpace.single j 1 := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp [s]
    · simp only [hj, ↓reduceIte]
      exact orthComplProj_toEuclideanLin_of_inner_eq_zero
        (by simp [s, inner_single_single, Ne.symm hj])
  rw [hosuUpdate_eq_hosuRecursive (isSymmetric_zero n p) (isSymmetric_outerPow ones) isUnit_one s,
    hosuRecursive_def, conjStepProj_one, add_apply, tensorMatMul_apply, sub_apply, zero_apply,
    zero_sub, outerPow_apply, Finset.prod_eq_one (fun m _ ↦ inner_allOnes_single (I m))]
  by_cases h0 : ∃ m, I m = 0
  · obtain ⟨m₀, hm₀⟩ := h0
    simp only [outerPow_apply, show ∃ m, I m = 0 from ⟨m₀, hm₀⟩, ↓reduceIte]
    rw [Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [hproj, hm₀]), neg_zero, add_zero]
  · simp only [outerPow_apply, h0, ↓reduceIte]
    have h1 : ∀ m ∈ (Finset.univ : Finset (Fin p)),
        ⟪ones, (orthComplProj s).toEuclideanLin (EuclideanSpace.single (I m) 1)⟫_ℝ = 1 :=
      fun m _ ↦ by simp [ones, hproj, show I m ≠ 0 from fun h ↦ h0 ⟨m, h⟩, inner_allOnes_single]
    rw [Finset.prod_eq_one h1, add_neg_cancel]

private lemma symmetrize_two_apply {n : ℕ} (T : Tensor n 2) (x y : EuclideanSpace ℝ (Fin n)) :
    symmetrize T ![x, y] = (1 / 2 : ℝ) * (T ![x, y] + T ![y, x]) := by
  have huniv : ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_; rw [Fintype.card_perm, Fintype.card_fin]; decide
  rw [symmetrize_apply, ← huniv, Finset.sum_pair (by decide),
    show (![x, y] ∘ ⇑(1 : Equiv.Perm (Fin 2))) = ![x, y] from rfl,
    show (![x, y] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![y, x] by ext i; fin_cases i <;> rfl]
  norm_num [Nat.factorial]

private lemma symmetrize_three_apply {n : ℕ} (T : Tensor n 3)
    (x y z : EuclideanSpace ℝ (Fin n)) :
    symmetrize T ![x, y, z] =
      (1 / 6 : ℝ) * (T ![x, y, z] + T ![x, z, y] + T ![y, x, z] +
        T ![y, z, x] + T ![z, x, y] + T ![z, y, x]) := by
  let σ₁₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let σ₀₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ₀₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have huniv : ({1, σ₁₂, σ₀₁, σ₀₁ * σ₁₂, σ₁₂ * σ₀₁, σ₀₂} : Finset (Equiv.Perm (Fin 3))) =
      Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_; rw [Fintype.card_perm, Fintype.card_fin]; decide
  rw [symmetrize_apply, ← huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton,
    show (![x, y, z] ∘ ⇑(1 : Equiv.Perm (Fin 3))) = ![x, y, z] from rfl,
    show (![x, y, z] ∘ ⇑σ₁₂) = ![x, z, y] by ext i; fin_cases i <;> rfl,
    show (![x, y, z] ∘ ⇑σ₀₁) = ![y, x, z] by ext i; fin_cases i <;> rfl,
    show (![x, y, z] ∘ ⇑(σ₀₁ * σ₁₂)) = ![y, z, x] by ext i; fin_cases i <;> rfl,
    show (![x, y, z] ∘ ⇑(σ₁₂ * σ₀₁)) = ![z, x, y] by ext i; fin_cases i <;> rfl,
    show (![x, y, z] ∘ ⇑σ₀₂) = ![z, y, x] by ext i; fin_cases i <;> rfl]
  norm_num [Nat.factorial]; ring

end Helpers

/-! ### Concrete Example 1: Matrix case (`p = 2, n = 3`, `work.tex:305–366`) -/

section MatrixExample

/-- All-ones `3 × 3` target tensor `\widetilde{C}` (`p = 2, n = 3`, `work.tex:311–315`). -/
noncomputable def exampleP2Target : Tensor 3 2 := outerPow 2 (WithLp.toLp 2 ![(1 : ℝ), 1, 1])

theorem exampleP2Target_def :
    exampleP2Target = outerPow 2 (WithLp.toLp 2 ![(1 : ℝ), 1, 1]) := by rfl

private lemma ones3_eq :
    WithLp.toLp 2 ![(1 : ℝ), 1, 1] = WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ)) := by
  ext i; fin_cases i <;> rfl

/-- `exampleP2Target` equals `ofMatrix` of the `3 × 3` all-ones matrix. -/
theorem exampleP2Target_eq_ofMatrix :
    exampleP2Target = ofMatrix !![(1 : ℝ), 1, 1; 1, 1, 1; 1, 1, 1] := by
  refine tensor_eq_of_basis_two fun i j ↦ ?_
  rw [exampleP2Target_def, ones3_eq, ofMatrix_basis, outerPow_apply, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_allOnes_single, mul_one]
  fin_cases i <;> fin_cases j <;> rfl

/-- **Example 4.2 (`p = 2, n = 3`, Eq. (4.12c), `work.tex:339–343`)**:
`C_plus = hosuUpdate 0 exampleP2Target 1 e_1` equals `ofMatrix !![1, 1, 1; 1, 0, 0; 1, 0, 0]`. -/
theorem exampleP2_update_eq_ofMatrix :
    hosuUpdate (0 : Tensor 3 2) exampleP2Target 1 (EuclideanSpace.single 0 1) =
      ofMatrix !![(1 : ℝ), 1, 1; 1, 0, 0; 1, 0, 0] := by
  refine tensor_eq_of_basis_two fun i j ↦ ?_
  let I : Fin 2 → Fin 3 := ![i, j]
  have hI : ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1] =
      fun m : Fin 2 ↦ EuclideanSpace.single (I m) 1 := by ext m; fin_cases m <;> rfl
  rw [ofMatrix_basis, hI, exampleP2Target_def, ones3_eq, hosuUpdate_allOnes_single_zero_basis I]
  have hex : (∃ m : Fin 2, I m = 0) ↔ (i = 0 ∨ j = 0) :=
    ⟨fun ⟨m, hm⟩ ↦ by fin_cases m <;> simp [I] at hm <;> tauto,
      fun h ↦ h.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)⟩
  simp only [hex]; fin_cases i <;> fin_cases j <;> norm_num

/-- Exact `3 × 3` standard-basis entries of `C_plus` (`work.tex:339–343`). -/
theorem exampleP2_update_basis (i j : Fin 3) :
    hosuUpdate (0 : Tensor 3 2) exampleP2Target 1 (EuclideanSpace.single 0 1)
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      (!![(1 : ℝ), 1, 1; 1, 0, 0; 1, 0, 0]) i j := by
  rw [exampleP2_update_eq_ofMatrix, ofMatrix_basis]

/-- Explicit two-term expansion (Eq. (4.12), `work.tex:321–344`) and
`v = weightStepVec 1 s = s`. -/
theorem exampleP2_explicit_decomp :
    let s : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    weightStepVec (1 : Matrix (Fin 3) (Fin 3) ℝ) s = s ∧
      hosuUpdate (0 : Tensor 3 2) exampleP2Target 1 s =
        (2 : ℝ) • symmetrize (outerProd (vecTensor s) (contractVecPow exampleP2Target 1 s)) -
          symmetrize (outerProd (outerPow 2 s) (contractVecPow exampleP2Target 2 s)) := by
  intro s
  refine ⟨weightStepVec_one s, ?_⟩
  have h12 : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [hosuUpdate_def, hosuExplicit_def, weightStepVec_one, hosuExplicitVec_def, zero_add, sub_zero,
    h12, Finset.sum_pair (by decide)]
  have hss : ⟪s, s⟫_ℝ = 1 := by simp [s]
  simp only [Nat.reduceLeDiff, ↓reduceDIte, hss, inv_one, one_pow, mul_one, outerPow_one,
    castOrder_rfl]
  norm_num [Nat.choose]; module

/-- **Low-rank factorization (`work.tex:349–358`)**: `C_plus = P_sym((1, 2, 2)^T ⊗ e_1)`. -/
theorem exampleP2_lowRank :
    let s : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 2, 2]
    hosuUpdate (0 : Tensor 3 2) exampleP2Target 1 s =
      symmetrize (outerProd (vecTensor a) (vecTensor s)) := by
  intro s a
  rw [exampleP2_update_eq_ofMatrix]
  refine tensor_eq_of_basis_two fun i j ↦ ?_
  rw [ofMatrix_basis, symmetrize_two_apply, outerProd_vecTensor_apply, outerProd_vecTensor_apply,
    vecTensor_apply, vecTensor_apply]
  have ha : ∀ k : Fin 3, ⟪a, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = a k := fun k ↦ by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
  simp only [Matrix.cons_val_zero, s, inner_single_single, ha]
  fin_cases i <;> fin_cases j <;> norm_num [a]

/-- **Frobenius minimality (`work.tex:346`)**: `!![1, 1, 1; 1, 0, 0; 1, 0, 0]` is the smallest
symmetric `3 × 3` matrix in Frobenius norm whose first column is all ones. -/
theorem exampleP2_isHosuMinimizer :
    let s : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    IsHosuMinimizer (by decide : 1 ≤ 2) (0 : Tensor 3 2) exampleP2Target 1 s
      (ofMatrix !![(1 : ℝ), 1, 1; 1, 0, 0; 1, 0, 0]) := by
  intro s
  have hs : s ≠ 0 := fun h0 ↦ by
    simpa [s, EuclideanSpace.single] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h0
  exact (isHosuMinimizer_iff_eq_hosuUpdate (by decide : 1 ≤ 2) (isSymmetric_zero 3 2)
    (isSymmetric_outerPow _) isUnit_one hs _).mpr exampleP2_update_eq_ofMatrix.symm

/-- **Recursive slice identity (`work.tex:361`)**:
`C_plus - C_tilde = (0 - C_tilde)[scaledStepProj 1 s]^2`. -/
theorem exampleP2_recursive :
    let s : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    hosuUpdate (0 : Tensor 3 2) exampleP2Target 1 s - exampleP2Target =
      tensorMatMul ((0 : Tensor 3 2) - exampleP2Target) (scaledStepProj 1 s) := by
  intro s
  rw [hosuUpdate_eq_hosuRecursive (isSymmetric_zero 3 2)
    (show IsSymmetric exampleP2Target from isSymmetric_outerPow _) isUnit_one s,
    hosuRecursive_def, add_sub_cancel_left, conjStepProj_one, scaledStepProj_one]

end MatrixExample

/-! ### Concrete Example 2: 3-Tensor case (`p = 3, n = 2`, `work.tex:368–492`) -/

section Tensor3Example

/-- All-ones `2 × 2 × 2` target tensor `\widetilde{C}` (`p = 3, n = 2`, `work.tex:380–389`). -/
noncomputable def exampleP3Target : Tensor 2 3 := outerPow 3 (WithLp.toLp 2 ![(1 : ℝ), 1])

theorem exampleP3Target_def :
    exampleP3Target = outerPow 3 (WithLp.toLp 2 ![(1 : ℝ), 1]) := by rfl

private lemma ones2_eq :
    WithLp.toLp 2 ![(1 : ℝ), 1] = WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  ext i; fin_cases i <;> rfl

/-- Every standard-basis entry of `exampleP3Target` equals `1` (`work.tex:380–389`). -/
theorem exampleP3Target_basis (i j k : Fin 2) :
    exampleP3Target ![EuclideanSpace.single i 1, EuclideanSpace.single j 1,
      EuclideanSpace.single k 1] = 1 := by
  rw [exampleP3Target_def, ones2_eq, outerPow_apply, Fin.prod_univ_three]
  simp [inner_allOnes_single]

/-- **Example 4.2 (`p = 3, n = 2`, Eq. (4.16d), `work.tex:462–471`)**:
`C_plus = hosuUpdate 0 exampleP3Target 1 e_1` has basis entry `1` whenever `0 ∈ {i, j, k}` and
`0` at `(1, 1, 1)`. -/
theorem exampleP3_update_basis (i j k : Fin 2) :
    hosuUpdate (0 : Tensor 2 3) exampleP3Target 1 (EuclideanSpace.single 0 1)
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1] =
      if i = 0 ∨ j = 0 ∨ k = 0 then 1 else 0 := by
  let I : Fin 3 → Fin 2 := ![i, j, k]
  have hI : ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1,
      EuclideanSpace.single k 1] = fun m : Fin 3 ↦ EuclideanSpace.single (I m) 1 := by
    ext m; fin_cases m <;> rfl
  rw [hI, exampleP3Target_def, ones2_eq, hosuUpdate_allOnes_single_zero_basis I]
  have hex : (∃ m : Fin 3, I m = 0) ↔ (i = 0 ∨ j = 0 ∨ k = 0) :=
    ⟨fun ⟨m, hm⟩ ↦ by fin_cases m <;> simp [I] at hm <;> tauto,
      fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  simp only [hex]

/-- **Low-rank factorization (`work.tex:478–490`)**:
`C_plus = P_sym(ofMatrix !![1, 3 / 2; 3 / 2, 3] ⊗ e_1)`. -/
theorem exampleP3_lowRank :
    let s : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let A : Tensor 2 2 := ofMatrix !![(1 : ℝ), 3 / 2; 3 / 2, 3]
    hosuUpdate (0 : Tensor 2 3) exampleP3Target 1 s =
      symmetrize (outerProd A (vecTensor s)) := by
  intro s A
  refine tensor_eq_of_basis_three fun i j k ↦ ?_
  rw [exampleP3_update_basis, symmetrize_three_apply]
  have heval : ∀ a b c : Fin 2,
      outerProd A (vecTensor s)
          ![EuclideanSpace.single a 1, EuclideanSpace.single b 1, EuclideanSpace.single c 1] =
        (!![(1 : ℝ), 3 / 2; 3 / 2, 3]) a b * (if (0 : Fin 2) = c then 1 else 0) := fun a b c ↦ by
    rw [outerProd_apply, vecTensor_apply]
    have h01 : (fun m : Fin 2 ↦ (![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b 1,
          EuclideanSpace.single c 1]) (Fin.castAdd 1 m)) =
        ![EuclideanSpace.single a 1, EuclideanSpace.single b 1] := by ext m; fin_cases m <;> rfl
    rw [h01, show A = ofMatrix !![(1 : ℝ), 3 / 2; 3 / 2, 3] from rfl, ofMatrix_basis]
    change (!![(1 : ℝ), 3 / 2; 3 / 2, 3]) a b * ⟪s, EuclideanSpace.single c 1⟫_ℝ = _
    rw [show s = EuclideanSpace.single (0 : Fin 2) 1 from rfl, inner_single_single]
  simp only [heval]; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num

/-- **Frobenius minimality (`work.tex:474`)**: `hosuUpdate 0 exampleP3Target 1 e_1` is the
smallest symmetric `2 × 2 × 2` tensor in Frobenius norm whose first slice is all ones. -/
theorem exampleP3_isHosuMinimizer :
    let s : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    IsHosuMinimizer (by decide : 1 ≤ 3) (0 : Tensor 2 3) exampleP3Target 1 s
      (hosuUpdate (0 : Tensor 2 3) exampleP3Target 1 s) := by
  intro s
  have hs : s ≠ 0 := fun h0 ↦ by
    simpa [s, EuclideanSpace.single] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
  exact (isHosuMinimizer_iff_eq_hosuUpdate (by decide : 1 ≤ 3) (isSymmetric_zero 2 3)
    (isSymmetric_outerPow _) isUnit_one hs _).mpr rfl

/-- **Recursive slice identity (`work.tex:491`)**:
`C_plus - C_tilde = (0 - C_tilde)[scaledStepProj 1 s]^3`. -/
theorem exampleP3_recursive :
    let s : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    hosuUpdate (0 : Tensor 2 3) exampleP3Target 1 s - exampleP3Target =
      tensorMatMul ((0 : Tensor 2 3) - exampleP3Target) (scaledStepProj 1 s) := by
  intro s
  rw [hosuUpdate_eq_hosuRecursive (isSymmetric_zero 2 3)
    (show IsSymmetric exampleP3Target from isSymmetric_outerPow _) isUnit_one s,
    hosuRecursive_def, add_sub_cancel_left, conjStepProj_one, scaledStepProj_one]

/-- Exact three-term explicit expansion of `C_plus` (`work.tex:396–429`). -/
theorem exampleP3_explicit_decomp :
    let s : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    hosuUpdate (0 : Tensor 2 3) exampleP3Target 1 s =
      (3 : ℝ) • symmetrize (outerProd (vecTensor s) (contractVecPow exampleP3Target 1 s)) -
        (3 : ℝ) • symmetrize (outerProd (outerPow 2 s) (contractVecPow exampleP3Target 2 s)) +
        symmetrize (outerProd (outerPow 3 s) (contractVecPow exampleP3Target 3 s)) := by
  intro s
  have h123 : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [hosuUpdate_def, hosuExplicit_def, weightStepVec_one, hosuExplicitVec_def, zero_add, sub_zero,
    h123, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hss : ⟪s, s⟫_ℝ = 1 := by simp [s]
  simp only [Nat.reduceLeDiff, ↓reduceDIte, hss, inv_one, one_pow, mul_one, outerPow_one,
    castOrder_rfl]
  norm_num [Nat.choose]; module

/-- Exact `2 × 2 × 2` basis entries of the first summand in Example 4.2, Eq. (4.16c)
(`work.tex:430–439`), equal to the count of zeros among `(i, j, k)`. -/
theorem exampleP3_firstSummand_basis (i j k : Fin 2) :
    let s : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ((3 : ℝ) • symmetrize (outerProd (vecTensor s) (contractVecPow exampleP3Target 1 s)))
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1] =
      (if i = 0 then (1 : ℝ) else 0) + (if j = 0 then 1 else 0) + (if k = 0 then 1 else 0) := by
  intro s
  rw [smul_apply, smul_eq_mul, symmetrize_three_apply]
  have heval : ∀ a b c : Fin 2,
      outerProd (vecTensor s) (contractVecPow exampleP3Target 1 s)
          ![EuclideanSpace.single a 1, EuclideanSpace.single b 1, EuclideanSpace.single c 1] =
        if a = 0 then 1 else 0 := fun a b c ↦ by
    rw [outerProd_apply, vecTensor_apply, contractVecPow_one, applyVec_apply]
    have htail : Fin.cons s (fun m : Fin 2 ↦ (![EuclideanSpace.single a (1 : ℝ),
          EuclideanSpace.single b 1, EuclideanSpace.single c 1]) (Fin.natAdd 1 m)) =
        ![EuclideanSpace.single 0 1, EuclideanSpace.single b 1, EuclideanSpace.single c 1] := by
      ext m; fin_cases m <;> rfl
    rw [htail, exampleP3Target_basis, mul_one]
    change ⟪EuclideanSpace.single (0 : Fin 2) 1, EuclideanSpace.single a 1⟫_ℝ = _
    rw [inner_single_single]; by_cases ha : a = 0 <;> simp [ha, eq_comm]
  simp only [heval]; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num

/-- **Discrepancy witness for Example 4.2, Eq. (4.16c) (`work.tex:437`)**: in the first summand of
Eq. (4.16) (`p = 3, n = 2`), evaluating at `(e_2, e_2, e_2)` (indices `(1, 1, 1)`) yields `0`
(`≠ 1`, correcting the `1` printed at `work.tex:437`). -/
theorem exampleP3_firstSummand_erratum_v2 :
    let s : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ((3 : ℝ) • symmetrize (outerProd (vecTensor s) (contractVecPow exampleP3Target 1 s)))
        ![e₁, e₁, e₁] = 0 ∧
      ((3 : ℝ) • symmetrize (outerProd (vecTensor s) (contractVecPow exampleP3Target 1 s)))
        ![e₁, e₁, e₁] ≠ 1 := by
  intro s e₁
  have h := exampleP3_firstSummand_basis 1 1 1
  simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, add_zero] at h
  exact ⟨h, by rw [h]; norm_num⟩

end Tensor3Example

end Papers.arxiv_2301_11678
