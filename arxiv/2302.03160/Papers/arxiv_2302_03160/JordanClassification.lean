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

public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import Papers.arxiv_2302_03160.TensorProductMap

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Direct-Sum Identities, Explicit Classification Formula, and Nilpotent Jordan Forms

This module formalizes the structural formulas and nilpotent/semi-nilpotent cases of Section 4 of
Vyacheslav Futorny, Mikhail Neklyudov, and Kaiming Zhao, *Stretching maps for tensors*
(`arXiv:2302.03160`):

1. **Direct-sum and swap identities (`lem:SumTensor`)**:
   - `isSimilar_tensorProductMap_swap`: `\rho_{\mu_1, \nu_1}(C_1 \otimes D_1)` is
     permutation-similar to `\rho_{\nu_1, \mu_1}(D_1 \otimes C_1)`.
   - `isSimilar_tensorProductMap_blockDiagTwo`:
     `\rho_{\mu_1 + \mu_2, \nu_1 + \nu_2}((C_1 \oplus C_2) \otimes (D_1 \oplus D_2))`
     is permutation-similar to the four-block direct sum
     `\rho_{\mu_1, \nu_1}(C_1 \otimes D_1) \oplus \rho_{\mu_1, \nu_2}(C_1 \otimes D_2) \oplus
     \rho_{\mu_2, \nu_1}(C_2 \otimes D_1) \oplus \rho_{\mu_2, \nu_2}(C_2 \otimes D_2)`.
2. **Explicit four-sum matrix formula (`thm:JF` / `eqn:Classification` and Remarks)**:
   - `tensorProductMap_jordanDirectSum_eq`: exact four-sum matrix-unit expansion of
     `\rho_{\overline{\mu}_m, \overline{\nu}_n}(C \otimes D)` for
     `C = \bigoplus_{l} J_{\mu_l}(a_l)` and `D = \bigoplus_{s} J_{\nu_s}(b_s)`.
   - `tensorProductMap_upperJordanBlock_eq` and `tensorProductMap_upperJordanBlock_not_comm`:
     single-block specialization and non-commutativity witness
     `\rho_{2,2}(J_2(1) \otimes J_2(0)) \neq \rho_{2,2}(J_2(0) \otimes J_2(1))`.
3. **Jordan canonical form for zero-eigenvalue factors over `ℂ` (Theorem Parts 2–4)**:
   - `isSimilar_tensorProductMap_jordan_right_zero` (`a \neq 0`, `b = 0`):
     `\rho_{p,q}(J_p(a) \otimes J_q(0)) \sim \bigoplus_{k=1}^p J_q(0)`, together with
     `erratum_jordan_right_zero_eig_false` documenting that the eigenvalue in `arXiv:2302.03160v1`
     is `0` rather than `a`.
   - `isSimilar_tensorProductMap_jordan_left_zero` (`a = 0`, `b \neq 0`):
     `\rho_{p,q}(J_p(0) \otimes J_q(b)) \sim \bigoplus_{k=1}^q J_p(0)`.
   - `isSimilar_tensorProductMap_jordan_nilpotent` (`a = b = 0`):
     `\rho_{p,q}(J_p(0) \otimes J_q(0)) \sim \bigoplus_{k=1}^{\min(p,q)-1} (J_k(0) \oplus J_k(0))
     \oplus \bigoplus_{k=1}^{|p-q|+1} J_{\min(p,q)}(0)`.

## Main declarations

* `Papers.«arxiv-2302.03160».blockDiagTwo`: two-block direct sum of square matrices.
* `Papers.«arxiv-2302.03160».isSimilar_tensorProductMap_swap`,
  `Papers.«arxiv-2302.03160».isSimilar_tensorProductMap_blockDiagTwo`: Lemma `lem:SumTensor`.
* `Papers.«arxiv-2302.03160».tensorProductMap_jordanDirectSum_eq`,
  `Papers.«arxiv-2302.03160».tensorProductMap_upperJordanBlock_eq`,
  `Papers.«arxiv-2302.03160».tensorProductMap_upperJordanBlock_not_comm`: Theorem `thm:JF` and
  Remarks.
* `Papers.«arxiv-2302.03160».isSimilar_tensorProductMap_jordan_right_zero`,
  `Papers.«arxiv-2302.03160».isSimilar_tensorProductMap_jordan_left_zero`,
  `Papers.«arxiv-2302.03160».isSimilar_tensorProductMap_jordan_nilpotent`,
  `Papers.«arxiv-2302.03160».erratum_jordan_right_zero_eig_false`: Jordan canonical forms when at
  least one Jordan block has eigenvalue `0`.
-/
@[expose] public section
namespace Papers.arxiv_2302_03160

open scoped Matrix TensorProduct Kronecker
/-! ### 1. Direct sums and Lemma `lem:SumTensor` -/
section DirectSumAndSwap

/-- Block sizes `(n₁, n₂)` for a two-block direct sum. -/
def twoBlockSize (n₁ n₂ : ℕ) (k : Fin 2) : ℕ :=
  match k with
  | 0 => n₁
  | 1 => n₂

/-- Block family `(A, B)` for a two-block direct sum. -/
def twoBlockMat {n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R)
    (k : Fin 2) : Matrix (Fin (twoBlockSize n₁ n₂ k)) (Fin (twoBlockSize n₁ n₂ k)) R :=
  match k with
  | 0 => A
  | 1 => B

theorem sum_twoBlockSize (n₁ n₂ : ℕ) : ∑ k, twoBlockSize n₁ n₂ k = n₁ + n₂ := by
  simp [Fin.sum_univ_two, twoBlockSize]

/-- Two-block direct sum `A \oplus B` as a `Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R`. -/
def blockDiagTwo {n₁ n₂ : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R :=
  Matrix.sigmaBlockDiag (twoBlockSize n₁ n₂) (sum_twoBlockSize n₁ n₂) (twoBlockMat A B)

private theorem castAdd_eq_finSigma_zero {n₁ n₂ : ℕ} (i : Fin n₁) :
    Fin.castAdd n₂ i =
      Fin.cast (sum_twoBlockSize n₁ n₂)
        (@finSigmaFinEquiv 2 (twoBlockSize n₁ n₂) ⟨(0 : Fin 2), i⟩) := by
  apply Fin.ext
  change (i : ℕ) = (@finSigmaFinEquiv 2 (twoBlockSize n₁ n₂) ⟨(0 : Fin 2), i⟩ : ℕ)
  simp [finSigmaFinEquiv_apply]

private theorem natAdd_eq_finSigma_one {n₁ n₂ : ℕ} (i : Fin n₂) :
    Fin.natAdd n₁ i =
      Fin.cast (sum_twoBlockSize n₁ n₂)
        (@finSigmaFinEquiv 2 (twoBlockSize n₁ n₂) ⟨(1 : Fin 2), i⟩) := by
  apply Fin.ext
  rw [Fin.val_natAdd, Fin.val_cast]
  have h := @finSigmaFinEquiv_apply 2 (twoBlockSize n₁ n₂) ⟨(1 : Fin 2), i⟩
  simpa [twoBlockSize, Nat.add_comm] using h.symm

@[simp]
theorem blockDiagTwo_apply_left {n₁ n₂ : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R)
    (i j : Fin n₁) :
    blockDiagTwo A B (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) = A i j := by
  rw [blockDiagTwo, castAdd_eq_finSigma_zero, castAdd_eq_finSigma_zero]
  exact Matrix.sigmaBlockDiag_apply_same (twoBlockSize n₁ n₂) (sum_twoBlockSize n₁ n₂)
    (twoBlockMat A B) 0 i j

@[simp]
theorem blockDiagTwo_apply_right {n₁ n₂ : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R)
    (i j : Fin n₂) :
    blockDiagTwo A B (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) = B i j := by
  rw [blockDiagTwo, natAdd_eq_finSigma_one, natAdd_eq_finSigma_one]
  exact Matrix.sigmaBlockDiag_apply_same (twoBlockSize n₁ n₂) (sum_twoBlockSize n₁ n₂)
    (twoBlockMat A B) 1 i j

@[simp]
theorem blockDiagTwo_apply_left_right {n₁ n₂ : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R)
    (i : Fin n₁) (j : Fin n₂) :
    blockDiagTwo A B (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) = 0 := by
  rw [blockDiagTwo, castAdd_eq_finSigma_zero, natAdd_eq_finSigma_one]
  exact Matrix.sigmaBlockDiag_apply_ne (twoBlockSize n₁ n₂) (sum_twoBlockSize n₁ n₂)
    (twoBlockMat A B) (by decide : (0 : Fin 2) ≠ 1) i j

@[simp]
theorem blockDiagTwo_apply_right_left {n₁ n₂ : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R)
    (i : Fin n₂) (j : Fin n₁) :
    blockDiagTwo A B (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) = 0 := by
  rw [blockDiagTwo, natAdd_eq_finSigma_one, castAdd_eq_finSigma_zero]
  exact Matrix.sigmaBlockDiag_apply_ne (twoBlockSize n₁ n₂) (sum_twoBlockSize n₁ n₂)
    (twoBlockMat A B) (by decide : (1 : Fin 2) ≠ 0) i j

/-- **Lemma `lem:SumTensor`(a)**: `\rho_{\mu_1, \nu_1}(C_1 \otimes D_1)` is similar to
`\rho_{\nu_1, \mu_1}(D_1 \otimes C_1)` via simultaneous row and column permutation. -/
theorem isSimilar_tensorProductMap_swap {μ₁ ν₁ : ℕ} {R : Type*} [CommSemiring R]
    (C₁ : Matrix (Fin μ₁) (Fin μ₁) R) (D₁ : Matrix (Fin ν₁) (Fin ν₁) R) :
    Matrix.IsSimilar
      (tensorProductMap ![μ₁, ν₁] (⨂ₜ[R] s : Fin 2, twoMat C₁ D₁ s))
      ((tensorProductMap ![ν₁, μ₁] (⨂ₜ[R] s : Fin 2, twoMat D₁ C₁ s)).reindex
        (finCongr (by simp [Fin.prod_univ_two, mul_comm]))
        (finCongr (by simp [Fin.prod_univ_two, mul_comm]))) := by
  have hdim : (∏ s : Fin 2, ![ν₁, μ₁] s) = ∏ s : Fin 2, ![μ₁, ν₁] s := by
    simp [Fin.prod_univ_two, mul_comm]
  let e : Fin (∏ s : Fin 2, ![ν₁, μ₁] s) ≃ Fin (∏ s : Fin 2, ![μ₁, ν₁] s) :=
    { toFun := fun I ↦
        let q := (Matrix.colMajorEquiv ![ν₁, μ₁]).symm I
        Matrix.colMajorEquiv ![μ₁, ν₁] (twoIdx (q 1) (q 0))
      invFun := fun J ↦
        let p := (Matrix.colMajorEquiv ![μ₁, ν₁]).symm J
        Matrix.colMajorEquiv ![ν₁, μ₁] (twoIdx (p 1) (p 0))
      left_inv := fun I ↦ by
        dsimp only
        set q := (Matrix.colMajorEquiv ![ν₁, μ₁]).symm I
        have hsymm :
            (Matrix.colMajorEquiv ![μ₁, ν₁]).symm
              (Matrix.colMajorEquiv ![μ₁, ν₁] (twoIdx (q 1) (q 0))) =
              twoIdx (q 1) (q 0) := Equiv.symm_apply_apply _ _
        rw [hsymm]
        have hq : twoIdx (Fin.cast (by simp) (q 0)) (Fin.cast (by simp) (q 1)) = q := by
          ext s; fin_cases s <;> rfl
        change (Matrix.colMajorEquiv ![ν₁, μ₁])
          (twoIdx (Fin.cast (by simp) (q 0)) (Fin.cast (by simp) (q 1))) = I
        rw [hq]
        exact Equiv.apply_symm_apply _ I
      right_inv := fun J ↦ by
        dsimp only
        set p := (Matrix.colMajorEquiv ![μ₁, ν₁]).symm J
        have hsymm :
            (Matrix.colMajorEquiv ![ν₁, μ₁]).symm
              (Matrix.colMajorEquiv ![ν₁, μ₁] (twoIdx (p 1) (p 0))) =
              twoIdx (p 1) (p 0) := Equiv.symm_apply_apply _ _
        rw [hsymm]
        have hp : twoIdx (Fin.cast (by simp) (p 0)) (Fin.cast (by simp) (p 1)) = p := by
          ext s; fin_cases s <;> rfl
        change (Matrix.colMajorEquiv ![μ₁, ν₁])
          (twoIdx (Fin.cast (by simp) (p 0)) (Fin.cast (by simp) (p 1))) = J
        rw [hp]
        exact Equiv.apply_symm_apply _ J }
  obtain ⟨e', hreindex⟩ :
      ∃ e' : Fin (∏ s : Fin 2, ![μ₁, ν₁] s) ≃ Fin (∏ s : Fin 2, ![μ₁, ν₁] s),
        (tensorProductMap ![μ₁, ν₁] (⨂ₜ[R] s : Fin 2, twoMat C₁ D₁ s)).reindex e' e' =
        (tensorProductMap ![ν₁, μ₁] (⨂ₜ[R] s : Fin 2, twoMat D₁ C₁ s)).reindex
          (finCongr hdim) (finCongr hdim) := by
    refine ⟨e.symm.trans (finCongr hdim), ?_⟩
    ext I J
    obtain ⟨I₀, rfl⟩ := (finCongr hdim).surjective I
    obtain ⟨J₀, rfl⟩ := (finCongr hdim).surjective J
    have he₁ : (e.symm.trans (finCongr hdim)).symm (finCongr hdim I₀) = e I₀ := by simp
    have he₂ : (e.symm.trans (finCongr hdim)).symm (finCongr hdim J₀) = e J₀ := by simp
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, he₁, he₂,
      tensorProductMap_tprod_apply, Fin.prod_univ_two, twoMat_zero, twoMat_one,
      e, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    change C₁ ((Matrix.colMajorEquiv ![ν₁, μ₁]).symm I₀ 1)
          ((Matrix.colMajorEquiv ![ν₁, μ₁]).symm J₀ 1) *
        D₁ ((Matrix.colMajorEquiv ![ν₁, μ₁]).symm I₀ 0)
          ((Matrix.colMajorEquiv ![ν₁, μ₁]).symm J₀ 0) =
      D₁ ((Matrix.colMajorEquiv ![ν₁, μ₁]).symm I₀ 0)
        ((Matrix.colMajorEquiv ![ν₁, μ₁]).symm J₀ 0) *
      C₁ ((Matrix.colMajorEquiv ![ν₁, μ₁]).symm I₀ 1)
        ((Matrix.colMajorEquiv ![ν₁, μ₁]).symm J₀ 1)
    exact mul_comm _ _
  rw [← hreindex]
  exact Matrix.IsSimilar.reindex e' _

/-- Block sizes `(μ₁ν₁, μ₁ν₂, μ₂ν₁, μ₂ν₂)` for a four-block direct sum. -/
def fourBlockSize (μ₁ μ₂ ν₁ ν₂ : ℕ) (k : Fin 4) : ℕ :=
  match k with
  | 0 => ∏ s : Fin 2, ![μ₁, ν₁] s
  | 1 => ∏ s : Fin 2, ![μ₁, ν₂] s
  | 2 => ∏ s : Fin 2, ![μ₂, ν₁] s
  | 3 => ∏ s : Fin 2, ![μ₂, ν₂] s

/-- Four-block tensor-product family `(\rho(C_a \otimes D_b))_{a,b \in \{1,2\}}`. -/
noncomputable def fourBlockMat {μ₁ μ₂ ν₁ ν₂ : ℕ} {R : Type*} [CommSemiring R]
    (C₁ : Matrix (Fin μ₁) (Fin μ₁) R) (C₂ : Matrix (Fin μ₂) (Fin μ₂) R)
    (D₁ : Matrix (Fin ν₁) (Fin ν₁) R) (D₂ : Matrix (Fin ν₂) (Fin ν₂) R)
    (k : Fin 4) :
    Matrix (Fin (fourBlockSize μ₁ μ₂ ν₁ ν₂ k)) (Fin (fourBlockSize μ₁ μ₂ ν₁ ν₂ k)) R :=
  match k with
  | 0 => tensorProductMap ![μ₁, ν₁] (⨂ₜ[R] s : Fin 2, twoMat C₁ D₁ s)
  | 1 => tensorProductMap ![μ₁, ν₂] (⨂ₜ[R] s : Fin 2, twoMat C₁ D₂ s)
  | 2 => tensorProductMap ![μ₂, ν₁] (⨂ₜ[R] s : Fin 2, twoMat C₂ D₁ s)
  | 3 => tensorProductMap ![μ₂, ν₂] (⨂ₜ[R] s : Fin 2, twoMat C₂ D₂ s)

theorem sum_fourBlockSize (μ₁ μ₂ ν₁ ν₂ : ℕ) :
    ∑ k, fourBlockSize μ₁ μ₂ ν₁ ν₂ k = ∏ s : Fin 2, ![μ₁ + μ₂, ν₁ + ν₂] s := by
  simp [fourBlockSize, Fin.sum_univ_four, Fin.prod_univ_two]
  ring

private def blockSumToFun (μ₁ μ₂ ν₁ ν₂ : ℕ)
    (x : Σ k : Fin 4, Fin (fourBlockSize μ₁ μ₂ ν₁ ν₂ k)) :
    Fin (∏ s : Fin 2, ![μ₁ + μ₂, ν₁ + ν₂] s) :=
  match x with
  | ⟨0, I⟩ =>
    let p := (Matrix.colMajorEquiv ![μ₁, ν₁]).symm I
    Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]
      (twoIdx (Fin.castAdd μ₂ (p 0)) (Fin.castAdd ν₂ (p 1)))
  | ⟨1, I⟩ =>
    let p := (Matrix.colMajorEquiv ![μ₁, ν₂]).symm I
    Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]
      (twoIdx (Fin.castAdd μ₂ (p 0)) (Fin.natAdd ν₁ (p 1)))
  | ⟨2, I⟩ =>
    let p := (Matrix.colMajorEquiv ![μ₂, ν₁]).symm I
    Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]
      (twoIdx (Fin.natAdd μ₁ (p 0)) (Fin.castAdd ν₂ (p 1)))
  | ⟨3, I⟩ =>
    let p := (Matrix.colMajorEquiv ![μ₂, ν₂]).symm I
    Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]
      (twoIdx (Fin.natAdd μ₁ (p 0)) (Fin.natAdd ν₁ (p 1)))

private def blockSumInvFun (μ₁ μ₂ ν₁ ν₂ : ℕ)
    (J : Fin (∏ s : Fin 2, ![μ₁ + μ₂, ν₁ + ν₂] s)) :
    Σ k : Fin 4, Fin (fourBlockSize μ₁ μ₂ ν₁ ν₂ k) :=
  let q := (Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]).symm J
  let i : ℕ := (q 0 : ℕ)
  let j : ℕ := (q 1 : ℕ)
  have hi_lt : i < μ₁ + μ₂ := (q 0).isLt
  have hj_lt : j < ν₁ + ν₂ := (q 1).isLt
  if hi : i < μ₁ then
    if hj : j < ν₁ then
      ⟨0, Matrix.colMajorEquiv ![μ₁, ν₁] (twoIdx ⟨i, hi⟩ ⟨j, hj⟩)⟩
    else
      ⟨1, Matrix.colMajorEquiv ![μ₁, ν₂] (twoIdx ⟨i, hi⟩ ⟨j - ν₁, by omega⟩)⟩
  else
    if hj : j < ν₁ then
      ⟨2, Matrix.colMajorEquiv ![μ₂, ν₁] (twoIdx ⟨i - μ₁, by omega⟩ ⟨j, hj⟩)⟩
    else
      ⟨3, Matrix.colMajorEquiv ![μ₂, ν₂] (twoIdx ⟨i - μ₁, by omega⟩ ⟨j - ν₁, by omega⟩)⟩

private theorem blockSum_right_inv (μ₁ μ₂ ν₁ ν₂ : ℕ) :
    Function.RightInverse (blockSumInvFun μ₁ μ₂ ν₁ ν₂) (blockSumToFun μ₁ μ₂ ν₁ ν₂) := by
  intro J
  have hq0 : ((Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]).symm J 0 : ℕ) < μ₁ + μ₂ :=
    ((Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]).symm J 0).isLt
  have hq1 : ((Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]).symm J 1 : ℕ) < ν₁ + ν₂ :=
    ((Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]).symm J 1).isLt
  dsimp only [blockSumInvFun]
  by_cases hi : ((Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]).symm J 0 : ℕ) < μ₁ <;>
    by_cases hj : ((Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]).symm J 1 : ℕ) < ν₁
  · simp only [hi, hj, ↓reduceDIte, blockSumToFun, Equiv.symm_apply_apply,
      twoIdx_zero, twoIdx_one]
    have hq : twoIdx (Fin.castAdd μ₂ ⟨_, hi⟩) (Fin.castAdd ν₂ ⟨_, hj⟩) =
        (Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]).symm J := by
      funext s; fin_cases s <;> rfl
    rw [hq, Equiv.apply_symm_apply]
  · simp only [hi, hj, ↓reduceDIte, blockSumToFun, Equiv.symm_apply_apply,
      twoIdx_zero, twoIdx_one]
    have hq : twoIdx (Fin.castAdd μ₂ ⟨_, hi⟩)
        (Fin.natAdd ν₁ ⟨((Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]).symm J 1 : ℕ) - ν₁,
          by omega⟩) = (Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]).symm J := by
      funext s; fin_cases s
      · rfl
      · apply Fin.ext; dsimp only [Fin.natAdd]; exact Nat.add_sub_of_le (Nat.not_lt.mp hj)
    rw [hq, Equiv.apply_symm_apply]
  · simp only [hi, hj, ↓reduceDIte, blockSumToFun, Equiv.symm_apply_apply,
      twoIdx_zero, twoIdx_one]
    have hq : twoIdx
        (Fin.natAdd μ₁ ⟨((Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]).symm J 0 : ℕ) - μ₁,
          by omega⟩)
        (Fin.castAdd ν₂ ⟨_, hj⟩) = (Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]).symm J := by
      funext s; fin_cases s
      · apply Fin.ext; dsimp only [Fin.natAdd]; exact Nat.add_sub_of_le (Nat.not_lt.mp hi)
      · rfl
    rw [hq, Equiv.apply_symm_apply]
  · simp only [hi, hj, ↓reduceDIte, blockSumToFun, Equiv.symm_apply_apply,
      twoIdx_zero, twoIdx_one]
    have hq : twoIdx
        (Fin.natAdd μ₁ ⟨((Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]).symm J 0 : ℕ) - μ₁,
          by omega⟩)
        (Fin.natAdd ν₁ ⟨((Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]).symm J 1 : ℕ) - ν₁,
          by omega⟩) = (Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]).symm J := by
      funext s; fin_cases s
      · apply Fin.ext; dsimp only [Fin.natAdd]; exact Nat.add_sub_of_le (Nat.not_lt.mp hi)
      · apply Fin.ext; dsimp only [Fin.natAdd]; exact Nat.add_sub_of_le (Nat.not_lt.mp hj)
    rw [hq, Equiv.apply_symm_apply]

private theorem blockSum_toFun_injective (μ₁ μ₂ ν₁ ν₂ : ℕ) :
    Function.Injective (blockSumToFun μ₁ μ₂ ν₁ ν₂) := by
  rintro ⟨k₁, I₁⟩ ⟨k₂, I₂⟩ h
  fin_cases k₁ <;> fin_cases k₂ <;>
    (simp only [blockSumToFun] at h
     have h' := (Matrix.colMajorEquiv ![μ₁ + μ₂, ν₁ + ν₂]).injective h
     have h0 := congrArg Fin.val (congrFun h' 0)
     have h1 := congrArg Fin.val (congrFun h' 1)
     have hi₁ := ((Matrix.colMajorEquiv _).symm I₁ 0).isLt
     have hj₁ := ((Matrix.colMajorEquiv _).symm I₁ 1).isLt
     have hi₂ := ((Matrix.colMajorEquiv _).symm I₂ 0).isLt
     have hj₂ := ((Matrix.colMajorEquiv _).symm I₂ 1).isLt
     simp only [twoIdx_zero, twoIdx_one] at h0 h1
     dsimp only [Fin.castAdd, Fin.castLE, Fin.natAdd, Matrix.cons_val_zero,
       Matrix.cons_val_one] at h0 h1 hi₁ hj₁ hi₂ hj₂
     first
     | omega
     | (congr 1; apply (Matrix.colMajorEquiv _).symm.injective
        funext s; fin_cases s
        · apply Fin.ext
          change ((Matrix.colMajorEquiv _).symm I₁ 0 : ℕ) =
            ((Matrix.colMajorEquiv _).symm I₂ 0 : ℕ)
          omega
        · apply Fin.ext
          change ((Matrix.colMajorEquiv _).symm I₁ 1 : ℕ) =
            ((Matrix.colMajorEquiv _).symm I₂ 1 : ℕ)
          omega))

private def blockSumIndexEquiv (μ₁ μ₂ ν₁ ν₂ : ℕ) :
    (Σ k : Fin 4, Fin (fourBlockSize μ₁ μ₂ ν₁ ν₂ k)) ≃
      Fin (∏ s : Fin 2, ![μ₁ + μ₂, ν₁ + ν₂] s) where
  toFun := blockSumToFun μ₁ μ₂ ν₁ ν₂
  invFun := blockSumInvFun μ₁ μ₂ ν₁ ν₂
  left_inv := (blockSum_right_inv μ₁ μ₂ ν₁ ν₂).leftInverse_of_injective
    (blockSum_toFun_injective μ₁ μ₂ ν₁ ν₂)
  right_inv := blockSum_right_inv μ₁ μ₂ ν₁ ν₂

/-- **Lemma `lem:SumTensor`(b)**:
`\rho_{\mu_1 + \mu_2, \nu_1 + \nu_2}((C_1 \oplus C_2) \otimes (D_1 \oplus D_2))` is similar to
`\rho_{\mu_1, \nu_1}(C_1 \otimes D_1) \oplus \rho_{\mu_1, \nu_2}(C_1 \otimes D_2) \oplus
\rho_{\mu_2, \nu_1}(C_2 \otimes D_1) \oplus \rho_{\mu_2, \nu_2}(C_2 \otimes D_2)`. -/
theorem isSimilar_tensorProductMap_blockDiagTwo {μ₁ μ₂ ν₁ ν₂ : ℕ} {R : Type*} [CommSemiring R]
    (C₁ : Matrix (Fin μ₁) (Fin μ₁) R) (C₂ : Matrix (Fin μ₂) (Fin μ₂) R)
    (D₁ : Matrix (Fin ν₁) (Fin ν₁) R) (D₂ : Matrix (Fin ν₂) (Fin ν₂) R) :
    Matrix.IsSimilar
      (tensorProductMap ![μ₁ + μ₂, ν₁ + ν₂]
        (⨂ₜ[R] s : Fin 2, twoMat (blockDiagTwo C₁ C₂) (blockDiagTwo D₁ D₂) s))
      (Matrix.sigmaBlockDiag (fourBlockSize μ₁ μ₂ ν₁ ν₂) (sum_fourBlockSize μ₁ μ₂ ν₁ ν₂)
        (fourBlockMat C₁ C₂ D₁ D₂)) := by
  obtain ⟨e, hreindex⟩ :
      ∃ e : Fin (∏ s : Fin 2, ![μ₁ + μ₂, ν₁ + ν₂] s) ≃
        Fin (∏ s : Fin 2, ![μ₁ + μ₂, ν₁ + ν₂] s),
        (tensorProductMap ![μ₁ + μ₂, ν₁ + ν₂]
          (⨂ₜ[R] s : Fin 2, twoMat (blockDiagTwo C₁ C₂) (blockDiagTwo D₁ D₂) s)).reindex e e =
        Matrix.sigmaBlockDiag (fourBlockSize μ₁ μ₂ ν₁ ν₂) (sum_fourBlockSize μ₁ μ₂ ν₁ ν₂)
          (fourBlockMat C₁ C₂ D₁ D₂) := by
    refine ⟨((blockSumIndexEquiv μ₁ μ₂ ν₁ ν₂).symm.trans finSigmaFinEquiv).trans
      (finCongr (sum_fourBlockSize μ₁ μ₂ ν₁ ν₂)), ?_⟩
    ext A B
    obtain ⟨⟨k₁, I₁⟩, rfl⟩ :=
      (finSigmaFinEquiv.trans (finCongr (sum_fourBlockSize μ₁ μ₂ ν₁ ν₂))).surjective A
    obtain ⟨⟨k₂, I₂⟩, rfl⟩ :=
      (finSigmaFinEquiv.trans (finCongr (sum_fourBlockSize μ₁ μ₂ ν₁ ν₂))).surjective B
    have he₁ : (((blockSumIndexEquiv μ₁ μ₂ ν₁ ν₂).symm.trans finSigmaFinEquiv).trans
        (finCongr (sum_fourBlockSize μ₁ μ₂ ν₁ ν₂))).symm
        (Fin.cast (sum_fourBlockSize μ₁ μ₂ ν₁ ν₂) (finSigmaFinEquiv ⟨k₁, I₁⟩)) =
        blockSumIndexEquiv μ₁ μ₂ ν₁ ν₂ ⟨k₁, I₁⟩ := by
      simp
    have he₂ : (((blockSumIndexEquiv μ₁ μ₂ ν₁ ν₂).symm.trans finSigmaFinEquiv).trans
        (finCongr (sum_fourBlockSize μ₁ μ₂ ν₁ ν₂))).symm
        (Fin.cast (sum_fourBlockSize μ₁ μ₂ ν₁ ν₂) (finSigmaFinEquiv ⟨k₂, I₂⟩)) =
        blockSumIndexEquiv μ₁ μ₂ ν₁ ν₂ ⟨k₂, I₂⟩ := by
      simp
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply, finCongr_apply,
      he₁, he₂]
    clear he₁ he₂
    have hblock (k : Fin 4) (I : Fin (fourBlockSize μ₁ μ₂ ν₁ ν₂ k)) :
        blockSumIndexEquiv μ₁ μ₂ ν₁ ν₂ ⟨k, I⟩ = blockSumToFun μ₁ μ₂ ν₁ ν₂ ⟨k, I⟩ := rfl
    by_cases hk : k₁ = k₂
    · subst hk
      rw [Matrix.sigmaBlockDiag_apply_same (fourBlockSize μ₁ μ₂ ν₁ ν₂)
        (sum_fourBlockSize μ₁ μ₂ ν₁ ν₂)]
      fin_cases k₁ <;>
        (dsimp only [fourBlockMat]
         simp only [hblock, blockSumToFun, tensorProductMap_tprod_apply,
           Fin.prod_univ_two, twoMat_zero, twoMat_one, twoIdx_zero, twoIdx_one,
           Equiv.symm_apply_apply])
      · refine (congrArg₂ (· * ·)
          (blockDiagTwo_apply_left C₁ C₂ _ _) (blockDiagTwo_apply_left D₁ D₂ _ _)).trans ?_
        refine Eq.trans ?_ (tensorProductMap_tprod_apply ![μ₁, ν₁] (twoMat C₁ D₁) I₁ I₂).symm
        simp only [Fin.prod_univ_two, twoMat_zero, twoMat_one]
      · refine (congrArg₂ (· * ·)
          (blockDiagTwo_apply_left C₁ C₂ _ _) (blockDiagTwo_apply_right D₁ D₂ _ _)).trans ?_
        refine Eq.trans ?_ (tensorProductMap_tprod_apply ![μ₁, ν₂] (twoMat C₁ D₂) I₁ I₂).symm
        simp only [Fin.prod_univ_two, twoMat_zero, twoMat_one]
      · refine (congrArg₂ (· * ·)
          (blockDiagTwo_apply_right C₁ C₂ _ _) (blockDiagTwo_apply_left D₁ D₂ _ _)).trans ?_
        refine Eq.trans ?_ (tensorProductMap_tprod_apply ![μ₂, ν₁] (twoMat C₂ D₁) I₁ I₂).symm
        simp only [Fin.prod_univ_two, twoMat_zero, twoMat_one]
      · refine (congrArg₂ (· * ·)
          (blockDiagTwo_apply_right C₁ C₂ _ _) (blockDiagTwo_apply_right D₁ D₂ _ _)).trans ?_
        refine Eq.trans ?_ (tensorProductMap_tprod_apply ![μ₂, ν₂] (twoMat C₂ D₂) I₁ I₂).symm
        simp only [Fin.prod_univ_two, twoMat_zero, twoMat_one]
    · rw [Matrix.sigmaBlockDiag_apply_ne (fourBlockSize μ₁ μ₂ ν₁ ν₂)
        (sum_fourBlockSize μ₁ μ₂ ν₁ ν₂) _ hk]
      fin_cases k₁ <;> fin_cases k₂ <;>
        try exact absurd rfl hk
      all_goals
        simp only [hblock, blockSumToFun, tensorProductMap_tprod_apply, Fin.prod_univ_two,
          twoMat_zero, twoMat_one, twoIdx_zero, twoIdx_one, Equiv.symm_apply_apply]
      · exact mul_eq_zero_of_right _ (blockDiagTwo_apply_left_right D₁ D₂ _ _)
      · exact mul_eq_zero_of_left (blockDiagTwo_apply_left_right C₁ C₂ _ _) _
      · exact mul_eq_zero_of_left (blockDiagTwo_apply_left_right C₁ C₂ _ _) _
      · exact mul_eq_zero_of_right _ (blockDiagTwo_apply_right_left D₁ D₂ _ _)
      · exact mul_eq_zero_of_left (blockDiagTwo_apply_left_right C₁ C₂ _ _) _
      · exact mul_eq_zero_of_left (blockDiagTwo_apply_left_right C₁ C₂ _ _) _
      · exact mul_eq_zero_of_left (blockDiagTwo_apply_right_left C₁ C₂ _ _) _
      · exact mul_eq_zero_of_left (blockDiagTwo_apply_right_left C₁ C₂ _ _) _
      · exact mul_eq_zero_of_right _ (blockDiagTwo_apply_left_right D₁ D₂ _ _)
      · exact mul_eq_zero_of_left (blockDiagTwo_apply_right_left C₁ C₂ _ _) _
      · exact mul_eq_zero_of_left (blockDiagTwo_apply_right_left C₁ C₂ _ _) _
      · exact mul_eq_zero_of_right _ (blockDiagTwo_apply_right_left D₁ D₂ _ _)
  rw [← hreindex]
  exact Matrix.IsSimilar.reindex e _

end DirectSumAndSwap

/-! ### 2. Theorem `thm:JF` (`eqn:Classification`) and single-block Remarks -/

section ClassificationFormula

/-- **Theorem `thm:JF` (`eqn:Classification`)**: explicit four-sum matrix-unit expansion of
`\rho_{\overline{\mu}_m, \overline{\nu}_n}(C \otimes D)` where
`C = \bigoplus_{l} J_{\mu_l}(a_l)` and `D = \bigoplus_{s} J_{\nu_s}(b_s)`. -/
theorem tensorProductMap_jordanDirectSum_eq {m n : ℕ} {R : Type*} [CommRing R]
    (μ : Fin m → ℕ) (a : Fin m → R) (ν : Fin n → ℕ) (b : Fin n → R)
    {M N : ℕ} (hM : ∑ l, μ l = M) (hN : ∑ s, ν s = N) :
    let C := Matrix.jordanNormalMatrix μ a hM
    let D := Matrix.jordanNormalMatrix ν b hN
    let idx (l : Fin m) (s : Fin n) (i : Fin (μ l)) (j : Fin (ν s)) :
        Fin (∏ t : Fin 2, ![M, N] t) :=
      Matrix.colMajorEquiv ![M, N]
        (twoIdx (Fin.cast hM (finSigmaFinEquiv ⟨l, i⟩))
          (Fin.cast hN (finSigmaFinEquiv ⟨s, j⟩)))
    tensorProductMap ![M, N] (⨂ₜ[R] t : Fin 2, twoMat C D t) =
      (∑ l : Fin m, ∑ s : Fin n, (a l * b s) •
        ∑ i : Fin (μ l), ∑ j : Fin (ν s),
          Matrix.single (idx l s i j) (idx l s i j) (1 : R)) +
      (∑ l : Fin m, ∑ s : Fin n, (b s) •
        ∑ i : Fin (μ l - 1), ∑ j : Fin (ν s),
          Matrix.single
            (idx l s ⟨i, by omega⟩ j)
            (idx l s ⟨i + 1, by omega⟩ j) (1 : R)) +
      (∑ l : Fin m, ∑ s : Fin n, (a l) •
        ∑ i : Fin (μ l), ∑ j : Fin (ν s - 1),
          Matrix.single
            (idx l s i ⟨j, by omega⟩)
            (idx l s i ⟨j + 1, by omega⟩) (1 : R)) +
      (∑ l : Fin m, ∑ s : Fin n,
        ∑ i : Fin (μ l - 1), ∑ j : Fin (ν s - 1),
          Matrix.single
            (idx l s ⟨i, by omega⟩ ⟨j, by omega⟩)
            (idx l s ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩) (1 : R)) := by
  intro C D idx
  let eM : (Σ l : Fin m, Fin (μ l)) ≃ Fin M := finSigmaFinEquiv.trans (finCongr hM)
  let eN : (Σ s : Fin n, Fin (ν s)) ≃ Fin N := finSigmaFinEquiv.trans (finCongr hN)
  ext I J
  obtain ⟨⟨l₁, i₁⟩, hi₁⟩ := eM.surjective ((Matrix.colMajorEquiv ![M, N]).symm I 0)
  obtain ⟨⟨s₁, j₁⟩, hj₁⟩ := eN.surjective ((Matrix.colMajorEquiv ![M, N]).symm I 1)
  obtain ⟨⟨l₂, i₂⟩, hi₂⟩ := eM.surjective ((Matrix.colMajorEquiv ![M, N]).symm J 0)
  obtain ⟨⟨s₂, j₂⟩, hj₂⟩ := eN.surjective ((Matrix.colMajorEquiv ![M, N]).symm J 1)
  have hI : I = idx l₁ s₁ i₁ j₁ := by
    apply (Matrix.colMajorEquiv ![M, N]).symm.injective
    funext t
    fin_cases t
    · rw [Equiv.symm_apply_apply]; exact hi₁.symm
    · rw [Equiv.symm_apply_apply]; exact hj₁.symm
  have hJ : J = idx l₂ s₂ i₂ j₂ := by
    apply (Matrix.colMajorEquiv ![M, N]).symm.injective
    funext t
    fin_cases t
    · rw [Equiv.symm_apply_apply]; exact hi₂.symm
    · rw [Equiv.symm_apply_apply]; exact hj₂.symm
  have hidx_inj : ∀ {l l' s s' i i' j j'},
      idx l s i j = idx l' s' i' j' ↔ l = l' ∧ s = s' ∧ HEq i i' ∧ HEq j j' := by
    intro l l' s s' i i' j j'
    constructor
    · intro h
      have h0 := congrFun ((Matrix.colMajorEquiv ![M, N]).injective h) 0
      have h1 := congrFun ((Matrix.colMajorEquiv ![M, N]).injective h) 1
      simp only [twoIdx_zero, twoIdx_one] at h0 h1
      have hm := eM.injective h0
      have hn := eN.injective h1
      exact ⟨Sigma.mk.inj_iff.mp hm |>.1, Sigma.mk.inj_iff.mp hn |>.1,
        Sigma.mk.inj_iff.mp hm |>.2, Sigma.mk.inj_iff.mp hn |>.2⟩
    · rintro ⟨rfl, rfl, hi, hj⟩
      cases hi; cases hj; rfl
  have hsingle_apply : ∀ {l s} {ir ic : Fin (μ l)} {jr jc : Fin (ν s)},
      Matrix.single (idx l s ir jr) (idx l s ic jc) (1 : R)
        (idx l₁ s₁ i₁ j₁) (idx l₂ s₂ i₂ j₂) =
      if hl : l = l₁ ∧ l = l₂ ∧ s = s₁ ∧ s = s₂ then
        if (ir : ℕ) = (i₁ : ℕ) ∧ (jr : ℕ) = (j₁ : ℕ) ∧
           (ic : ℕ) = (i₂ : ℕ) ∧ (jc : ℕ) = (j₂ : ℕ) then 1 else 0
      else 0 := by
    intro l s ir ic jr jc
    rw [Matrix.single_apply]
    by_cases hl : l = l₁ ∧ l = l₂ ∧ s = s₁ ∧ s = s₂
    · rw [dite_eq_left_iff.mpr fun h ↦ absurd hl h]
      rcases hl with ⟨hl1, hl2, hs1, hs2⟩
      have hir_iff : (idx l s ir jr = idx l₁ s₁ i₁ j₁) ↔
          (ir : ℕ) = (i₁ : ℕ) ∧ (jr : ℕ) = (j₁ : ℕ) := by
        rw [hidx_inj, Fin.heq_ext_iff (congrArg μ hl1), Fin.heq_ext_iff (congrArg ν hs1)]
        exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hl1, hs1, h⟩⟩
      have hic_iff : (idx l s ic jc = idx l₂ s₂ i₂ j₂) ↔
          (ic : ℕ) = (i₂ : ℕ) ∧ (jc : ℕ) = (j₂ : ℕ) := by
        rw [hidx_inj, Fin.heq_ext_iff (congrArg μ hl2), Fin.heq_ext_iff (congrArg ν hs2)]
        exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hl2, hs2, h⟩⟩
      simp only [hir_iff, hic_iff, and_assoc]
    · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hl]
      refine ite_eq_right_iff.mpr fun h ↦ False.elim (hl ?_)
      rw [hidx_inj, hidx_inj] at h
      exact ⟨h.1.1, h.2.1, h.1.2.1, h.2.2.1⟩
  have hC : C (Fin.cast hM (finSigmaFinEquiv ⟨l₁, i₁⟩))
      (Fin.cast hM (finSigmaFinEquiv ⟨l₂, i₂⟩)) =
      if hl : l₁ = l₂ then
        Matrix.upperJordanBlock (μ l₁) (a l₁) i₁ (hl ▸ i₂)
      else 0 := by
    by_cases hl : l₁ = l₂
    · subst hl; simp [C, Matrix.jordanNormalMatrix_apply_same]
    · simp [C, hl, Matrix.jordanNormalMatrix_apply_ne _ _ _ hl]
  have hD : D (Fin.cast hN (finSigmaFinEquiv ⟨s₁, j₁⟩))
      (Fin.cast hN (finSigmaFinEquiv ⟨s₂, j₂⟩)) =
      if hs : s₁ = s₂ then
        Matrix.upperJordanBlock (ν s₁) (b s₁) j₁ (hs ▸ j₂)
      else 0 := by
    by_cases hs : s₁ = s₂
    · subst hs; simp [D, Matrix.jordanNormalMatrix_apply_same]
    · simp [D, hs, Matrix.jordanNormalMatrix_apply_ne _ _ _ hs]
  rw [hI, hJ]
  simp only [tensorProductMap_tprod_apply, Fin.prod_univ_two, twoMat_zero, twoMat_one,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hsingle_apply]
  dsimp only [idx]
  simp only [Equiv.symm_apply_apply, twoIdx_zero, twoIdx_one, hC, hD]
  clear hi₁ hj₁ hi₂ hj₂ eM eN hI hJ hC hD
  by_cases hl : l₁ = l₂
  · subst hl
    by_cases hs : s₁ = s₂
    · subst hs
      simp only [↓reduceDIte, Matrix.upperJordanBlock_apply]
      have ht1 :
          (∑ l : Fin m, ∑ s : Fin n, a l * b s *
            ∑ i : Fin (μ l), ∑ j : Fin (ν s),
              if h : l = l₁ ∧ l = l₁ ∧ s = s₁ ∧ s = s₁ then
                if (i : ℕ) = (i₁ : ℕ) ∧ (j : ℕ) = (j₁ : ℕ) ∧
                   (i : ℕ) = (i₂ : ℕ) ∧ (j : ℕ) = (j₂ : ℕ) then (1 : R) else 0
              else 0) =
          if (i₁ : ℕ) = (i₂ : ℕ) ∧ (j₁ : ℕ) = (j₂ : ℕ) then a l₁ * b s₁ else 0 := by
        rw [Finset.sum_eq_single l₁ _ (fun h ↦ False.elim (h (Finset.mem_univ _))),
          Finset.sum_eq_single s₁ _ (fun h ↦ False.elim (h (Finset.mem_univ _))),
          Finset.sum_eq_single i₁ _ (fun h ↦ False.elim (h (Finset.mem_univ _))),
          Finset.sum_eq_single j₁ _ (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        · by_cases hi : (i₁ : ℕ) = (i₂ : ℕ) <;> by_cases hj : (j₁ : ℕ) = (j₂ : ℕ) <;>
            simp [hi, hj]
        · intro j _ hj; simp [(Fin.val_inj.ne).mpr hj]
        · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [(Fin.val_inj.ne).mpr hi]
        · intro s _ hs; simp [hs]
        · intro l _ hl; refine Finset.sum_eq_zero fun s _ ↦ ?_; simp [hl]
      have ht2 :
          (∑ l : Fin m, ∑ s : Fin n, b s *
            ∑ i : Fin (μ l - 1), ∑ j : Fin (ν s),
              if h : l = l₁ ∧ l = l₁ ∧ s = s₁ ∧ s = s₁ then
                if (i : ℕ) = (i₁ : ℕ) ∧ (j : ℕ) = (j₁ : ℕ) ∧
                   (i : ℕ) + 1 = (i₂ : ℕ) ∧ (j : ℕ) = (j₂ : ℕ) then (1 : R) else 0
              else 0) =
          if (i₂ : ℕ) = (i₁ : ℕ) + 1 ∧ (j₁ : ℕ) = (j₂ : ℕ) then b s₁ else 0 := by
        rw [Finset.sum_eq_single l₁ _ (fun h ↦ False.elim (h (Finset.mem_univ _))),
          Finset.sum_eq_single s₁ _ (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        · by_cases hi : (i₂ : ℕ) = (i₁ : ℕ) + 1
          · have hi_lt : (i₁ : ℕ) < μ l₁ - 1 := by omega
            rw [Finset.sum_eq_single ⟨i₁, hi_lt⟩ _ (fun h ↦ False.elim (h (Finset.mem_univ _))),
              Finset.sum_eq_single j₁ _ (fun h ↦ False.elim (h (Finset.mem_univ _)))]
            · by_cases hj : (j₁ : ℕ) = (j₂ : ℕ) <;> simp [hi, hj]
            · intro j _ hj; simp [(Fin.val_inj.ne).mpr hj]
            · intro i _ hne
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hne' : (i : ℕ) ≠ (i₁ : ℕ) := fun h ↦ hne (Fin.ext h)
              simp [hne']
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hi]
            refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦
              Finset.sum_eq_zero fun j _ ↦ ?_)
            exact dite_eq_right_iff.mpr fun _ ↦ ite_eq_right_iff.mpr fun h2 ↦
              False.elim (hi (by omega))
        · intro s _ hs; simp [hs]
        · intro l _ hl; refine Finset.sum_eq_zero fun s _ ↦ ?_; simp [hl]
      have ht3 :
          (∑ l : Fin m, ∑ s : Fin n, a l *
            ∑ i : Fin (μ l), ∑ j : Fin (ν s - 1),
              if h : l = l₁ ∧ l = l₁ ∧ s = s₁ ∧ s = s₁ then
                if (i : ℕ) = (i₁ : ℕ) ∧ (j : ℕ) = (j₁ : ℕ) ∧
                   (i : ℕ) = (i₂ : ℕ) ∧ (j : ℕ) + 1 = (j₂ : ℕ) then (1 : R) else 0
              else 0) =
          if (i₁ : ℕ) = (i₂ : ℕ) ∧ (j₂ : ℕ) = (j₁ : ℕ) + 1 then a l₁ else 0 := by
        rw [Finset.sum_eq_single l₁ _ (fun h ↦ False.elim (h (Finset.mem_univ _))),
          Finset.sum_eq_single s₁ _ (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        · by_cases hj : (j₂ : ℕ) = (j₁ : ℕ) + 1
          · have hj_lt : (j₁ : ℕ) < ν s₁ - 1 := by omega
            rw [Finset.sum_eq_single i₁ _ (fun h ↦ False.elim (h (Finset.mem_univ _))),
              Finset.sum_eq_single ⟨j₁, hj_lt⟩ _ (fun h ↦ False.elim (h (Finset.mem_univ _)))]
            · by_cases hi : (i₁ : ℕ) = (i₂ : ℕ) <;> simp [hi, hj]
            · intro j _ hne
              have hne' : (j : ℕ) ≠ (j₁ : ℕ) := fun h ↦ hne (Fin.ext h)
              simp [hne']
            · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [(Fin.val_inj.ne).mpr hi]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hj]
            refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦
              Finset.sum_eq_zero fun j _ ↦ ?_)
            exact dite_eq_right_iff.mpr fun _ ↦ ite_eq_right_iff.mpr fun h2 ↦
              False.elim (hj (by omega))
        · intro s _ hs; simp [hs]
        · intro l _ hl; refine Finset.sum_eq_zero fun s _ ↦ ?_; simp [hl]
      have ht4 :
          (∑ l : Fin m, ∑ s : Fin n,
            ∑ i : Fin (μ l - 1), ∑ j : Fin (ν s - 1),
              if h : l = l₁ ∧ l = l₁ ∧ s = s₁ ∧ s = s₁ then
                if (i : ℕ) = (i₁ : ℕ) ∧ (j : ℕ) = (j₁ : ℕ) ∧
                   (i : ℕ) + 1 = (i₂ : ℕ) ∧ (j : ℕ) + 1 = (j₂ : ℕ) then (1 : R) else 0
              else 0) =
          if (i₂ : ℕ) = (i₁ : ℕ) + 1 ∧ (j₂ : ℕ) = (j₁ : ℕ) + 1 then (1 : R) else 0 := by
        rw [Finset.sum_eq_single l₁ _ (fun h ↦ False.elim (h (Finset.mem_univ _))),
          Finset.sum_eq_single s₁ _ (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        · by_cases hij : (i₂ : ℕ) = (i₁ : ℕ) + 1 ∧ (j₂ : ℕ) = (j₁ : ℕ) + 1
          · have hi_lt : (i₁ : ℕ) < μ l₁ - 1 := by omega
            have hj_lt : (j₁ : ℕ) < ν s₁ - 1 := by omega
            rw [Finset.sum_eq_single ⟨i₁, hi_lt⟩ _ (fun h ↦ False.elim (h (Finset.mem_univ _))),
              Finset.sum_eq_single ⟨j₁, hj_lt⟩ _ (fun h ↦ False.elim (h (Finset.mem_univ _)))]
            · simp [hij]
            · intro j _ hne
              have hne' : (j : ℕ) ≠ (j₁ : ℕ) := fun h ↦ hne (Fin.ext h)
              simp [hne']
            · intro i _ hne
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hne' : (i : ℕ) ≠ (i₁ : ℕ) := fun h ↦ hne (Fin.ext h)
              simp [hne']
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
            refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
            exact dite_eq_right_iff.mpr fun _ ↦ ite_eq_right_iff.mpr fun h2 ↦
              False.elim (hij ⟨by omega, by omega⟩)
        · intro s _ hs; simp [hs]
        · intro l _ hl; refine Finset.sum_eq_zero fun s _ ↦ ?_; simp [hl]
      rw [ht1, ht2, ht3, ht4]
      simp only [Fin.ext_iff]
      by_cases hi : (i₁ : ℕ) = (i₂ : ℕ) <;> by_cases hj : (j₁ : ℕ) = (j₂ : ℕ)
      · have hi' : i₁ = i₂ := Fin.ext hi
        have hj' : j₁ = j₂ := Fin.ext hj
        subst hi'; subst hj'; simp
      · have hi' : i₁ = i₂ := Fin.ext hi
        subst hi'
        by_cases hj' : (j₂ : ℕ) = (j₁ : ℕ) + 1 <;> simp [hj, hj']
      · have hj' : j₁ = j₂ := Fin.ext hj
        subst hj'
        by_cases hi' : (i₂ : ℕ) = (i₁ : ℕ) + 1 <;> simp [hi, hi']
      · by_cases hi' : (i₂ : ℕ) = (i₁ : ℕ) + 1 <;> by_cases hj' : (j₂ : ℕ) = (j₁ : ℕ) + 1 <;>
          simp [hi, hj, hi', hj']
    · simp only [hs, ↓reduceDIte, mul_zero]
      have hz : ∀ (x : Fin m) (y : Fin n),
          ¬ (x = l₁ ∧ x = l₁ ∧ y = s₁ ∧ y = s₂) := by
        rintro x y ⟨_, _, rfl, h2⟩; exact hs h2
      simp [hz]
  · simp only [hl, ↓reduceDIte, zero_mul]
    have hz : ∀ (x : Fin m) (y : Fin n),
        ¬ (x = l₁ ∧ x = l₂ ∧ y = s₁ ∧ y = s₂) := by
      rintro x y ⟨rfl, h2, _, _⟩; exact hl h2
    simp [hz]

/-- Single-block specialization (Remark after Theorem `thm:JF`) of `\rho_{\mu,\nu}(J_\mu(a) \otimes
J_\nu(b))` as the four-term matrix-unit sum on `i \in \{0,\dots,\mu-1\}`,
`k \in \{0,\dots,\nu-1\}`. -/
theorem tensorProductMap_upperJordanBlock_eq {μ ν : ℕ} {R : Type*} [CommRing R] (a b : R) :
    let idx (i : Fin μ) (k : Fin ν) : Fin (∏ t : Fin 2, ![μ, ν] t) :=
      Matrix.colMajorEquiv ![μ, ν] (twoIdx i k)
    tensorProductMap ![μ, ν]
      (⨂ₜ[R] t : Fin 2, twoMat (Matrix.upperJordanBlock μ a) (Matrix.upperJordanBlock ν b) t) =
      (a * b) • (∑ i : Fin μ, ∑ k : Fin ν, Matrix.single (idx i k) (idx i k) (1 : R)) +
      b • (∑ i : Fin (μ - 1), ∑ k : Fin ν,
        Matrix.single (idx ⟨i, by omega⟩ k) (idx ⟨i + 1, by omega⟩ k) (1 : R)) +
      a • (∑ i : Fin μ, ∑ k : Fin (ν - 1),
        Matrix.single (idx i ⟨k, by omega⟩) (idx i ⟨k + 1, by omega⟩) (1 : R)) +
      (∑ i : Fin (μ - 1), ∑ k : Fin (ν - 1),
        Matrix.single (idx ⟨i, by omega⟩ ⟨k, by omega⟩)
          (idx ⟨i + 1, by omega⟩ ⟨k + 1, by omega⟩) (1 : R)) := by
  have h1 := tensorProductMap_jordanDirectSum_eq (R := R) (M := μ) (N := ν)
    ![μ] ![a] ![ν] ![b] (by simp) (by simp)
  have hcast1 : ∀ i : Fin μ,
      Fin.cast (by simp : ∑ l : Fin 1, ![μ] l = μ)
        (@finSigmaFinEquiv 1 ![μ] ⟨(0 : Fin 1), i⟩) = i := by
    intro i; apply Fin.ext
    change (@finSigmaFinEquiv 1 ![μ] ⟨(0 : Fin 1), i⟩ : ℕ) = (i : ℕ)
    simp [finSigmaFinEquiv_apply]
  have hcast2 : ∀ k : Fin ν,
      Fin.cast (by simp : ∑ s : Fin 1, ![ν] s = ν)
        (@finSigmaFinEquiv 1 ![ν] ⟨(0 : Fin 1), k⟩) = k := by
    intro k; apply Fin.ext
    change (@finSigmaFinEquiv 1 ![ν] ⟨(0 : Fin 1), k⟩ : ℕ) = (k : ℕ)
    simp [finSigmaFinEquiv_apply]
  rw [Matrix.jordanNormalMatrix_fin_one, Matrix.jordanNormalMatrix_fin_one] at h1
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, hcast1, hcast2] at h1
  exact h1

/-- Concrete witness (Remark after Theorem `thm:JF`) that
`\rho_{\mu,\nu}(J_\mu(a) \otimes J_\nu(b)) \neq \rho_{\nu,\mu}(J_\nu(b) \otimes J_\mu(a))`
when `\mu = \nu = 2 > 1` and `a = 1 \neq 0 = b`. -/
theorem tensorProductMap_upperJordanBlock_not_comm :
    tensorProductMap ![2, 2]
        (⨂ₜ[ℂ] t : Fin 2,
          twoMat (Matrix.upperJordanBlock 2 (1 : ℂ)) (Matrix.upperJordanBlock 2 (0 : ℂ)) t) ≠
      tensorProductMap ![2, 2]
        (⨂ₜ[ℂ] t : Fin 2,
          twoMat (Matrix.upperJordanBlock 2 (0 : ℂ)) (Matrix.upperJordanBlock 2 (1 : ℂ)) t) := by
  intro h
  let idx0 : Fin (∏ s : Fin 2, ![2, 2] s) := ⟨0, by simp [Fin.prod_univ_two]⟩
  let idx1 : Fin (∏ s : Fin 2, ![2, 2] s) := ⟨1, by simp [Fin.prod_univ_two]⟩
  have h01 := congrFun (congrFun h idx0) idx1
  have hc0 : (Matrix.colMajorEquiv ![2, 2]).symm idx0 = twoIdx 0 0 := by
    apply (Matrix.colMajorEquiv ![2, 2]).injective
    ext; simp [idx0, Matrix.val_colMajorEquiv, Fin.sum_univ_two]
  have hc1 : (Matrix.colMajorEquiv ![2, 2]).symm idx1 = twoIdx 1 0 := by
    apply (Matrix.colMajorEquiv ![2, 2]).injective
    ext; simp [idx1, Matrix.val_colMajorEquiv, Fin.sum_univ_two]
  simp only [tensorProductMap_tprod_apply, Fin.prod_univ_two, twoMat_zero, twoMat_one,
    hc0, hc1, twoIdx_zero, twoIdx_one, Matrix.upperJordanBlock_apply] at h01
  norm_num at h01

end ClassificationFormula

/-! ### 3. Similarity criterion and nilpotent Jordan canonical forms over `ℂ` -/

section NilpotentJordanForms

/-- Over an algebraically closed field `K`, any `n × n` matrix `A` whose shifted power kernel
dimensions match those of `Matrix.jordanNormalMatrix r μ hsum` (with `∀ i, 0 < r i`) is similar
to `Matrix.jordanNormalMatrix r μ hsum`. -/
theorem isSimilar_of_finrank_ker_sub_pow_eq {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    {n p : ℕ} (A : Matrix (Fin n) (Fin n) K) (r : Fin p → ℕ) (μ : Fin p → K)
    (hsum : ∑ i, r i = n) (hr : ∀ i, 0 < r i)
    (hker : ∀ (ν : K) (m : ℕ),
      Module.finrank K
        (LinearMap.ker (((A - algebraMap K (Matrix (Fin n) (Fin n) K) ν) ^ m).mulVecLin)) =
        ∑ i with μ i = ν, min m (r i)) :
    Matrix.IsSimilar A (Matrix.jordanNormalMatrix r μ hsum) := by
  obtain ⟨p', r', μ', hsum', hr', hA⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  refine hA.trans ((Matrix.isSimilar_jordanNormalMatrix_iff_exists_equiv hsum' hsum hr' hr).mpr ?_)
  have hker' (ν : K) (m : ℕ) :
      ∑ i with μ' i = ν, min m (r' i) = ∑ j with μ j = ν, min m (r j) := by
    have heq := hA.symm.finrank_ker_sub_pow_eq ν m
    rw [Matrix.finrank_ker_jordanNormalMatrix_sub_pow r' μ' hsum' ν m, hker ν m] at heq
    exact heq
  have hcount_gt (ν : K) (k : ℕ) :
      Finset.card (Finset.univ.filter fun i : Fin p' ↦ μ' i = ν ∧ k < r' i) =
        Finset.card (Finset.univ.filter fun j : Fin p ↦ μ j = ν ∧ k < r j) := by
    have hdiff {q : ℕ} (rq : Fin q → ℕ) (μq : Fin q → K) :
        ∑ i with μq i = ν, min (k + 1) (rq i) =
          ∑ i with μq i = ν, min k (rq i) +
            Finset.card (Finset.univ.filter fun i : Fin q ↦ μq i = ν ∧ k < rq i) := by
      rw [Finset.card_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hμ : μq i = ν <;> by_cases hk : k < rq i <;> simp [hμ, hk] <;> omega
    have h1 := hdiff r' μ'
    have h2 := hdiff r μ
    rw [hker' ν (k + 1), hker' ν k] at h1
    omega
  have hcount_succ (ν : K) (k : ℕ) :
      Finset.card (Finset.univ.filter fun i : Fin p' ↦ μ' i = ν ∧ r' i = k + 1) =
        Finset.card (Finset.univ.filter fun j : Fin p ↦ μ j = ν ∧ r j = k + 1) := by
    have hsplit {q : ℕ} (rq : Fin q → ℕ) (μq : Fin q → K) :
        Finset.card (Finset.univ.filter fun i : Fin q ↦ μq i = ν ∧ k < rq i) =
          Finset.card (Finset.univ.filter fun i : Fin q ↦ μq i = ν ∧ rq i = k + 1) +
            Finset.card (Finset.univ.filter fun i : Fin q ↦ μq i = ν ∧ k + 1 < rq i) := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hμ : μq i = ν <;> by_cases h1 : k < rq i <;> by_cases h2 : rq i = k + 1 <;>
        by_cases h3 : k + 1 < rq i <;> simp [hμ, h1, h2, h3] <;> omega
    have h1 := hsplit r' μ'
    have h2 := hsplit r μ
    rw [hcount_gt ν k, hcount_gt ν (k + 1)] at h1
    omega
  have hcard (a : ℕ × K) :
      Fintype.card {i : Fin p' // (r' i, μ' i) = a} =
        Fintype.card {j : Fin p // (r j, μ j) = a} := by
    rcases a with ⟨m, ν⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rcases m with _ | k
    · have h1 : Finset.univ.filter (fun i : Fin p' ↦ (r' i, μ' i) = (0, ν)) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hi
        exact (hr' i).ne' (Prod.mk.inj hi).1
      have h2 : Finset.univ.filter (fun j : Fin p ↦ (r j, μ j) = (0, ν)) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hj
        exact (hr j).ne' (Prod.mk.inj hj).1
      rw [h1, h2]
      rfl
    · have h1 : (Finset.univ.filter fun i : Fin p' ↦ (r' i, μ' i) = (k + 1, ν)) =
          Finset.univ.filter fun i : Fin p' ↦ μ' i = ν ∧ r' i = k + 1 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩, fun h ↦ Prod.ext h.2 h.1⟩
      have h2 : (Finset.univ.filter fun j : Fin p ↦ (r j, μ j) = (k + 1, ν)) =
          Finset.univ.filter fun j : Fin p ↦ μ j = ν ∧ r j = k + 1 := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩, fun h ↦ Prod.ext h.2 h.1⟩
      rw [h1, h2]
      exact hcount_succ ν k
  refine ⟨Equiv.ofFiberEquiv fun a ↦ Fintype.equivOfCardEq (hcard a), fun i ↦ ?_⟩
  exact Prod.ext_iff.mp (Equiv.ofFiberEquiv_map (fun a ↦ Fintype.equivOfCardEq (hcard a)) i)

/-- Linear equivalence identifying `Matrix (Fin p) (Fin q) R` with vectors indexed by
`Fin (\prod_{s : Fin 2} ![p, q] s)` along `Matrix.colMajorEquiv ![p, q]`. -/
def twoMatVecEquiv (p q : ℕ) (R : Type*) [CommSemiring R] :
    Matrix (Fin p) (Fin q) R ≃ₗ[R] (Fin (∏ s : Fin 2, ![p, q] s) → R) where
  toFun X I :=
    let idx := (Matrix.colMajorEquiv ![p, q]).symm I
    X (idx 0) (idx 1)
  invFun v i j := v (Matrix.colMajorEquiv ![p, q] (twoIdx i j))
  left_inv X := by
    ext i j
    simp
  right_inv v := by
    ext I
    let q' := (Matrix.colMajorEquiv ![p, q]).symm I
    have h : twoIdx (Fin.cast (by simp) (q' 0)) (Fin.cast (by simp) (q' 1)) = q' := by
      ext s; fin_cases s <;> rfl
    change v (Matrix.colMajorEquiv ![p, q]
      (twoIdx (Fin.cast (by simp) (q' 0)) (Fin.cast (by simp) (q' 1)))) = v I
    rw [h, Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Two-sided multiplication operator `X \mapsto A * X * Bᵀ` on `Matrix (Fin p) (Fin q) R`. -/
def lrMulOp {p q : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin q) (Fin q) R) :
    Module.End R (Matrix (Fin p) (Fin q) R) where
  toFun X := A * X * Bᵀ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem twoMatVecEquiv_conj_tprod {p q : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin q) (Fin q) R)
    (X : Matrix (Fin p) (Fin q) R) :
    (tensorProductMap ![p, q] (⨂ₜ[R] s : Fin 2, twoMat A B s)).mulVecLin
        (twoMatVecEquiv p q R X) =
      twoMatVecEquiv p q R (lrMulOp A B X) := by
  ext I
  obtain ⟨idx, rfl⟩ := (Matrix.colMajorEquiv ![p, q]).surjective I
  obtain ⟨⟨a, b⟩, hidx⟩ : ∃ ab : Fin p × Fin q, idx = twoIdx ab.1 ab.2 :=
    ⟨(idx 0, idx 1), by ext s; fin_cases s <;> rfl⟩
  subst hidx
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ← (Matrix.colMajorEquiv ![p, q]).sum_comp]
  let e : Fin p × Fin q ≃ rectIndex ![p, q] :=
    { toFun := fun r ↦ twoIdx r.1 r.2
      invFun := fun y ↦ (y 0, y 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun y ↦ by ext s; fin_cases s <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  change (∑ i : Fin p, ∑ j : Fin q,
      tensorProductMap ![p, q] (⨂ₜ[R] s : Fin 2, twoMat A B s)
        (Matrix.colMajorEquiv ![p, q] (twoIdx a b)) (Matrix.colMajorEquiv ![p, q] (twoIdx i j)) *
        X ((Matrix.colMajorEquiv ![p, q]).symm (Matrix.colMajorEquiv ![p, q] (twoIdx i j)) 0)
          ((Matrix.colMajorEquiv ![p, q]).symm (Matrix.colMajorEquiv ![p, q] (twoIdx i j)) 1)) =
    (A * X * Bᵀ) ((Matrix.colMajorEquiv ![p, q]).symm (Matrix.colMajorEquiv ![p, q] (twoIdx a b)) 0)
      ((Matrix.colMajorEquiv ![p, q]).symm (Matrix.colMajorEquiv ![p, q] (twoIdx a b)) 1)
  simp only [Equiv.symm_apply_apply, twoIdx_zero, twoIdx_one, tensorProductMap_tprod_apply,
    Fin.prod_univ_two, twoMat_zero, twoMat_one, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem lrMulOp_pow {p q : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin q) (Fin q) R)
    (m : ℕ) (X : Matrix (Fin p) (Fin q) R) :
    ((lrMulOp A B) ^ m) X = A ^ m * X * (B ^ m)ᵀ := by
  induction m generalizing X with
  | zero => simp [lrMulOp]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, lrMulOp, LinearMap.coe_mk, AddHom.coe_mk,
      pow_succ' A m, pow_succ' B m, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

theorem twoMatVecEquiv_conj_sub_pow {p q : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin q) (Fin q) R)
    (ν : R) (m : ℕ) (X : Matrix (Fin p) (Fin q) R) :
    (((tensorProductMap ![p, q] (⨂ₜ[R] s : Fin 2, twoMat A B s) -
        algebraMap R (Matrix (Fin (∏ s : Fin 2, ![p, q] s))
          (Fin (∏ s : Fin 2, ![p, q] s)) R) ν) ^ m).mulVecLin)
        (twoMatVecEquiv p q R X) =
      twoMatVecEquiv p q R
        (((lrMulOp A B - ν • (1 : Module.End R (Matrix (Fin p) (Fin q) R))) ^ m) X) := by
  have h1 : ∀ Y : Matrix (Fin p) (Fin q) R,
      (tensorProductMap ![p, q] (⨂ₜ[R] s : Fin 2, twoMat A B s) -
        algebraMap R (Matrix (Fin (∏ s : Fin 2, ![p, q] s))
          (Fin (∏ s : Fin 2, ![p, q] s)) R) ν).mulVecLin
        (twoMatVecEquiv p q R Y) =
      twoMatVecEquiv p q R
        ((lrMulOp A B - ν • (1 : Module.End R (Matrix (Fin p) (Fin q) R))) Y) := by
    intro Y
    ext I
    have hmul := congrFun (twoMatVecEquiv_conj_tprod A B Y) I
    have hsub :
        ((tensorProductMap ![p, q] (⨂ₜ[R] s : Fin 2, twoMat A B s) -
          algebraMap R (Matrix (Fin (∏ s : Fin 2, ![p, q] s))
            (Fin (∏ s : Fin 2, ![p, q] s)) R) ν).mulVecLin
          (twoMatVecEquiv p q R Y)) I =
        ((tensorProductMap ![p, q] (⨂ₜ[R] s : Fin 2, twoMat A B s)).mulVecLin
          (twoMatVecEquiv p q R Y)) I -
          ν * (twoMatVecEquiv p q R Y I) := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hsub, hmul]
    simp [lrMulOp]
  induction m generalizing X with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Matrix.mulVecLin_mul, LinearMap.comp_apply, ih, h1, pow_succ',
      mul_apply_eq_comp]

theorem finrank_ker_sub_pow_eq_finrank_lrMulOp {p q : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin p) (Fin p) K) (B : Matrix (Fin q) (Fin q) K)
    (ν : K) (m : ℕ) :
    Module.finrank K
      (LinearMap.ker (((tensorProductMap ![p, q] (⨂ₜ[K] s : Fin 2, twoMat A B s) -
        algebraMap K (Matrix (Fin (∏ s : Fin 2, ![p, q] s))
          (Fin (∏ s : Fin 2, ![p, q] s)) K) ν) ^ m).mulVecLin)) =
    Module.finrank K
      (LinearMap.ker ((lrMulOp A B - ν • (1 : Module.End K (Matrix (Fin p) (Fin q) K))) ^ m)) := by
  let Φ : LinearMap.ker
      ((lrMulOp A B - ν • (1 : Module.End K (Matrix (Fin p) (Fin q) K))) ^ m) ≃ₗ[K]
      LinearMap.ker (((tensorProductMap ![p, q] (⨂ₜ[K] s : Fin 2, twoMat A B s) -
        algebraMap K (Matrix (Fin (∏ s : Fin 2, ![p, q] s))
          (Fin (∏ s : Fin 2, ![p, q] s)) K) ν) ^ m).mulVecLin) :=
    { toFun := fun X ↦ ⟨twoMatVecEquiv p q K X.1, by
        rw [LinearMap.mem_ker, twoMatVecEquiv_conj_sub_pow, LinearMap.mem_ker.mp X.2, map_zero]⟩
      invFun := fun v ↦ ⟨(twoMatVecEquiv p q K).symm v.1, by
        rw [LinearMap.mem_ker]
        apply (twoMatVecEquiv p q K).injective
        rw [← twoMatVecEquiv_conj_sub_pow, (twoMatVecEquiv p q K).apply_symm_apply,
          LinearMap.mem_ker.mp v.2, map_zero]⟩
      left_inv := fun X ↦ Subtype.ext ((twoMatVecEquiv p q K).symm_apply_apply X.1)
      right_inv := fun v ↦ Subtype.ext ((twoMatVecEquiv p q K).apply_symm_apply v.1)
      map_add' := fun x y ↦ Subtype.ext (map_add (twoMatVecEquiv p q K) x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (twoMatVecEquiv p q K) c x.1) }
  exact Φ.finrank_eq.symm

theorem nilpotent_sub_scalar_pow_ker_eq_bot {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) {N : ℕ} (hN : T ^ N = 0) {c : ℂ} (hc : c ≠ 0) (m : ℕ) :
    LinearMap.ker ((T - c • (1 : Module.End ℂ V)) ^ m) = ⊥ := by
  let S : Module.End ℂ V := -(c⁻¹ • ∑ k ∈ Finset.range N, (c⁻¹ • T) ^ k)
  have hgeom : (T - c • (1 : Module.End ℂ V)) * S = 1 := by
    have hsum :
        (T - c • (1 : Module.End ℂ V)) * (∑ k ∈ Finset.range N, (c⁻¹ • T) ^ k) =
          (c⁻¹ ^ (N - 1)) • T ^ N - (c • (1 : Module.End ℂ V)) := by
      rcases N with _ | N
      · simp only [pow_zero] at hN
        have hone : (1 : Module.End ℂ V) = 0 := hN
        simp [hone]
      · clear hN
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          have h1 :
              (T - c • (1 : Module.End ℂ V)) * ((c⁻¹ • T) ^ (N + 1)) =
                (c⁻¹ ^ (N + 1)) • (T ^ (N + 2)) - (c⁻¹ ^ N) • (T ^ (N + 1)) := by
            rw [smul_pow, mul_smul_comm, sub_mul, ← pow_succ', pow_succ' (c⁻¹) N,
              mul_smul, smul_mul_assoc, one_mul, smul_smul, smul_sub, smul_smul]
            have hc' : c⁻¹ * c⁻¹ ^ N * c = c⁻¹ ^ N := by
              rw [mul_assoc, mul_comm (c⁻¹ ^ N) c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
            rw [hc']
          rw [h1, Nat.add_sub_cancel, Nat.add_sub_cancel]
          abel
    dsimp only [S]
    rw [mul_neg, mul_smul_comm, hsum, hN, smul_zero, zero_sub, smul_neg, neg_neg, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  have hcomm : Commute (T - c • (1 : Module.End ℂ V)) S := by
    dsimp only [S]
    refine Commute.neg_right (Commute.smul_right ?_ _)
    refine Commute.sum_right (s := Finset.range N) (f := fun k ↦ (c⁻¹ • T) ^ k) _ fun k _ ↦ ?_
    exact ((Commute.sub_left (Commute.refl T)
      (Commute.smul_left (Commute.one_left T) c)).smul_right c⁻¹).pow_right k
  have hpow : ((T - c • (1 : Module.End ℂ V)) ^ m) * (S ^ m) = 1 := by
    rw [← hcomm.mul_pow, hgeom, one_pow]
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have h0 : (((T - c • (1 : Module.End ℂ V)) ^ m) * (S ^ m)) x =
      (S ^ m) (((T - c • (1 : Module.End ℂ V)) ^ m) x) := by
    rw [(hcomm.pow_pow m m).eq, mul_apply_eq_comp]
  have h1 : (1 : Module.End ℂ V) x = 0 := by
    rw [← hpow, h0, LinearMap.mem_ker.mp hx, map_zero]
  exact h1

/-- **Theorem (Part 2)**: For `a \neq 0`, `\rho_{p,q}(J_p(a) \otimes J_q(0))` is similar to
`\bigoplus_{k=1}^p J_q(0)` over `ℂ`. -/
theorem isSimilar_tensorProductMap_jordan_right_zero (p q : ℕ) {a : ℂ} (ha : a ≠ 0) :
    Matrix.IsSimilar
      (tensorProductMap ![p, q]
        (⨂ₜ[ℂ] s : Fin 2,
          twoMat (Matrix.upperJordanBlock p a) (Matrix.upperJordanBlock q (0 : ℂ)) s))
      (Matrix.jordanNormalMatrix (fun _ : Fin p ↦ q) (fun _ : Fin p ↦ (0 : ℂ))
        (by simp [Fin.prod_univ_two])) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact ⟨1, by ext i; exact Fin.elim0 (Fin.cast (by simp [Fin.prod_univ_two]) i)⟩
  refine isSimilar_of_finrank_ker_sub_pow_eq _ _ _ _ (fun _ ↦ hq) fun ν m ↦ ?_
  rw [finrank_ker_sub_pow_eq_finrank_lrMulOp]
  have hnil :
      (lrMulOp (Matrix.upperJordanBlock p a) (Matrix.upperJordanBlock q (0 : ℂ))) ^ q = 0 := by
    ext X i j
    rw [lrMulOp_pow]
    simp only [LinearMap.zero_apply, Matrix.zero_apply, Matrix.upperJordanBlock_zero,
      PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero, Matrix.transpose_zero,
      Matrix.mul_zero]
  by_cases hν : ν = 0
  · subst hν
    rw [zero_smul ℂ (1 : Module.End ℂ _), sub_zero]
    simp only [Finset.filter_true]
    have hunit : IsUnit ((Matrix.upperJordanBlock p a) ^ m) := by
      have hu : IsUnit (Matrix.upperJordanBlock p a -
          algebraMap ℂ (Matrix (Fin p) (Fin p) ℂ) 0) :=
        Matrix.isUnit_upperJordanBlock_sub_of_ne p ha
      simpa using hu.pow m
    let Ψ : LinearMap.ker ((lrMulOp (Matrix.upperJordanBlock p a)
          (Matrix.upperJordanBlock q (0 : ℂ))) ^ m) ≃ₗ[ℂ]
        (Fin p → LinearMap.ker (((Matrix.upperJordanBlock q (0 : ℂ)) ^ m).mulVecLin)) :=
      { toFun := fun X i ↦ ⟨fun j ↦ X.1 i j, by
          rw [LinearMap.mem_ker]
          ext j
          have hker0 : ((lrMulOp (Matrix.upperJordanBlock p a)
              (Matrix.upperJordanBlock q (0 : ℂ))) ^ m) X.1 = 0 :=
            LinearMap.mem_ker.mp X.2
          have h0 : (X.1 * ((Matrix.upperJordanBlock q (0 : ℂ)) ^ m)ᵀ) i j = 0 := by
            have hinj := Matrix.mulVec_injective_of_isUnit hunit
            have hcol : ((Matrix.upperJordanBlock p a) ^ m) *ᵥ
                (fun r ↦ (X.1 * ((Matrix.upperJordanBlock q (0 : ℂ)) ^ m)ᵀ) r j) = 0 := by
              ext r
              have hX := congrFun (congrFun hker0 r) j
              rw [lrMulOp_pow, Matrix.mul_assoc] at hX
              exact hX
            exact congrFun (hinj (hcol.trans (Matrix.mulVec_zero _).symm)) i
          rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          rw [Matrix.mul_apply] at h0
          simpa [Matrix.transpose_apply, mul_comm] using h0⟩
        invFun := fun f ↦ ⟨Matrix.of fun i j ↦ (f i).1 j, by
          rw [LinearMap.mem_ker]
          ext i j
          rw [lrMulOp_pow, Matrix.mul_assoc, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hf0 : ((Matrix.upperJordanBlock q (0 : ℂ)) ^ m).mulVecLin (f r).1 = 0 :=
            LinearMap.mem_ker.mp (f r).2
          have hf := congrFun hf0 j
          rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hf
          have hrow :
              (Matrix.of (fun r' c' ↦ (f r').1 c') *
                ((Matrix.upperJordanBlock q (0 : ℂ)) ^ m)ᵀ) r j = 0 := by
            rw [Matrix.mul_apply]
            simpa [Matrix.transpose_apply, mul_comm] using hf
          rw [hrow, mul_zero]⟩
        left_inv := fun X ↦ Subtype.ext (by ext i j; rfl)
        right_inv := fun f ↦ funext fun i ↦ Subtype.ext (by ext j; rfl)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have h0 : Matrix.upperJordanBlock q (0 : ℂ) =
        Matrix.upperJordanBlock q (0 : ℂ) -
          algebraMap ℂ (Matrix (Fin q) (Fin q) ℂ) (0 : ℂ) := by simp
    rw [Ψ.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, h0,
      Matrix.finrank_ker_upperJordanBlock_sub_pow]
    simp [Finset.sum_const, smul_eq_mul]
  · have hne : (0 : ℂ) ≠ ν := Ne.symm hν
    simp only [hne, Finset.filter_false, Finset.sum_empty]
    rw [nilpotent_sub_scalar_pow_ker_eq_bot _ hnil hν m, finrank_bot]

/-- Counterexample showing that for `p = 2, q = 2, a = 1`, `\rho_{2,2}(J_2(1) \otimes J_2(0))` is
not similar to `J_2(1) \oplus J_2(1)` (their traces are `0` and `4` respectively), confirming that
the eigenvalue in Part (2) of the Jordan-form theorem in `arXiv:2302.03160v1` is `0`. -/
theorem erratum_jordan_right_zero_eig_false :
    let h4 : ∑ _i : Fin 2, (2 : ℕ) = ∏ s : Fin 2, ![2, 2] s := by decide
    ¬ Matrix.IsSimilar
      (tensorProductMap ![2, 2]
        (⨂ₜ[ℂ] s : Fin 2,
          twoMat (Matrix.upperJordanBlock 2 (1 : ℂ)) (Matrix.upperJordanBlock 2 (0 : ℂ)) s))
      (Matrix.jordanNormalMatrix (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ (1 : ℂ)) h4) := by
  intro h4 hsim
  have htr := hsim.trace_eq
  have htr_lhs :
      (tensorProductMap ![2, 2]
        (⨂ₜ[ℂ] s : Fin 2,
          twoMat (Matrix.upperJordanBlock 2 (1 : ℂ)) (Matrix.upperJordanBlock 2 (0 : ℂ)) s)).trace =
        0 := by
    simp only [Matrix.trace, Matrix.diag_apply, tensorProductMap_tprod_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Fin.prod_univ_two]
    have h1 :
        twoMat (Matrix.upperJordanBlock 2 (1 : ℂ)) (Matrix.upperJordanBlock 2 (0 : ℂ)) 1
          ((Matrix.colMajorEquiv ![2, 2]).symm i 1)
          ((Matrix.colMajorEquiv ![2, 2]).symm i 1) = 0 := by
      rw [twoMat_one, Matrix.upperJordanBlock_zero]
      let c1 : Fin 2 := Fin.cast (by simp) ((Matrix.colMajorEquiv ![2, 2]).symm i 1)
      change TauCeti.superdiagonalShift 2 c1 c1 = 0
      simp [TauCeti.superdiagonalShift_apply]
    rw [h1, mul_zero]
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

/-- **Theorem (Part 3)**: For `b \neq 0`, `\rho_{p,q}(J_p(0) \otimes J_q(b))` is similar to
`\bigoplus_{k=1}^q J_p(0)` over `ℂ`. -/
theorem isSimilar_tensorProductMap_jordan_left_zero (p q : ℕ) {b : ℂ} (hb : b ≠ 0) :
    Matrix.IsSimilar
      (tensorProductMap ![p, q]
        (⨂ₜ[ℂ] s : Fin 2,
          twoMat (Matrix.upperJordanBlock p (0 : ℂ)) (Matrix.upperJordanBlock q b) s))
      (Matrix.jordanNormalMatrix (fun _ : Fin q ↦ p) (fun _ : Fin q ↦ (0 : ℂ))
        (by simp [Fin.prod_univ_two, mul_comm])) := by
  have hswap := isSimilar_tensorProductMap_swap
    (Matrix.upperJordanBlock p (0 : ℂ)) (Matrix.upperJordanBlock q b)
  have hright := isSimilar_tensorProductMap_jordan_right_zero q p hb
  let e : Fin (∏ s : Fin 2, ![q, p] s) ≃ Fin (∏ s : Fin 2, ![p, q] s) :=
    finCongr (by simp [Fin.prod_univ_two, mul_comm])
  have h1 :
      ((tensorProductMap ![q, p]
        (⨂ₜ[ℂ] s : Fin 2,
          twoMat (Matrix.upperJordanBlock q b) (Matrix.upperJordanBlock p (0 : ℂ)) s)).reindex
        e e).IsSimilar
      ((Matrix.jordanNormalMatrix (fun _ : Fin q ↦ p) (fun _ : Fin q ↦ (0 : ℂ))
        (by simp [Fin.prod_univ_two])).reindex e e) := by
    obtain ⟨P, hP⟩ := hright
    refine ⟨⟨P.val.reindex e e, P.inv.reindex e e, ?_, ?_⟩, ?_⟩
    · change (Matrix.reindexRingEquiv ℂ e) P.val * (Matrix.reindexRingEquiv ℂ e) P.inv = 1
      rw [← map_mul, P.val_inv, map_one]
    · change (Matrix.reindexRingEquiv ℂ e) P.inv * (Matrix.reindexRingEquiv ℂ e) P.val = 1
      rw [← map_mul, P.inv_val, map_one]
    · change (Matrix.reindexRingEquiv ℂ e) P.val * (Matrix.reindexRingEquiv ℂ e) _ *
        (Matrix.reindexRingEquiv ℂ e) P.inv = (Matrix.reindexRingEquiv ℂ e) _
      rw [← map_mul, ← map_mul, hP]
  have h2 :
      (Matrix.jordanNormalMatrix (fun _ : Fin q ↦ p) (fun _ : Fin q ↦ (0 : ℂ))
        (by simp [Fin.prod_univ_two])).reindex e e =
      Matrix.jordanNormalMatrix (fun _ : Fin q ↦ p) (fun _ : Fin q ↦ (0 : ℂ))
        (by simp [Fin.prod_univ_two, mul_comm]) := by
    ext I J
    have hqp_eq : ∑ _i : Fin q, p = ∏ s : Fin 2, ![p, q] s := by
      simp [Fin.prod_univ_two, mul_comm]
    have hqp_eq' : ∑ _i : Fin q, p = ∏ s : Fin 2, ![q, p] s := by
      simp [Fin.prod_univ_two]
    obtain ⟨⟨k₁, i₁⟩, rfl⟩ :=
      ((@finSigmaFinEquiv q (fun _ ↦ p)).trans (finCongr hqp_eq)).surjective I
    obtain ⟨⟨k₂, i₂⟩, rfl⟩ :=
      ((@finSigmaFinEquiv q (fun _ ↦ p)).trans (finCongr hqp_eq)).surjective J
    have he₁ : e.symm (((@finSigmaFinEquiv q (fun _ ↦ p)).trans (finCongr hqp_eq)) ⟨k₁, i₁⟩) =
        Fin.cast hqp_eq' (finSigmaFinEquiv ⟨k₁, i₁⟩) := by
      ext; simp [e]
    have he₂ : e.symm (((@finSigmaFinEquiv q (fun _ ↦ p)).trans (finCongr hqp_eq)) ⟨k₂, i₂⟩) =
        Fin.cast hqp_eq' (finSigmaFinEquiv ⟨k₂, i₂⟩) := by
      ext; simp [e]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, he₁, he₂]
    by_cases hk : k₁ = k₂
    · subst hk; simp [Matrix.jordanNormalMatrix_apply_same]
    · simp [Matrix.jordanNormalMatrix_apply_ne _ _ _ hk]
  rw [h2] at h1
  exact hswap.trans h1

/-- **Theorem (Part 4)**: `\rho_{p,q}(J_p(0) \otimes J_q(0))` is similar to
`\bigoplus_{k=1}^{\min(p,q)-1} (J_k(0) \oplus J_k(0)) \oplus
\bigoplus_{k=1}^{|p-q|+1} J_{\min(p,q)}(0)` over `ℂ`. -/
theorem isSimilar_tensorProductMap_jordan_nilpotent (p q : ℕ) :
    let r := min p q
    let d := Int.natAbs ((p : ℤ) - (q : ℤ))
    let m := 2 * (r - 1) + (d + 1)
    let sizes : Fin m → ℕ := fun idx ↦
      if idx.1 < 2 * (r - 1) then idx.1 / 2 + 1 else r
    have hsum : ∑ idx, sizes idx = ∏ s : Fin 2, ![p, q] s := by
      have hpair :
          ∑ k ∈ Finset.range (2 * (r - 1)), (k / 2 + 1) = (r - 1) * r := by
        induction r with
        | zero => simp
        | succ r ih =>
          rcases r with _ | r
          · simp
          · have h2 : 2 * (r + 1) = 2 * r + 2 := by ring
            rw [Nat.add_sub_cancel, h2, Finset.sum_range_succ, Finset.sum_range_succ]
            rw [Nat.add_sub_cancel] at ih
            rw [ih, show (2 * r) / 2 = r by omega, show (2 * r + 1) / 2 = r by omega]
            ring
      rw [Fin.sum_univ_eq_sum_range (fun x ↦ if x < 2 * (r - 1) then x / 2 + 1 else r) m,
        ← Finset.sum_range_add_sum_Ico _ (by omega : 2 * (r - 1) ≤ m)]
      have h1 :
          ∑ x ∈ Finset.range (2 * (r - 1)), (if x < 2 * (r - 1) then x / 2 + 1 else r) =
            (r - 1) * r := by
        rw [← hpair]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp [Finset.mem_range.mp hx]
      have h2 :
          ∑ x ∈ Finset.Ico (2 * (r - 1)) m, (if x < 2 * (r - 1) then x / 2 + 1 else r) =
            (d + 1) * r := by
        have hc :
            ∑ x ∈ Finset.Ico (2 * (r - 1)) m, (if x < 2 * (r - 1) then x / 2 + 1 else r) =
              ∑ _x ∈ Finset.Ico (2 * (r - 1)) m, r := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          simp [Nat.not_lt.mpr (Finset.mem_Ico.mp hx).1]
        rw [hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
        congr 1; omega
      rw [h1, h2, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [r, d]
      rcases le_total p q with hpq | hqp
      · rw [min_eq_left hpq, show Int.natAbs ((p : ℤ) - (q : ℤ)) = q - p by omega]
        rcases p with _ | p
        · simp
        · rw [Nat.add_sub_cancel]
          zify [show p + 1 ≤ q by omega]; ring
      · rw [min_eq_right hqp, show Int.natAbs ((p : ℤ) - (q : ℤ)) = p - q by omega]
        rcases q with _ | q
        · simp
        · rw [Nat.add_sub_cancel]
          zify [show q + 1 ≤ p by omega]; ring
    Matrix.IsSimilar
      (tensorProductMap ![p, q]
        (⨂ₜ[ℂ] s : Fin 2,
          twoMat (Matrix.upperJordanBlock p (0 : ℂ)) (Matrix.upperJordanBlock q (0 : ℂ)) s))
      (Matrix.jordanNormalMatrix sizes (fun _ ↦ (0 : ℂ)) hsum) := by
  intro r d m sizes hsum
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · have hpq0 : p * q = 0 := by
      dsimp only [r] at hr0
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp
      · have hq0 : q = 0 := by omega
        simp [hq0]
    exact ⟨1, by ext i; exact Fin.elim0 (Fin.cast (by simp [Fin.prod_univ_two, hpq0]) i)⟩
  have hsizes_pos : ∀ idx : Fin m, 0 < sizes idx := by
    intro idx; dsimp only [sizes]; split_ifs <;> omega
  refine isSimilar_of_finrank_ker_sub_pow_eq _ _ _ _ hsizes_pos fun ν k ↦ ?_
  rw [finrank_ker_sub_pow_eq_finrank_lrMulOp]
  have hnil : (lrMulOp (Matrix.upperJordanBlock p (0 : ℂ))
      (Matrix.upperJordanBlock q (0 : ℂ))) ^ r = 0 := by
    ext X i j
    rw [lrMulOp_pow]
    dsimp only [r]
    rcases le_total p q with hpq | hqp
    · rw [min_eq_left hpq]
      simp only [LinearMap.zero_apply, Matrix.zero_apply, Matrix.upperJordanBlock_zero,
        PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero, Matrix.zero_mul]
    · rw [min_eq_right hqp]
      simp only [LinearMap.zero_apply, Matrix.zero_apply, Matrix.upperJordanBlock_zero,
        PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero, Matrix.transpose_zero,
        Matrix.mul_zero]
  by_cases hν : ν = 0
  · subst hν
    rw [zero_smul ℂ (1 : Module.End ℂ _), sub_zero]
    simp only [Finset.filter_true]
    let S := {x : Fin p × Fin q // (x.1 : ℕ) < k ∨ (x.2 : ℕ) < k}
    let Ψ : LinearMap.ker ((lrMulOp (Matrix.upperJordanBlock p (0 : ℂ))
          (Matrix.upperJordanBlock q (0 : ℂ))) ^ k) ≃ₗ[ℂ] (S → ℂ) :=
      { toFun := fun X x ↦ X.1 x.1.1 x.1.2
        invFun := fun f ↦ ⟨Matrix.of fun i j ↦
            if h : (i : ℕ) < k ∨ (j : ℕ) < k then f ⟨(i, j), h⟩ else 0, by
          rw [LinearMap.mem_ker]
          ext i j
          rw [lrMulOp_pow, Matrix.mul_assoc, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun i' _ ↦ ?_
          simp only [Matrix.upperJordanBlock_zero, PaperLib.Matrix.superdiagonalShift_pow_apply]
          split_ifs with hi'
          · rw [one_mul, Matrix.mul_apply]
            refine Finset.sum_eq_zero fun j' _ ↦ ?_
            rw [Matrix.transpose_apply, PaperLib.Matrix.superdiagonalShift_pow_apply]
            split_ifs with hj'
            · simp only [Matrix.of_apply]
              have hnot : ¬ ((i' : ℕ) < k ∨ (j' : ℕ) < k) := by omega
              simp [hnot]
            · simp
          · simp⟩
        left_inv := fun X ↦ Subtype.ext (by
          ext i j
          simp only [Matrix.of_apply]
          split_ifs with h
          · rfl
          · have hker0 : ((lrMulOp (Matrix.upperJordanBlock p (0 : ℂ))
                (Matrix.upperJordanBlock q (0 : ℂ))) ^ k) X.1 = 0 :=
              LinearMap.mem_ker.mp X.2
            have hX := congrFun (congrFun hker0 ⟨(i : ℕ) - k, by omega⟩) ⟨(j : ℕ) - k, by omega⟩
            rw [lrMulOp_pow, Matrix.mul_assoc, Matrix.mul_apply] at hX
            simp only [Matrix.upperJordanBlock_zero] at hX
            rw [Finset.sum_eq_single i] at hX
            · rw [Matrix.mul_apply, Finset.sum_eq_single j] at hX
              · rw [PaperLib.Matrix.superdiagonalShift_pow_apply, Matrix.transpose_apply,
                  PaperLib.Matrix.superdiagonalShift_pow_apply] at hX
                have hi1 : ((⟨(i : ℕ) - k, by omega⟩ : Fin p) : ℕ) + k = (i : ℕ) := by
                  dsimp only; omega
                have hj1 : ((⟨(j : ℕ) - k, by omega⟩ : Fin q) : ℕ) + k = (j : ℕ) := by
                  dsimp only; omega
                simp only [hi1, hj1, ↓reduceIte, one_mul, mul_one, Matrix.zero_apply] at hX
                exact hX.symm
              · intro j' _ hj'
                rw [Matrix.transpose_apply, PaperLib.Matrix.superdiagonalShift_pow_apply]
                split_ifs with hj1
                · exfalso; apply hj'; ext; dsimp only at hj1; omega
                · simp
              · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
            · intro i' _ hi'
              rw [PaperLib.Matrix.superdiagonalShift_pow_apply]
              split_ifs with hi1
              · exfalso; apply hi'; ext; dsimp only at hi1; omega
              · simp
            · intro hmem; exact False.elim (hmem (Finset.mem_univ i)))
        right_inv := fun f ↦ funext fun x ↦ by simp [x.2]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [Ψ.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_subtype, Module.finrank_self, smul_eq_mul, mul_one]
    have hcard_ge : ∀ n : ℕ,
        Finset.card (Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ)) = n - min k n := by
      intro n
      have hlt : Finset.card (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k) = min k n := by
        rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i ↦ if i < k then 1 else 0) n]
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; split_ifs <;> omega
      have hset : (Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ)) =
          Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k) := by
        ext i; simp
      rw [hset, Finset.card_sdiff, Finset.inter_univ, hlt, Finset.card_univ, Fintype.card_fin]
    have hcard_lhs :
        Finset.card (Finset.univ.filter fun x : Fin p × Fin q ↦ (x.1 : ℕ) < k ∨ (x.2 : ℕ) < k) =
          p * q - (p - min k p) * (q - min k q) := by
      let T := (Finset.univ.filter fun i : Fin p ↦ k ≤ (i : ℕ)) ×ˢ
        (Finset.univ.filter fun j : Fin q ↦ k ≤ (j : ℕ))
      have hset : (Finset.univ.filter fun x : Fin p × Fin q ↦ (x.1 : ℕ) < k ∨ (x.2 : ℕ) < k) =
          Finset.univ \ T := by
        ext ⟨i, j⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_product, not_and_or, Nat.not_le]
      rw [hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_product, hcard_ge p, hcard_ge q,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [hcard_lhs, Fin.sum_univ_eq_sum_range
      (fun x ↦ min k (if x < 2 * (r - 1) then x / 2 + 1 else r)) m,
      ← Finset.sum_range_add_sum_Ico _ (by omega : 2 * (r - 1) ≤ m)]
    have hrhs1 :
        ∑ x ∈ Finset.range (2 * (r - 1)), min k (if x < 2 * (r - 1) then x / 2 + 1 else r) =
          ∑ x ∈ Finset.range (2 * (r - 1)), min k (x / 2 + 1) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [Finset.mem_range.mp hx]
    have hrhs2 :
        ∑ x ∈ Finset.Ico (2 * (r - 1)) m, min k (if x < 2 * (r - 1) then x / 2 + 1 else r) =
          (d + 1) * min k r := by
      have hc :
          ∑ x ∈ Finset.Ico (2 * (r - 1)) m, min k (if x < 2 * (r - 1) then x / 2 + 1 else r) =
            ∑ _x ∈ Finset.Ico (2 * (r - 1)) m, min k r := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp [Nat.not_lt.mpr (Finset.mem_Ico.mp hx).1]
      rw [hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      congr 1; omega
    rw [hrhs1, hrhs2]
    have hpair_min :
        ∑ x ∈ Finset.range (2 * (r - 1)), min k (x / 2 + 1) =
          if k < r then k * (2 * r - 1 - k) else (r - 1) * r := by
      by_cases hkr : k < r
      · simp only [hkr, ↓reduceIte]
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 * k ≤ 2 * (r - 1))]
        have hsq : ∀ t : ℕ, ∑ x ∈ Finset.range (2 * t), min t (x / 2 + 1) = t * (t + 1) := by
          intro t
          induction t with
          | zero => simp
          | succ n ih =>
            rw [show 2 * (n + 1) = 2 * n + 2 by ring, Finset.sum_range_succ,
              Finset.sum_range_succ]
            have hih : ∑ x ∈ Finset.range (2 * n), min (n + 1) (x / 2 + 1) =
                ∑ x ∈ Finset.range (2 * n), min n (x / 2 + 1) := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              have hx' := Finset.mem_range.mp hx
              omega
            rw [hih, ih, min_eq_right (by omega), min_eq_right (by omega),
              show 2 * n / 2 = n by omega, show (2 * n + 1) / 2 = n by omega]
            ring
        have h2 : ∑ x ∈ Finset.Ico (2 * k) (2 * (r - 1)), min k (x / 2 + 1) =
            (2 * (r - 1) - 2 * k) * k := by
          have hc : ∑ x ∈ Finset.Ico (2 * k) (2 * (r - 1)), min k (x / 2 + 1) =
              ∑ _x ∈ Finset.Ico (2 * k) (2 * (r - 1)), k := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hx1 := (Finset.mem_Ico.mp hx).1
            omega
          rw [hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
        rw [hsq k, h2]
        zify [show k ≤ r - 1 by omega, show 2 * k ≤ 2 * (r - 1) by omega,
          show 1 ≤ r by omega, show 1 ≤ 2 * r by omega, show 1 ≤ r * 2 by omega,
          show k ≤ 2 * r - 1 by omega]
        ring
      · simp only [hkr, ↓reduceIte]
        have hc : ∑ x ∈ Finset.range (2 * (r - 1)), min k (x / 2 + 1) =
            ∑ x ∈ Finset.range (2 * (r - 1)), (x / 2 + 1) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx' := Finset.mem_range.mp hx
          omega
        rw [hc]
        induction r with
        | zero => simp
        | succ n ih =>
          rcases n with _ | n
          · simp
          · rw [Nat.add_sub_cancel] at ih ⊢
            rw [show 2 * (n + 1) = 2 * n + 2 by ring, Finset.sum_range_succ,
              Finset.sum_range_succ, ih, show (2 * n) / 2 = n by omega,
              show (2 * n + 1) / 2 = n by omega]
            ring
    rw [hpair_min]
    simp only [r, d]
    rcases le_total p q with hpq | hqp
    · rw [min_eq_left hpq, show Int.natAbs ((p : ℤ) - (q : ℤ)) = q - p by omega]
      by_cases hkp : k < p
      · simp only [hkp, ↓reduceIte, min_eq_left hkp.le, min_eq_left (by omega : k ≤ q)]
        have hle : (p - k) * (q - k) ≤ p * q := Nat.mul_le_mul (by omega) (by omega)
        zify [show k ≤ p by omega, show k ≤ q by omega, show p ≤ q by omega,
          show 1 ≤ p by omega, show 1 ≤ 2 * p by omega, show 1 ≤ p * 2 by omega,
          show k ≤ 2 * p - 1 by omega, hle]
        ring
      · simp only [hkp, ↓reduceIte, min_eq_right (by omega : p ≤ k), Nat.sub_self, zero_mul,
          Nat.sub_zero]
        zify [show p ≤ q by omega, show 1 ≤ p by omega]
        ring
    · rw [min_eq_right hqp, show Int.natAbs ((p : ℤ) - (q : ℤ)) = p - q by omega]
      by_cases hkq : k < q
      · simp only [hkq, ↓reduceIte, min_eq_left hkq.le, min_eq_left (by omega : k ≤ p)]
        have hle : (p - k) * (q - k) ≤ p * q := Nat.mul_le_mul (by omega) (by omega)
        zify [show k ≤ p by omega, show k ≤ q by omega, show q ≤ p by omega,
          show 1 ≤ q by omega, show 1 ≤ 2 * q by omega, show 1 ≤ q * 2 by omega,
          show k ≤ 2 * q - 1 by omega, hle]
        ring
      · simp only [hkq, ↓reduceIte, min_eq_right (by omega : q ≤ k), Nat.sub_self, mul_zero,
          Nat.sub_zero]
        zify [show q ≤ p by omega, show 1 ≤ q by omega]
        ring
  · have hne : (0 : ℂ) ≠ ν := Ne.symm hν
    simp only [hne, Finset.filter_false, Finset.sum_empty]
    rw [nilpotent_sub_scalar_pow_ker_eq_bot _ hnil hν k, finrank_bot]

end NilpotentJordanForms

end Papers.arxiv_2302_03160
