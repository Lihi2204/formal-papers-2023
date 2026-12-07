module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doseon Kim, Sungyoon Cho, Wonjae Shin,
   Jeonghun Park, Dong Ku Kim, "Distributed Precoding for Satellite-Terrestrial Integrated
   Networks Without Sharing CSIT: A Rate-Splitting Approach", arXiv:2309.06325 (v4),
   https://arxiv.org/abs/2309.06325. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Block-Diagonal Hermitian Matrices and STIN-GPI Complexity (`arXiv:2309.06325v4`)

Hermitian structure, positive semidefiniteness, positive definiteness, blockwise inversion on
Mathlib's canonical `Matrix.blockDiagonal`, Kronecker-product block-diagonal bridges for
stream-first `(o × m)` stacked precoder matrices, and cubic operation-count bounds for Stage 1 and
Stage 2 of the STIN-GPI algorithm (Section IV-C) of `arXiv:2309.06325v4` under standard Lean
axioms.

## Main declarations

- `isHermitian_blockDiagonal`, `isHermitian_blockDiagonal_iff`, `mulVec_blockDiagonal`,
  `dotProduct_mulVec_blockDiagonal`
- `posSemidef_blockDiagonal`, `posSemidef_blockDiagonal_iff`, `posDef_blockDiagonal`,
  `posDef_blockDiagonal_iff`
- `isUnit_blockDiagonal`, `isUnit_blockDiagonal_iff`, `inv_blockDiagonal`,
  `inv_blockDiagonal_of_posDef`
- `streamBlockDiag`, `streamBlockDiag_def`, `streamBlockDiag_apply`, `streamBlockDiag_zero`,
  `streamBlockDiag_add`, `streamBlockDiag_smul`, `streamBlockDiag_sum`, `streamBlockDiag_one`,
  `diagonal_kronecker_eq_streamBlockDiag`, `one_kronecker_eq_streamBlockDiag`,
  `single_vecMulVec_kronecker_eq_streamBlockDiag`, `posDef_streamBlockDiag_iff`,
  `inv_streamBlockDiag_of_posDef`
- `blockDiagInverseFlops_le_dense`, `blockDiagInverseFlops_lt_dense`,
  `blockDiagInverseFlops_speedup`, `stinGpiInverseFlops_le_dense`

## Source correspondence

In `main.tex` (`arXiv:2309.06325v4`):
- Section III-A, Eqs. (27)–(30) (lines 593–613): Kronecker-product block-diagonal structure of
  stacked precoder matrices.
- Section IV-B Lemma 1 (lines 936–964) and Section IV-C (lines 1007–1031): blockwise inversion of
  `B(f̄)` and `D(v̄)` and cubic operation-count reduction from `((K_s + 1) M)^3` and `(K_t N)^3` to
  `(K_s + 1) M^3` and `K_t N^3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_06325

open Finset Matrix
open scoped ComplexOrder Kronecker

/-! ### 1. Hermitian, PosDef, and Inversion API on Canonical `Matrix.blockDiagonal` -/

/-- `Matrix.blockDiagonal B` is Hermitian whenever each diagonal block `B k` is Hermitian. -/
theorem isHermitian_blockDiagonal {m o : Type*} [DecidableEq o] {B : o → Matrix m m ℂ}
    (hB : ∀ k, (B k).IsHermitian) : (Matrix.blockDiagonal B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]
  congr 1
  funext k
  exact hB k

/-- `Matrix.blockDiagonal B` is Hermitian if and only if each block `B k` is Hermitian. -/
theorem isHermitian_blockDiagonal_iff {m o : Type*} [DecidableEq o]
    {B : o → Matrix m m ℂ} :
    (Matrix.blockDiagonal B).IsHermitian ↔ ∀ k, (B k).IsHermitian := by
  refine ⟨fun h k ↦ ?_, isHermitian_blockDiagonal⟩
  ext i j
  have hij := congrFun (congrFun h (i, k)) (j, k)
  simpa [Matrix.conjTranspose_apply, Matrix.blockDiagonal_apply_eq] using hij

/-- Blockwise matrix-vector multiplication for `Matrix.blockDiagonal`. -/
theorem mulVec_blockDiagonal {m o : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    (B : o → Matrix m m ℂ) (x : m × o → ℂ) (ik : m × o) :
    (Matrix.blockDiagonal B *ᵥ x) ik = (B ik.2 *ᵥ fun j ↦ x (j, ik.2)) ik.1 := by
  rcases ik with ⟨i, k⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single k]
  · simp [Matrix.blockDiagonal_apply_eq]
  · intro l _ hlk
    exact Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.blockDiagonal_apply_ne B i j hlk.symm]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- Block-sum decomposition of the quadratic form `star x ⬝ᵥ (Matrix.blockDiagonal B *ᵥ x)`. -/
theorem dotProduct_mulVec_blockDiagonal {m o : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    (B : o → Matrix m m ℂ) (x : m × o → ℂ) :
    star x ⬝ᵥ (Matrix.blockDiagonal B *ᵥ x) =
      ∑ k : o, star (fun i ↦ x (i, k)) ⬝ᵥ (B k *ᵥ fun i ↦ x (i, k)) := by
  simp only [dotProduct, Fintype.sum_prod_type, mulVec_blockDiagonal]
  exact Finset.sum_comm

/-- `Matrix.blockDiagonal B` is positive semidefinite whenever each block `B k` is positive
semidefinite. -/
theorem posSemidef_blockDiagonal {m o : Type*} [Finite m] [Finite o] [DecidableEq o]
    {B : o → Matrix m m ℂ} (hB : ∀ k, (B k).PosSemidef) :
    (Matrix.blockDiagonal B).PosSemidef := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite o
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_blockDiagonal fun k ↦ (hB k).isHermitian) fun x ↦ ?_
  rw [dotProduct_mulVec_blockDiagonal]
  exact Finset.sum_nonneg fun k _ ↦ (hB k).dotProduct_mulVec_nonneg _

/-- `Matrix.blockDiagonal B` is positive semidefinite if and only if each block `B k` is positive
semidefinite. -/
theorem posSemidef_blockDiagonal_iff {m o : Type*} [Finite m] [Finite o] [DecidableEq o]
    {B : o → Matrix m m ℂ} :
    (Matrix.blockDiagonal B).PosSemidef ↔ ∀ k, (B k).PosSemidef := by
  refine ⟨fun h k ↦ ?_, posSemidef_blockDiagonal⟩
  have hsub : (Matrix.blockDiagonal B).submatrix (fun i : m ↦ (i, k)) (fun i : m ↦ (i, k)) =
      B k := by
    ext i j
    simp [Matrix.blockDiagonal_apply_eq]
  rw [← hsub]
  exact h.submatrix _

/-- `Matrix.blockDiagonal B` is positive definite whenever each block `B k` is positive
definite. -/
theorem posDef_blockDiagonal {m o : Type*} [Finite m] [Finite o] [DecidableEq o]
    {B : o → Matrix m m ℂ} (hB : ∀ k, (B k).PosDef) :
    (Matrix.blockDiagonal B).PosDef := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite o
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_blockDiagonal fun k ↦ (hB k).isHermitian) fun x hx ↦ ?_
  rw [dotProduct_mulVec_blockDiagonal]
  obtain ⟨⟨i₀, k₀⟩, hik₀⟩ := Function.ne_iff.mp hx
  have hk₀ : (fun i ↦ x (i, k₀)) ≠ 0 := fun h0 ↦ hik₀ (congrFun h0 i₀)
  exact Finset.sum_pos' (fun k _ ↦ (hB k).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨k₀, Finset.mem_univ k₀, (hB k₀).dotProduct_mulVec_pos hk₀⟩

/-- `Matrix.blockDiagonal B` is positive definite if and only if each block `B k` is positive
definite. -/
theorem posDef_blockDiagonal_iff {m o : Type*} [Finite m] [Finite o] [DecidableEq o]
    {B : o → Matrix m m ℂ} :
    (Matrix.blockDiagonal B).PosDef ↔ ∀ k, (B k).PosDef := by
  refine ⟨fun h k ↦ ?_, posDef_blockDiagonal⟩
  have hsub : (Matrix.blockDiagonal B).submatrix (fun i : m ↦ (i, k)) (fun i : m ↦ (i, k)) =
      B k := by
    ext i j
    simp [Matrix.blockDiagonal_apply_eq]
  rw [← hsub]
  exact h.submatrix fun i₁ i₂ hi ↦ congrArg Prod.fst hi

/-- `Matrix.blockDiagonal B` is invertible whenever each block `B k` is invertible. -/
theorem isUnit_blockDiagonal {m o : Type*} [Fintype m] [Fintype o] [DecidableEq m] [DecidableEq o]
    {B : o → Matrix m m ℂ} (hB : ∀ k, IsUnit (B k)) :
    IsUnit (Matrix.blockDiagonal B) := by
  have hmul : Matrix.blockDiagonal B * Matrix.blockDiagonal (fun k ↦ (B k)⁻¹) = 1 := by
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
    congr 1
    funext k
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hB k))
  exact isUnit_iff_exists_inv.mpr ⟨_, hmul⟩

/-- `Matrix.blockDiagonal B` is invertible if and only if each block `B k` is invertible. -/
theorem isUnit_blockDiagonal_iff {m o : Type*} [Fintype m] [Fintype o]
    [DecidableEq m] [DecidableEq o] {B : o → Matrix m m ℂ} :
    IsUnit (Matrix.blockDiagonal B) ↔ ∀ k, IsUnit (B k) := by
  refine ⟨fun h k ↦ ?_, isUnit_blockDiagonal⟩
  obtain ⟨U, hU⟩ := h.exists_right_inv
  have hmul : B k * (U.submatrix (fun i : m ↦ (i, k)) (fun i : m ↦ (i, k))) = 1 := by
    ext i j
    have hij := congrFun (congrFun hU (i, k)) (j, k)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.ext_iff,
      and_true] at hij ⊢
    rw [Finset.sum_comm, Finset.sum_eq_single k] at hij
    · simpa [Matrix.blockDiagonal_apply_eq] using hij
    · intro l _ hlk
      exact Finset.sum_eq_zero fun r _ ↦ by simp [Matrix.blockDiagonal_apply_ne B i r hlk.symm]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  exact isUnit_iff_exists_inv.mpr ⟨_, hmul⟩

/-- Blockwise inversion of `Matrix.blockDiagonal`:
`(Matrix.blockDiagonal B)⁻¹ = Matrix.blockDiagonal (fun k ↦ (B k)⁻¹)` when each block is a unit. -/
theorem inv_blockDiagonal {m o : Type*} [Fintype m] [Fintype o]
    [DecidableEq m] [DecidableEq o] {B : o → Matrix m m ℂ} (hB : ∀ k, IsUnit (B k)) :
    (Matrix.blockDiagonal B)⁻¹ = Matrix.blockDiagonal (fun k ↦ (B k)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
  congr 1
  funext k
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hB k))

/-- Blockwise inversion of `Matrix.blockDiagonal` when each block is positive definite. -/
theorem inv_blockDiagonal_of_posDef {m o : Type*} [Fintype m] [Fintype o]
    [DecidableEq m] [DecidableEq o] {B : o → Matrix m m ℂ} (hB : ∀ k, (B k).PosDef) :
    (Matrix.blockDiagonal B)⁻¹ = Matrix.blockDiagonal (fun k ↦ (B k)⁻¹) :=
  inv_blockDiagonal fun k ↦ (hB k).isUnit

/-! ### 2. Stream-First Kronecker Block-Diagonal Representation (`o × m`) -/

/-- Stream-first reindexing `(Matrix.blockDiagonal B).submatrix Prod.swap Prod.swap` on `o × m`,
matching Kronecker products `E ⊗ₖ A : Matrix (o × m) (o × m) ℂ` in Eqs. (27)–(30). -/
def streamBlockDiag {o m : Type*} [DecidableEq o] (B : o → Matrix m m ℂ) :
    Matrix (o × m) (o × m) ℂ :=
  (Matrix.blockDiagonal B).submatrix Prod.swap Prod.swap

/-- Definitional unfolding of `streamBlockDiag`. -/
theorem streamBlockDiag_def {o m : Type*} [DecidableEq o] (B : o → Matrix m m ℂ) :
    streamBlockDiag B = (Matrix.blockDiagonal B).submatrix Prod.swap Prod.swap := by rfl

/-- Entrywise evaluation of `streamBlockDiag`. -/
@[simp] theorem streamBlockDiag_apply {o m : Type*} [DecidableEq o] (B : o → Matrix m m ℂ)
    (p q : o × m) :
    streamBlockDiag B p q = if p.1 = q.1 then B p.1 p.2 q.2 else 0 := by
  simp [streamBlockDiag_def, Matrix.blockDiagonal_apply]

/-- `streamBlockDiag` of zero blocks is zero. -/
@[simp] theorem streamBlockDiag_zero {o m : Type*} [DecidableEq o] :
    streamBlockDiag (fun _ : o ↦ (0 : Matrix m m ℂ)) = 0 := by
  ext p q
  simp

/-- Additivity of `streamBlockDiag`. -/
@[simp] theorem streamBlockDiag_add {o m : Type*} [DecidableEq o]
    (B₁ B₂ : o → Matrix m m ℂ) :
    streamBlockDiag (B₁ + B₂) = streamBlockDiag B₁ + streamBlockDiag B₂ := by
  ext p q
  by_cases h : p.1 = q.1 <;> simp [h]

/-- Scalar homogeneity of `streamBlockDiag`. -/
@[simp] theorem streamBlockDiag_smul {R o m : Type*} [SMulZeroClass R ℂ] [DecidableEq o]
    (c : R) (B : o → Matrix m m ℂ) :
    streamBlockDiag (fun k ↦ c • B k) = c • streamBlockDiag B := by
  ext p q
  by_cases h : p.1 = q.1 <;> simp [h]

/-- Finite-sum linearity of `streamBlockDiag`. -/
@[simp] theorem streamBlockDiag_sum {κ o m : Type*} [DecidableEq o] (s : Finset κ)
    (B : κ → o → Matrix m m ℂ) :
    streamBlockDiag (fun k ↦ ∑ j ∈ s, B j k) = ∑ j ∈ s, streamBlockDiag (B j) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext p q; simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha, ← ih, ← streamBlockDiag_add]
      rfl

/-- `streamBlockDiag` of identity blocks is the identity matrix. -/
@[simp] theorem streamBlockDiag_one {o m : Type*} [DecidableEq o] [DecidableEq m] :
    streamBlockDiag (fun _ : o ↦ (1 : Matrix m m ℂ)) = 1 := by
  ext ⟨k, i⟩ ⟨l, j⟩
  by_cases h : k = l <;> simp [h, Matrix.one_apply, Prod.ext_iff]

/-- Blockwise multiplication of `streamBlockDiag` matrices. -/
@[simp] theorem streamBlockDiag_mul {o m : Type*} [Fintype o] [Fintype m] [DecidableEq o]
    (B₁ B₂ : o → Matrix m m ℂ) :
    streamBlockDiag B₁ * streamBlockDiag B₂ = streamBlockDiag (fun k ↦ B₁ k * B₂ k) := by
  have hbij : Function.Bijective (Prod.swap : o × m → m × o) :=
    Function.bijective_iff_has_inverse.mpr ⟨Prod.swap, Prod.swap_swap, Prod.swap_swap⟩
  rw [streamBlockDiag_def, streamBlockDiag_def, streamBlockDiag_def,
    ← Matrix.submatrix_mul (Matrix.blockDiagonal B₁) (Matrix.blockDiagonal B₂)
      Prod.swap Prod.swap Prod.swap hbij,
    ← Matrix.blockDiagonal_mul]

/-- Kronecker product `(Matrix.diagonal d) ⊗ₖ A` equals `streamBlockDiag (fun k ↦ d k • A)`. -/
theorem diagonal_kronecker_eq_streamBlockDiag {o m : Type*} [DecidableEq o] (d : o → ℂ)
    (A : Matrix m m ℂ) :
    Matrix.diagonal d ⊗ₖ A = streamBlockDiag (fun k ↦ d k • A) := by
  ext ⟨k, i⟩ ⟨l, j⟩
  by_cases h : k = l <;> simp [h]

/-- Kronecker product `(1 : Matrix o o ℂ) ⊗ₖ A` equals `streamBlockDiag (fun _ ↦ A)`. -/
theorem one_kronecker_eq_streamBlockDiag {o m : Type*} [DecidableEq o] (A : Matrix m m ℂ) :
    (1 : Matrix o o ℂ) ⊗ₖ A = streamBlockDiag (fun _ : o ↦ A) := by
  simpa [← Matrix.diagonal_one] using
    diagonal_kronecker_eq_streamBlockDiag (fun _ : o ↦ (1 : ℂ)) A

/-- Rank-one basis outer product `vecMulVec (Pi.single k₀ 1) (star (Pi.single k₀ 1)) ⊗ₖ A` is a
single-block `streamBlockDiag`. -/
theorem single_vecMulVec_kronecker_eq_streamBlockDiag {o m : Type*} [DecidableEq o] (k₀ : o)
    (A : Matrix m m ℂ) :
    Matrix.vecMulVec (Pi.single k₀ (1 : ℂ)) (star (Pi.single k₀ (1 : ℂ))) ⊗ₖ A =
      streamBlockDiag (fun k ↦ if k = k₀ then A else 0) := by
  have hdiag : Matrix.vecMulVec (Pi.single k₀ (1 : ℂ)) (star (Pi.single k₀ (1 : ℂ))) =
      Matrix.diagonal (Pi.single k₀ (1 : ℂ)) := by
    ext k l
    by_cases hk : k = k₀
    · subst hk
      by_cases hl : k = l <;> simp [Matrix.vecMulVec_apply, hl, eq_comm]
    · simp [Matrix.vecMulVec_apply, Matrix.diagonal_apply, hk]
  rw [hdiag, diagonal_kronecker_eq_streamBlockDiag]
  congr 1
  funext k
  by_cases hk : k = k₀ <;> simp [hk]

/-- `streamBlockDiag B` is Hermitian if and only if each block `B k` is Hermitian. -/
@[simp] theorem isHermitian_streamBlockDiag_iff {o m : Type*} [DecidableEq o]
    {B : o → Matrix m m ℂ} :
    (streamBlockDiag B).IsHermitian ↔ ∀ k, (B k).IsHermitian := by
  rw [streamBlockDiag_def]
  refine ⟨fun h k ↦ ?_, fun h ↦ (isHermitian_blockDiagonal h).submatrix Prod.swap⟩
  have h' : (Matrix.blockDiagonal B).IsHermitian := by
    have hs := h.submatrix Prod.swap
    simpa [Matrix.submatrix_submatrix] using hs
  exact isHermitian_blockDiagonal_iff.mp h' k

/-- `streamBlockDiag B` is positive semidefinite if and only if each block `B k` is positive
semidefinite. -/
@[simp] theorem posSemidef_streamBlockDiag_iff {o m : Type*} [Finite o] [Finite m]
    [DecidableEq o] {B : o → Matrix m m ℂ} :
    (streamBlockDiag B).PosSemidef ↔ ∀ k, (B k).PosSemidef := by
  let _ := Fintype.ofFinite o
  let _ := Fintype.ofFinite m
  rw [streamBlockDiag_def]
  refine ⟨fun h k ↦ ?_, fun h ↦ (posSemidef_blockDiagonal h).submatrix Prod.swap⟩
  have h' : (Matrix.blockDiagonal B).PosSemidef := by
    have hs := h.submatrix Prod.swap
    simpa [Matrix.submatrix_submatrix] using hs
  exact posSemidef_blockDiagonal_iff.mp h' k

/-- `streamBlockDiag B` is positive definite if and only if each block `B k` is positive
definite. -/
@[simp] theorem posDef_streamBlockDiag_iff {o m : Type*} [Finite o] [Finite m] [DecidableEq o]
    {B : o → Matrix m m ℂ} :
    (streamBlockDiag B).PosDef ↔ ∀ k, (B k).PosDef := by
  let _ := Fintype.ofFinite o
  let _ := Fintype.ofFinite m
  rw [streamBlockDiag_def]
  refine ⟨fun h k ↦ ?_, fun h ↦
    (posDef_blockDiagonal h).submatrix Prod.swap_injective⟩
  have h' : (Matrix.blockDiagonal B).PosDef := by
    have hs := h.submatrix Prod.swap_injective
    simpa [Matrix.submatrix_submatrix] using hs
  exact posDef_blockDiagonal_iff.mp h' k

/-- Blockwise inversion of `streamBlockDiag` when every block is invertible. -/
@[simp] theorem inv_streamBlockDiag {o m : Type*} [Fintype o] [Fintype m]
    [DecidableEq o] [DecidableEq m] {B : o → Matrix m m ℂ} (hB : ∀ k, IsUnit (B k)) :
    (streamBlockDiag B)⁻¹ = streamBlockDiag (fun k ↦ (B k)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [streamBlockDiag_mul, ← streamBlockDiag_one]
  congr 1
  funext k
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hB k))

/-- Blockwise inversion of `streamBlockDiag` when every block is positive definite. -/
theorem inv_streamBlockDiag_of_posDef {o m : Type*} [Fintype o] [Fintype m]
    [DecidableEq o] [DecidableEq m] {B : o → Matrix m m ℂ} (hB : ∀ k, (B k).PosDef) :
    (streamBlockDiag B)⁻¹ = streamBlockDiag (fun k ↦ (B k)⁻¹) :=
  inv_streamBlockDiag fun k ↦ (hB k).isUnit

/-! ### 3. Operation-Count Complexity Bounds (Section IV-C) -/

/-- Operation-count inequality (Section IV-C): inverting `K` blocks of size `M × M` costs
`K * M ^ 3`, which never exceeds the dense `(K * M) ^ 3` complexity. -/
theorem blockDiagInverseFlops_le_dense (K M : ℕ) : K * M ^ 3 ≤ (K * M) ^ 3 := by
  rw [mul_pow]
  refine Nat.mul_le_mul_right (M ^ 3) ?_
  rcases K with _ | K
  · simp
  · calc K + 1 = (K + 1) * 1 := (mul_one _).symm
      _ ≤ (K + 1) * (K + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (Nat.succ_pos K))
      _ = (K + 1) ^ 3 := by ring

/-- Strict complexity improvement `K * M ^ 3 < (K * M) ^ 3` whenever `1 < K` and `0 < M`. -/
theorem blockDiagInverseFlops_lt_dense {K M : ℕ} (hK : 1 < K) (hM : 0 < M) :
    K * M ^ 3 < (K * M) ^ 3 := by
  rw [mul_pow]
  refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hM 3)
  calc K = K * 1 := (mul_one K).symm
    _ < K * K ^ 2 := Nat.mul_lt_mul_of_pos_left (by nlinarith) (by omega)
    _ = K ^ 3 := by ring

/-- Exact `K ^ 2` speedup factor between dense `(K * M) ^ 3` and block-diagonal `K * M ^ 3`
matrix inversion. -/
theorem blockDiagInverseFlops_speedup (K M : ℕ) : (K * M) ^ 3 = K ^ 2 * (K * M ^ 3) := by
  ring

/-- Two-stage STIN-GPI complexity bound (Section IV-C, lines 1024–1031):
`(K_s + 1) * M ^ 3 + K_t * N ^ 3 ≤ ((K_s + 1) * M) ^ 3 + (K_t * N) ^ 3`. -/
theorem stinGpiInverseFlops_le_dense (K_s M K_t N : ℕ) :
    (K_s + 1) * M ^ 3 + K_t * N ^ 3 ≤ ((K_s + 1) * M) ^ 3 + (K_t * N) ^ 3 :=
  Nat.add_le_add (blockDiagInverseFlops_le_dense (K_s + 1) M)
    (blockDiagInverseFlops_le_dense K_t N)

end Papers.arxiv_2309_06325
