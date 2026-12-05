module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Hamadi, K. Jbilou, A. Ratnani, "A
   model reduction method for large-scale linear multidimensional dynamical systems",
   arXiv:2305.09361, https://arxiv.org/abs/2305.09361. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09361/README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2305_09361.EinsteinTensor

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tensor Global and Extended Global Arnoldi Krylov Processes

This module formalizes Section 2.1.1
of Hamadi, Jbilou, and Ratnani, *A model reduction method for large-scale linear multidimensional
dynamical systems* (`arXiv:2305.09361`), inside `namespace Papers.arxiv_2305_09361`:

1. **Products `⊛` and `⋄` (Definition 10, Propositions 2.3–2.4 `\label{npd}`)**:
   - `circledast`: `P ⊛ 𝒥` (`blockTensorMatrix (fun r s ↦ P r s • 𝒥)`), matching
     `(P ⊛ 𝒥)(i, :, i, :) = P ⊗ 𝒥(i, :, i, :)`, Kronecker specialization when `K₁ = 1`,
     compatibility with matrix multiplication `(P * Q) ⊛ ℐ_K = (P ⊛ ℐ_K) * (Q ⊛ ℐ_K)` and
     `globalArnoldiBasis_mul_circledast_mul`, and block-action
     `rowBlockSeq V * (P ⊛ ℐ_K) = rowBlockSeq (fun s ↦ ∑ r, P r s • V r)`.
   - `diamondProd` (`Eᵀ ⋄ F`): Gram matrix `[⟨E_i, F_j⟩]` of 2-mode slices, with bilinearity and
     `Eᵀ ⋄ (F * (S ⊛ ℐ_K)) = (Eᵀ ⋄ F) * S`.
2. **Classic Tensor Global Arnoldi (Section 2.1.1, Algorithm 1 `\label{tengloalgo}`)**:
   - `tensorKrylovSubspace`, constructive MGS tensor sequence `globalArnoldiTensor` with
     `globalArnoldiTensor_norm_le`, orthonormal basis `globalArnoldiBasis`, upper-Hessenberg
     matrices `globalArnoldiH` and `globalArnoldiHBar`, Arnoldi decomposition `globalArnoldi_decomp`
     (Equation `decomp`), Galerkin Hessenberg identities `globalArnoldi_hessenberg` and
     `globalArnoldi_hessenberg_sq`, Krylov span characterization, and a concrete non-breakdown
     witness.

## Source correspondence

Corresponds to `ML_MOR_arxiv_ver.tex`, Section 2.1.1:
* Equation (`t_ks`): `tensorKrylovSubspace`.
* Definition 10 & Proposition 2.3 (lines 502–505): `circledast`,
  `circledast_slice_diag`, `circledast_mul_one`, `globalArnoldiBasis_mul_circledast_mul`.
* Proposition 2.4: `diamondProd`, `diamondProd_add_left`,
  `diamondProd_add_right`, `diamondProd_mul_circledast`.
* Algorithm 1 & Equations (`decomp`, 529): `globalArnoldiTensor`,
  `globalArnoldiTensor_norm_le`, `globalArnoldiBasis`, `globalArnoldiH`, `globalArnoldiHBar`,
  `globalArnoldiBasis_diamond_self`, `globalArnoldi_decomp`, `globalArnoldi_hessenberg`,
  `globalArnoldi_hessenberg_sq`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09361

open scoped Kronecker Matrix Matrix.Norms.Frobenius

/-! ### 1. Products `⊛` and `⋄` -/

/-- Block-scalar Kronecker product `P ⊛ 𝒥` building the `K₁ × m K₂ × K₁ × n K₂` block tensor
whose `(r, s)` block is `P r s • 𝒥`. On every diagonal slice it satisfies
`(P ⊛ 𝒥)(i, :, i, :) = P ⊗ 𝒥(i, :, i, :)`. -/
def circledast {m n K₁ K₂ : ℕ} {R : Type*} [Semiring R]
    (P : Matrix (Fin m) (Fin n) R) (J : Tensor4 K₁ K₂ K₁ K₂ R) :
    Tensor4 K₁ (m * K₂) K₁ (n * K₂) R :=
  blockTensorMatrix (fun r s ↦ P r s • J)

theorem circledast_def {m n K₁ K₂ : ℕ} {R : Type*} [Semiring R]
    (P : Matrix (Fin m) (Fin n) R) (J : Tensor4 K₁ K₂ K₁ K₂ R) :
    circledast P J = blockTensorMatrix (fun r s ↦ P r s • J) := rfl

@[simp]
theorem circledast_apply {m n K₁ K₂ : ℕ} {R : Type*} [Semiring R]
    (P : Matrix (Fin m) (Fin n) R) (J : Tensor4 K₁ K₂ K₁ K₂ R)
    (k₁ : Fin K₁) (r : Fin m) (k₂ : Fin K₂) (i₁ : Fin K₁) (s : Fin n) (i₂ : Fin K₂) :
    circledast P J (k₁, finProdFinEquiv (r, k₂)) (i₁, finProdFinEquiv (s, i₂)) =
      P r s * J (k₁, k₂) (i₁, i₂) := by
  simp [circledast]

/-- Diagonal-slice Kronecker identity: for every `i : Fin K₁`, the slice `(P ⊛ 𝒥)(i, :, i, :)`
equals the Kronecker product `P ⊗ₖ 𝒥(i, :, i, :)`. -/
theorem circledast_slice_diag {m n K₁ K₂ : ℕ} {R : Type*} [Semiring R]
    (P : Matrix (Fin m) (Fin n) R) (J : Tensor4 K₁ K₂ K₁ K₂ R)
    (i : Fin K₁) (r : Fin m) (k₂ : Fin K₂) (s : Fin n) (i₂ : Fin K₂) :
    circledast P J (i, finProdFinEquiv (r, k₂)) (i, finProdFinEquiv (s, i₂)) =
      (P ⊗ₖ Matrix.of fun a b : Fin K₂ ↦ J (i, a) (i, b)) (r, k₂) (s, i₂) := by
  simp

theorem circledast_one_left_one {m K₁ K₂ : ℕ} {R : Type*} [CommSemiring R] :
    circledast (1 : Matrix (Fin m) (Fin m) R) (1 : Tensor4 K₁ K₂ K₁ K₂ R) = 1 := by
  classical
  have h : (fun r s : Fin m ↦ (1 : Matrix (Fin m) (Fin m) R) r s •
      (1 : Tensor4 K₁ K₂ K₁ K₂ R)) =
      fun r s : Fin m ↦ if r = s then (1 : Tensor4 K₁ K₂ K₁ K₂ R) else 0 := by
    ext r s j k
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs]
  rw [circledast_def, h]
  exact blockTensorMatrix_one m K₁ K₂

theorem circledast_transpose {m n K₁ K₂ : ℕ} {R : Type*} [Semiring R]
    (P : Matrix (Fin m) (Fin n) R) (J : Tensor4 K₁ K₂ K₁ K₂ R) :
    (circledast P J)ᵀ = circledast Pᵀ Jᵀ := by
  rw [circledast_def, circledast_def, blockTensorMatrix_transpose]
  congr 1

theorem circledast_add_left {m n K₁ K₂ : ℕ} {R : Type*} [Semiring R]
    (P Q : Matrix (Fin m) (Fin n) R) (J : Tensor4 K₁ K₂ K₁ K₂ R) :
    circledast (P + Q) J = circledast P J + circledast Q J := by
  ext ⟨k₁, kp⟩ ⟨i₁, ip⟩
  rw [← finProdFinEquiv.apply_symm_apply kp, ← finProdFinEquiv.apply_symm_apply ip]
  rcases finProdFinEquiv.symm kp with ⟨r, k₂⟩
  rcases finProdFinEquiv.symm ip with ⟨s, i₂⟩
  simp [add_mul]

theorem circledast_smul_left {m n K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (P : Matrix (Fin m) (Fin n) R) (J : Tensor4 K₁ K₂ K₁ K₂ R) :
    circledast (c • P) J = c • circledast P J := by
  ext ⟨k₁, kp⟩ ⟨i₁, ip⟩
  rw [← finProdFinEquiv.apply_symm_apply kp, ← finProdFinEquiv.apply_symm_apply ip]
  rcases finProdFinEquiv.symm kp with ⟨r, k₂⟩
  rcases finProdFinEquiv.symm ip with ⟨s, i₂⟩
  simp [mul_assoc]

/-- Multiplicative compatibility of `circledast` with the identity tensor:
`(P * Q) ⊛ ℐ_K = (P ⊛ ℐ_K) * (Q ⊛ ℐ_K)`. -/
theorem circledast_mul_one {m n p K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (P : Matrix (Fin m) (Fin n) R) (Q : Matrix (Fin n) (Fin p) R) :
    circledast (P * Q) (1 : Tensor4 K₁ K₂ K₁ K₂ R) =
      circledast P (1 : Tensor4 K₁ K₂ K₁ K₂ R) * circledast Q (1 : Tensor4 K₁ K₂ K₁ K₂ R) := by
  rw [circledast_def, circledast_def, circledast_def, blockTensorMatrix_mul]
  congr 1
  ext r t j k
  simp only [Matrix.sum_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Right action of `P ⊛ ℐ_K` on a row-block tensor `rowBlockSeq V` yields linear combinations
of slices: `rowBlockSeq V * (P ⊛ 1) = rowBlockSeq (fun s ↦ ∑ r, P r s • V r)`. -/
theorem rowBlockSeq_mul_circledast_one {m n J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (V : Fin m → Tensor4 J₁ J₂ K₁ K₂ R) (P : Matrix (Fin m) (Fin n) R) :
    rowBlockSeq V * circledast P (1 : Tensor4 K₁ K₂ K₁ K₂ R) =
      rowBlockSeq (fun s ↦ ∑ r : Fin m, P r s • V r) := by
  rw [circledast_def, rowBlockSeq_mul_blockTensorMatrix]
  congr 1
  ext s j k
  simp [Matrix.sum_apply, smul_eq_mul, mul_comm]

/-- Left action of `Pᵀ ⊛ ℐ_K` on `rowBlock1Seq W` (transpose dual of
`rowBlockSeq_mul_circledast_one`). -/
theorem circledast_one_mul_rowBlock1Seq {m n J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (P : Matrix (Fin m) (Fin n) R) (W : Fin n → Tensor4 K₁ K₂ J₁ J₂ R) :
    circledast P (1 : Tensor4 K₁ K₂ K₁ K₂ R) * rowBlock1Seq W =
      rowBlock1Seq (fun r ↦ ∑ s : Fin n, P r s • W s) := by
  rw [circledast_def, blockTensorMatrix_mul_rowBlock1Seq]
  congr 1
  ext r j k
  simp [Matrix.sum_apply]

/-- Diamond product `Eᵀ ⋄ F`: for `E ∈ ℝ^{J₁ × J₂ × K₁ × m K₂}` and
`F ∈ ℝ^{J₁ × J₂ × K₁ × n K₂}`, `(Eᵀ ⋄ F)_{i,j} = ⟨E_i, F_j⟩` where `E_i, F_j` are the `i`-th
and `j`-th `2`-mode slices of `E` and `F`. -/
def diamondProd {m n J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (E : Tensor4 J₁ J₂ K₁ (m * K₂) R) (F : Tensor4 J₁ J₂ K₁ (n * K₂) R) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ tensor4Inner (rowBlockSlice E i) (rowBlockSlice F j)

theorem diamondProd_apply {m n J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (E : Tensor4 J₁ J₂ K₁ (m * K₂) R) (F : Tensor4 J₁ J₂ K₁ (n * K₂) R)
    (i : Fin m) (j : Fin n) :
    diamondProd E F i j = tensor4Inner (rowBlockSlice E i) (rowBlockSlice F j) := rfl

theorem diamondProd_transpose {m n J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (E : Tensor4 J₁ J₂ K₁ (m * K₂) R) (F : Tensor4 J₁ J₂ K₁ (n * K₂) R) :
    (diamondProd E F)ᵀ = diamondProd F E := by
  ext i j
  exact tensor4Inner_symm _ _

/-- Left additivity of the diamond product: `(E + F)ᵀ ⋄ G = Eᵀ ⋄ G + Fᵀ ⋄ G`. -/
theorem diamondProd_add_left {m n J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (E F : Tensor4 J₁ J₂ K₁ (m * K₂) R) (G : Tensor4 J₁ J₂ K₁ (n * K₂) R) :
    diamondProd (E + F) G = diamondProd E G + diamondProd F G := by
  ext i j
  simp [diamondProd_apply, tensor4Inner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    add_mul, Finset.sum_add_distrib]

/-- Right additivity of the diamond product: `Eᵀ ⋄ (F + G) = Eᵀ ⋄ F + Eᵀ ⋄ G`. -/
theorem diamondProd_add_right {m n J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (E : Tensor4 J₁ J₂ K₁ (m * K₂) R) (F G : Tensor4 J₁ J₂ K₁ (n * K₂) R) :
    diamondProd E (F + G) = diamondProd E F + diamondProd E G := by
  ext i j
  simp [diamondProd_apply, tensor4Inner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    mul_add, Finset.sum_add_distrib]

theorem diamondProd_smul_right {m n J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (E : Tensor4 J₁ J₂ K₁ (m * K₂) R) (F : Tensor4 J₁ J₂ K₁ (n * K₂) R) :
    diamondProd E (c • F) = c • diamondProd E F := by
  ext i j
  have hslice : rowBlockSlice (c • F) j = c • rowBlockSlice F j := by
    ext a b; rfl
  simp [diamondProd_apply, tensor4Inner_def, hslice, Matrix.mul_smul, Matrix.trace_smul]

theorem diamondProd_sub_right {m n J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommRing R]
    (E : Tensor4 J₁ J₂ K₁ (m * K₂) R) (F G : Tensor4 J₁ J₂ K₁ (n * K₂) R) :
    diamondProd E (F - G) = diamondProd E F - diamondProd E G := by
  rw [sub_eq_add_neg, diamondProd_add_right, ← neg_one_smul R G, diamondProd_smul_right]
  simp [sub_eq_add_neg]

theorem diamondProd_sum_right {ι : Type*} (s : Finset ι) {m n J₁ J₂ K₁ K₂ : ℕ}
    {R : Type*} [CommRing R] (E : Tensor4 J₁ J₂ K₁ (m * K₂) R)
    (f : ι → Tensor4 J₁ J₂ K₁ (n * K₂) R) :
    diamondProd E (∑ i ∈ s, f i) = ∑ i ∈ s, diamondProd E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext a b
    have h0 : rowBlockSlice (0 : Tensor4 J₁ J₂ K₁ (n * K₂) R) b = 0 := by ext j k; rfl
    simp [diamondProd_apply, h0, tensor4Inner_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, diamondProd_add_right, ih]

/-- Associativity of `diamondProd` with `circledast` right multiplication:
`Eᵀ ⋄ (F * (S ⊛ ℐ_K)) = (Eᵀ ⋄ F) * S`. -/
theorem diamondProd_mul_circledast {m n p J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (E : Tensor4 J₁ J₂ K₁ (m * K₂) R) (F : Tensor4 J₁ J₂ K₁ (n * K₂) R)
    (S : Matrix (Fin n) (Fin p) R) :
    diamondProd E (F * circledast S (1 : Tensor4 K₁ K₂ K₁ K₂ R)) = diamondProd E F * S := by
  have hF : F = rowBlockSeq (rowBlockSlice F) := (rowBlockSeq_rowBlockSlice F).symm
  conv_lhs => rw [hF, rowBlockSeq_mul_circledast_one]
  ext i j
  rw [diamondProd_apply, rowBlockSlice_rowBlockSeq, Matrix.mul_apply]
  simp only [tensor4Inner_def, diamondProd_apply, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- **Norm squared via `diamondProd`**: for `X = 𝒱̃_m * (M ⊛ 1)` with `𝒱̃_mᵀ ⋄ 𝒱̃_m = 1`,
`‖X‖² = ‖M‖²`. -/
theorem norm_sq_rowBlockSeq_mul_circledast {m n J₁ J₂ K₁ K₂ : ℕ}
    {V : Tensor4 J₁ J₂ K₁ (m * K₂) ℝ} (hV : diamondProd V V = 1)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖V * circledast M (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)‖ ^ 2 = ‖M‖ ^ 2 := by
  let X := V * circledast M (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)
  have hX_inner : tensor4Inner X X = (diamondProd X X).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, diamondProd_apply]
    have hX : X = rowBlockSeq (rowBlockSlice X) := (rowBlockSeq_rowBlockSlice X).symm
    conv_lhs => rw [hX]
    simp only [tensor4Inner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [Fintype.sum_prod_type]
    have hswap : (∑ k₁ : Fin K₁, ∑ kp : Fin (n * K₂), ∑ j : Fin J₁ × Fin J₂,
        rowBlockSeq (rowBlockSlice X) j (k₁, kp) * rowBlockSeq (rowBlockSlice X) j (k₁, kp)) =
        ∑ kp : Fin (n * K₂), ∑ k₁ : Fin K₁, ∑ j : Fin J₁ × Fin J₂,
          rowBlockSeq (rowBlockSlice X) j (k₁, kp) * rowBlockSeq (rowBlockSlice X) j (k₁, kp) :=
      Finset.sum_comm
    rw [hswap, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [Fintype.sum_prod_type, rowBlockSeq_apply]
  have hDX : diamondProd X X = Mᵀ * M := by
    have h1 : diamondProd V X = M := by
      rw [show X = V * circledast M (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) from rfl,
        diamondProd_mul_circledast, hV, Matrix.one_mul]
    have h2 : diamondProd X V = Mᵀ := by
      rw [← diamondProd_transpose, h1]
    rw [show X = V * circledast M (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) from rfl,
      diamondProd_mul_circledast, h2]
  rw [← tensor4Inner_self_eq_norm_sq, hX_inner, hDX,
    ← Matrix.conjTranspose_eq_transpose_of_trivial M,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq]

/-! ### 2. Classic Tensor Global Arnoldi Process (Section 2.1.1, Algorithm 1) -/

/-- $m$-th tensor Krylov subspace `𝒦_m(𝒜, ℬ) = span {ℬ, 𝒜*ℬ, …, 𝒜^{m-1}*ℬ}`. -/
def tensorKrylovSubspace {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Submodule ℝ (Tensor4 J₁ J₂ K₁ K₂ ℝ) :=
  Submodule.span ℝ ((fun r : ℕ ↦ A ^ r * B) '' Set.Iio m)

theorem tensorKrylovSubspace_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    tensorKrylovSubspace A B m = Submodule.span ℝ ((fun r : ℕ ↦ A ^ r * B) '' Set.Iio m) := rfl

theorem pow_mul_mem_tensorKrylovSubspace {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {r m : ℕ} (hr : r < m) :
    A ^ r * B ∈ tensorKrylovSubspace A B m :=
  Submodule.subset_span ⟨r, hr, rfl⟩

/-- Euclidean vectorization of `Tensor4 J₁ J₂ K₁ K₂ ℝ` preserving the tensor Frobenius inner
product `tensor4Inner`. -/
def tensor4EuclideanEquiv (J₁ J₂ K₁ K₂ : ℕ) :
    Tensor4 J₁ J₂ K₁ K₂ ℝ ≃ₗ[ℝ]
      EuclideanSpace ℝ ((Fin J₁ × Fin J₂) × (Fin K₁ × Fin K₂)) where
  toFun X := WithLp.toLp 2 (Function.uncurry X)
  invFun v := Matrix.of fun j k ↦ v (j, k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem tensor4EuclideanEquiv_apply {J₁ J₂ K₁ K₂ : ℕ} (X : Tensor4 J₁ J₂ K₁ K₂ ℝ)
    (j : Fin J₁ × Fin J₂) (k : Fin K₁ × Fin K₂) :
    tensor4EuclideanEquiv J₁ J₂ K₁ K₂ X (j, k) = X j k := rfl

@[simp]
theorem tensor4EuclideanEquiv_symm_apply {J₁ J₂ K₁ K₂ : ℕ}
    (v : EuclideanSpace ℝ ((Fin J₁ × Fin J₂) × (Fin K₁ × Fin K₂)))
    (j : Fin J₁ × Fin J₂) (k : Fin K₁ × Fin K₂) :
    (tensor4EuclideanEquiv J₁ J₂ K₁ K₂).symm v j k = v (j, k) := rfl

theorem inner_tensor4EuclideanEquiv {J₁ J₂ K₁ K₂ : ℕ} (X Y : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    inner ℝ (tensor4EuclideanEquiv J₁ J₂ K₁ K₂ X) (tensor4EuclideanEquiv J₁ J₂ K₁ K₂ Y) =
      tensor4Inner X Y := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [tensor4EuclideanEquiv_apply, RCLike.inner_apply, conj_trivial, tensor4Inner_def,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

theorem norm_tensor4EuclideanEquiv {J₁ J₂ K₁ K₂ : ℕ} (X : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    ‖tensor4EuclideanEquiv J₁ J₂ K₁ K₂ X‖ = ‖X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_tensor4EuclideanEquiv, tensor4Inner_self_eq_norm_sq]

/-- Unfolded matrix operator `A ⊗ₖ I_{K₁ K₂}` acting on vectorized `Tensor4 J₁ J₂ K₁ K₂ ℝ`. -/
def globalArnoldiOp {J₁ J₂ : ℕ} (K₁ K₂ : ℕ) (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) :
    Matrix ((Fin J₁ × Fin J₂) × (Fin K₁ × Fin K₂))
      ((Fin J₁ × Fin J₂) × (Fin K₁ × Fin K₂)) ℝ :=
  A ⊗ₖ (1 : Matrix (Fin K₁ × Fin K₂) (Fin K₁ × Fin K₂) ℝ)

theorem toEuclideanLin_globalArnoldiOp {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (X : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    (globalArnoldiOp K₁ K₂ A).toEuclideanLin (tensor4EuclideanEquiv J₁ J₂ K₁ K₂ X) =
      tensor4EuclideanEquiv J₁ J₂ K₁ K₂ (A * X) := by
  classical
  apply WithLp.ofLp_injective 2
  ext ⟨j, k⟩
  rcases k with ⟨k₁, k₂⟩
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, globalArnoldiOp, Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type,
    tensor4EuclideanEquiv_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun j'' _ ↦ ?_
  simp [Prod.ext_iff, ite_and, mul_ite, ite_mul]

theorem pow_toEuclideanLin_globalArnoldiOp {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (X : Tensor4 J₁ J₂ K₁ K₂ ℝ) (r : ℕ) :
    ((globalArnoldiOp K₁ K₂ A).toEuclideanLin ^ r) (tensor4EuclideanEquiv J₁ J₂ K₁ K₂ X) =
      tensor4EuclideanEquiv J₁ J₂ K₁ K₂ (A ^ r * X) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, toEuclideanLin_globalArnoldiOp, pow_succ',
      Matrix.mul_assoc]

/-- The `r`-th orthonormal tensor `𝒱_{r+1}` produced by the classic tensor global Arnoldi
process. -/
noncomputable def globalArnoldiTensor {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (r : ℕ) :
    Tensor4 J₁ J₂ K₁ K₂ ℝ :=
  (tensor4EuclideanEquiv J₁ J₂ K₁ K₂).symm
    (Matrix.arnoldiVec (globalArnoldiOp K₁ K₂ A) (tensor4EuclideanEquiv J₁ J₂ K₁ K₂ B) r)

/-- Stacked basis tensor `𝒱̃_m = |𝒱_1, …, 𝒱_m|₂ ∈ ℝ^{J₁ × J₂ × K₁ × m K₂}` produced by the
classic tensor global Arnoldi process. -/
noncomputable def globalArnoldiBasis {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Tensor4 J₁ J₂ K₁ (m * K₂) ℝ :=
  rowBlockSeq (fun r : Fin m ↦ globalArnoldiTensor A B r)

/-- Associativity of `globalArnoldiBasis` with `circledast` matrix multiplication:
`𝒱̃_m * ((P * Q) ⊛ ℐ_K) = 𝒱̃_m * ((P ⊛ ℐ_K) * (Q ⊛ ℐ_K))`. -/
theorem globalArnoldiBasis_mul_circledast_mul {J₁ J₂ K₁ K₂ m n p : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin p) ℝ) :
    globalArnoldiBasis A B m * circledast (P * Q) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) =
      globalArnoldiBasis A B m *
        (circledast P (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) *
          circledast Q (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)) := by
  rw [circledast_mul_one]

/-- Square upper-Hessenberg matrix `H_m ∈ ℝ^{m × m}` produced by the classic tensor global Arnoldi
process. -/
noncomputable def globalArnoldiH {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.arnoldiH (globalArnoldiOp K₁ K₂ A) (tensor4EuclideanEquiv J₁ J₂ K₁ K₂ B) m

/-- Subdiagonal norm `h_{r+1, r}` at step `r` of the classic tensor global Arnoldi process. -/
noncomputable def globalArnoldiSubdiag {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (r : ℕ) : ℝ :=
  Matrix.arnoldiSubdiag (globalArnoldiOp K₁ K₂ A) (tensor4EuclideanEquiv J₁ J₂ K₁ K₂ B) r

/-- Rectangular `(m + 1) × m` upper-Hessenberg matrix `H̄_m` produced by the classic tensor global
Arnoldi process. -/
noncomputable def globalArnoldiHBar {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin m) ℝ :=
  Matrix.of fun s c ↦ globalArnoldiH A B (m + 1) s c.castSucc

theorem globalArnoldiTensor_zero {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    globalArnoldiTensor A B 0 = ‖B‖⁻¹ • B := by
  ext j k
  simp [globalArnoldiTensor, Matrix.arnoldiVec_zero, norm_tensor4EuclideanEquiv]

/-- Every basis tensor `𝒱_r` produced by the classic tensor global Arnoldi process has norm `≤ 1`.
-/
theorem globalArnoldiTensor_norm_le {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (r : ℕ) :
    ‖globalArnoldiTensor A B r‖ ≤ 1 := by
  let e := tensor4EuclideanEquiv J₁ J₂ K₁ K₂
  let M := globalArnoldiOp K₁ K₂ A
  have hnorm_eq : ‖globalArnoldiTensor A B r‖ = ‖Matrix.arnoldiVec M (e B) r‖ := by
    rw [← norm_tensor4EuclideanEquiv, globalArnoldiTensor, e.apply_symm_apply]
  rw [hnorm_eq]
  have hinv_le : ∀ x : EuclideanSpace ℝ ((Fin J₁ × Fin J₂) × (Fin K₁ × Fin K₂)),
      ‖‖x‖⁻¹ • x‖ ≤ 1 := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  cases r with
  | zero =>
    rw [Matrix.arnoldiVec_zero]
    exact hinv_le _
  | succ r =>
    rw [Matrix.arnoldiVec_succ, Matrix.arnoldiSubdiag_def]
    exact hinv_le _

theorem isUpperHessenberg_globalArnoldiH {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    (globalArnoldiH A B m).IsUpperHessenberg :=
  Matrix.isUpperHessenberg_arnoldiH _ _ _

theorem finrank_tensorKrylovSubspace_eq {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Module.finrank ℝ (Module.End.krylovSubspace
      (globalArnoldiOp K₁ K₂ A).toEuclideanLin (tensor4EuclideanEquiv J₁ J₂ K₁ K₂ B) m) =
      Module.finrank ℝ (tensorKrylovSubspace A B m) := by
  let e := tensor4EuclideanEquiv J₁ J₂ K₁ K₂
  have hmap : (tensorKrylovSubspace A B m).map e.toLinearMap =
      Module.End.krylovSubspace (globalArnoldiOp K₁ K₂ A).toEuclideanLin (e B) m := by
    rw [tensorKrylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span,
      ← Set.image_comp]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_Iio, Function.comp_apply]
    exact ⟨fun ⟨r, hr, hrx⟩ ↦ ⟨r, hr, (pow_toEuclideanLin_globalArnoldiOp A B r).trans
        (by simpa [e] using hrx)⟩,
      fun ⟨r, hr, hrx⟩ ↦ ⟨r, hr, by
        rw [← hrx]
        exact (pow_toEuclideanLin_globalArnoldiOp A B r).symm⟩⟩
  rw [← hmap]
  exact LinearEquiv.finrank_map_eq e (tensorKrylovSubspace A B m)

/-- Under non-breakdown `finrank (tensorKrylovSubspace A B m) = m`, the classic tensor global
Arnoldi basis tensors `𝒱_1, …, 𝒱_m` form a `⋄`-orthonormal basis: `𝒱̃_mᵀ ⋄ 𝒱̃_m = I_m`. -/
theorem globalArnoldiBasis_diamond_self {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hdim : Module.finrank ℝ (tensorKrylovSubspace A B m) = m) :
    diamondProd (globalArnoldiBasis A B m) (globalArnoldiBasis A B m) = 1 := by
  have hdim' : Module.finrank ℝ (Module.End.krylovSubspace
      (globalArnoldiOp K₁ K₂ A).toEuclideanLin (tensor4EuclideanEquiv J₁ J₂ K₁ K₂ B) m) = m :=
    (finrank_tensorKrylovSubspace_eq A B m).trans hdim
  have horth := Matrix.orthonormal_arnoldiVec hdim'
  ext i j
  rw [diamondProd_apply, globalArnoldiBasis, rowBlockSlice_rowBlockSeq, rowBlockSlice_rowBlockSeq]
  have hinv : ∀ r : ℕ, tensor4EuclideanEquiv J₁ J₂ K₁ K₂ (globalArnoldiTensor A B r) =
      Matrix.arnoldiVec (globalArnoldiOp K₁ K₂ A) (tensor4EuclideanEquiv J₁ J₂ K₁ K₂ B) r :=
    fun r ↦ (tensor4EuclideanEquiv J₁ J₂ K₁ K₂).apply_symm_apply _
  rw [← inner_tensor4EuclideanEquiv, hinv i, hinv j, orthonormal_iff_ite.mp horth i j]
  simp [Matrix.one_apply]

/-- Under non-breakdown `finrank (tensorKrylovSubspace A B m) = m`, the first `m` Arnoldi tensors
span `tensorKrylovSubspace A B m`. -/
theorem span_globalArnoldiTensor_eq {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hdim : Module.finrank ℝ (tensorKrylovSubspace A B m) = m) :
    Submodule.span ℝ (Set.range fun r : Fin m ↦ globalArnoldiTensor A B r) =
      tensorKrylovSubspace A B m := by
  let e := tensor4EuclideanEquiv J₁ J₂ K₁ K₂
  have hdim' : Module.finrank ℝ (Module.End.krylovSubspace
      (globalArnoldiOp K₁ K₂ A).toEuclideanLin (e B) m) = m :=
    (finrank_tensorKrylovSubspace_eq A B m).trans hdim
  have hspan := Matrix.span_arnoldiVec_eq_krylovSubspace hdim'
  have hmap : (Submodule.span ℝ (Set.range fun r : Fin m ↦ globalArnoldiTensor A B r)).map
      e.toLinearMap =
      (tensorKrylovSubspace A B m).map e.toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp]
    have hlhs : (e.toLinearMap ∘ fun r : Fin m ↦ globalArnoldiTensor A B r) =
        fun r : Fin m ↦ Matrix.arnoldiVec (globalArnoldiOp K₁ K₂ A) (e B) r := by
      ext r idx; simp [globalArnoldiTensor, e]
    rw [hlhs, hspan, tensorKrylovSubspace_def, Submodule.map_span, ← Set.image_comp,
      Module.End.krylovSubspace_def]
    congr 1; ext x; simp only [Set.mem_image, Set.mem_Iio, Function.comp_apply]
    exact ⟨fun ⟨r, hr, hrx⟩ ↦ ⟨r, hr, (pow_toEuclideanLin_globalArnoldiOp A B r).symm.trans hrx⟩,
      fun ⟨r, hr, hrx⟩ ↦ ⟨r, hr, (pow_toEuclideanLin_globalArnoldiOp A B r).trans hrx⟩⟩
  exact Submodule.map_injective_of_injective e.injective hmap

theorem mul_rowBlockSeq {m J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (A : Tensor4 J₁ J₂ J₁ J₂ R) (V : Fin m → Tensor4 J₁ J₂ K₁ K₂ R) :
    A * rowBlockSeq V = rowBlockSeq (fun r ↦ A * V r) := by
  ext j ⟨k₁, kp⟩
  rw [← finProdFinEquiv.apply_symm_apply kp]
  rcases finProdFinEquiv.symm kp with ⟨r, k₂⟩
  simp [Matrix.mul_apply, rowBlockSeq_apply]

theorem rowBlockSlice_mul_left {m J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (A : Tensor4 J₁ J₂ J₁ J₂ R) (V : Tensor4 J₁ J₂ K₁ (m * K₂) R) (s : Fin m) :
    rowBlockSlice (A * V) s = A * rowBlockSlice V s := by
  conv_lhs => rw [← rowBlockSeq_rowBlockSlice V, mul_rowBlockSeq, rowBlockSlice_rowBlockSeq]

theorem rowBlockSlice_mul_circledast_one {m n J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (V : Tensor4 J₁ J₂ K₁ (m * K₂) R) (P : Matrix (Fin m) (Fin n) R) (b : Fin n) :
    rowBlockSlice (V * circledast P (1 : Tensor4 K₁ K₂ K₁ K₂ R)) b =
      ∑ a : Fin m, P a b • rowBlockSlice V a := by
  conv_lhs => rw [← rowBlockSeq_rowBlockSlice V, rowBlockSeq_mul_circledast_one,
    rowBlockSlice_rowBlockSeq]

theorem rowBlockSlice_add {m J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [Add R]
    (E F : Tensor4 J₁ J₂ K₁ (m * K₂) R) (i : Fin m) :
    rowBlockSlice (E + F) i = rowBlockSlice E i + rowBlockSlice F i := rfl

theorem rowBlockSlice_sum {ι : Type*} (s : Finset ι) {m J₁ J₂ K₁ K₂ : ℕ} {R : Type*}
    [AddCommMonoid R] (f : ι → Tensor4 J₁ J₂ K₁ (m * K₂) R) (i : Fin m) :
    rowBlockSlice (∑ x ∈ s, f x) i = ∑ x ∈ s, rowBlockSlice (f x) i := by
  classical
  induction s using Finset.induction_on with
  | empty => ext j k; simp [rowBlockSlice_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, rowBlockSlice_add]

/-- Tensor global Arnoldi decompositions: after `m` steps,
`𝒜 * 𝒱̃_m = 𝒱̃_{m+1} * (H̄_m ⊛ ℐ_K)` and
`𝒜 * 𝒱̃_m = 𝒱̃_m * (H_m ⊛ ℐ_K) + h_{m+1,m} 𝒱_{m+1} * (e_m^T ⊛ ℐ_K)`. -/
theorem globalArnoldi_decomp {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    A * globalArnoldiBasis A B m =
      globalArnoldiBasis A B (m + 1) *
        circledast (globalArnoldiHBar A B m) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) ∧
    A * globalArnoldiBasis A B m =
      globalArnoldiBasis A B m *
        circledast (globalArnoldiH A B m) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) +
      globalArnoldiSubdiag A B (m - 1) •
        (rowBlockSeq ![globalArnoldiTensor A B m] *
          circledast (Matrix.of fun (_ : Fin 1) (c : Fin m) ↦
            if (c : ℕ) + 1 = m then (1 : ℝ) else 0) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)) := by
  let e := tensor4EuclideanEquiv J₁ J₂ K₁ K₂
  let M := globalArnoldiOp K₁ K₂ A
  have hcol_hbar : ∀ c : Fin m, A * globalArnoldiTensor A B c =
      ∑ s : Fin (m + 1), globalArnoldiH A B (m + 1) s c.castSucc •
        globalArnoldiTensor A B s := by
    intro c
    apply e.injective
    have hmulQ := fun idx ↦
      congr_fun (congr_fun (Matrix.mul_arnoldiQ_eq M (e B) (m + 1)) idx) c.castSucc
    have hne : (c.castSucc : ℕ) + 1 ≠ m + 1 := by simp [Nat.ne_of_lt c.isLt]
    ext ⟨j, k⟩
    have h1 : (e (A * globalArnoldiTensor A B c)) (j, k) =
        (M * Matrix.arnoldiQ M (e B) (m + 1)) (j, k) c.castSucc := by
      have hec : e (A * globalArnoldiTensor A B c) =
          M.toEuclideanLin (Matrix.arnoldiVec M (e B) c) := by
        dsimp only [M, e]
        have hgt : (tensor4EuclideanEquiv J₁ J₂ K₁ K₂) (globalArnoldiTensor A B c) =
            (globalArnoldiOp K₁ K₂ A).arnoldiVec ((tensor4EuclideanEquiv J₁ J₂ K₁ K₂) B) c := by
          simp [globalArnoldiTensor]
        rw [← hgt, toEuclideanLin_globalArnoldiOp]
      rw [hec]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
    have h2 := hmulQ (j, k)
    simp only [Matrix.add_apply, Matrix.of_apply, hne, ↓reduceIte, add_zero] at h2
    rw [h1, h2, Matrix.mul_apply, map_sum]
    have hsum_apply : ∀ (f : Fin (m + 1) →
          EuclideanSpace ℝ ((Fin J₁ × Fin J₂) × (Fin K₁ × Fin K₂)))
        (idx : (Fin J₁ × Fin J₂) × (Fin K₁ × Fin K₂)),
        (∑ s : Fin (m + 1), f s) idx = ∑ s : Fin (m + 1), f s idx := by
      intro f idx
      change (WithLp.linearEquiv 2 ℝ _ (∑ s : Fin (m + 1), f s)) idx = _
      rw [map_sum, Finset.sum_apply]
      rfl
    rw [hsum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.arnoldiQ_apply, map_smul, PiLp.smul_apply, smul_eq_mul, globalArnoldiTensor,
      e.apply_symm_apply]
    exact mul_comm _ _
  have hpart1 : A * globalArnoldiBasis A B m =
      globalArnoldiBasis A B (m + 1) *
        circledast (globalArnoldiHBar A B m) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) := by
    unfold globalArnoldiBasis
    rw [mul_rowBlockSeq, rowBlockSeq_mul_circledast_one]
    congr 1
    ext c j k
    exact congr_fun (congr_fun (hcol_hbar c) j) k
  refine ⟨hpart1, ?_⟩
  rw [hpart1]
  unfold globalArnoldiBasis
  rw [rowBlockSeq_mul_circledast_one, rowBlockSeq_mul_circledast_one,
    rowBlockSeq_mul_circledast_one]
  ext j ⟨k₁, kp⟩
  rw [← finProdFinEquiv.apply_symm_apply kp]
  rcases finProdFinEquiv.symm kp with ⟨c, k₂⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, rowBlockSeq_apply,
    Matrix.sum_apply, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Matrix.of_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [globalArnoldiHBar, Matrix.of_apply, globalArnoldiH, Matrix.arnoldiH_castSucc_castSucc,
    Matrix.arnoldiH_last_castSucc]
  by_cases hc : (c : ℕ) + 1 = m
  · simp [hc, Fin.val_last, globalArnoldiSubdiag]
  · simp [hc, Fin.val_last]

/-- Galerkin Hessenberg identities
`𝒱̃_{m+1}ᵀ ⋄ (𝒜 * 𝒱̃_m) = H̄_m` and `𝒱̃_mᵀ ⋄ (𝒜 * 𝒱̃_m) = H_m` under non-breakdown. -/
theorem globalArnoldi_hessenberg {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hdim : Module.finrank ℝ (tensorKrylovSubspace A B (m + 1)) = m + 1) :
    diamondProd (globalArnoldiBasis A B (m + 1)) (A * globalArnoldiBasis A B m) =
      globalArnoldiHBar A B m ∧
    diamondProd (globalArnoldiBasis A B m) (A * globalArnoldiBasis A B m) =
      globalArnoldiH A B m := by
  have h1 : diamondProd (globalArnoldiBasis A B (m + 1)) (A * globalArnoldiBasis A B m) =
      globalArnoldiHBar A B m := by
    rw [(globalArnoldi_decomp A B m).1, diamondProd_mul_circledast,
      globalArnoldiBasis_diamond_self A B hdim, Matrix.one_mul]
  refine ⟨h1, ?_⟩
  ext r c
  have hr := congr_fun (congr_fun h1 r.castSucc) c
  simp only [diamondProd_apply, globalArnoldiBasis, rowBlockSlice_rowBlockSeq,
    globalArnoldiHBar, Matrix.of_apply, globalArnoldiH, Matrix.arnoldiH_castSucc_castSucc] at hr ⊢
  exact hr

/-- Sharp Galerkin Hessenberg identity `𝒱̃_mᵀ ⋄ (𝒜 * 𝒱̃_m) = H_m` requiring only `m`-step
non-breakdown `finrank (tensorKrylovSubspace A B m) = m`. -/
theorem globalArnoldi_hessenberg_sq {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hdim : Module.finrank ℝ (tensorKrylovSubspace A B m) = m) :
    diamondProd (globalArnoldiBasis A B m) (A * globalArnoldiBasis A B m) =
      globalArnoldiH A B m := by
  rcases m with _ | m
  · exact Subsingleton.elim _ _
  · let e := tensor4EuclideanEquiv J₁ J₂ K₁ K₂
    let M := globalArnoldiOp K₁ K₂ A
    have hdim' : Module.finrank ℝ (Module.End.krylovSubspace M.toEuclideanLin (e B) (m + 1)) =
        m + 1 :=
      (finrank_tensorKrylovSubspace_eq A B (m + 1)).trans hdim
    have hQ := Matrix.conjTranspose_arnoldiQ_mul_mul (A := M) (v := e B) (j := m + 1)
      (Nat.succ_pos m) hdim'
    ext r c
    have hrc := congr_fun (congr_fun hQ r) c
    have hlhs : diamondProd (globalArnoldiBasis A B (m + 1))
        (A * globalArnoldiBasis A B (m + 1)) r c =
        ((Matrix.arnoldiQ M (e B) (m + 1))ᴴ * M * Matrix.arnoldiQ M (e B) (m + 1)) r c := by
      rw [diamondProd_apply, globalArnoldiBasis, mul_rowBlockSeq, rowBlockSlice_rowBlockSeq,
        rowBlockSlice_rowBlockSeq, ← inner_tensor4EuclideanEquiv]
      have h1 : e (globalArnoldiTensor A B r) = Matrix.arnoldiVec M (e B) r := by
        simp [globalArnoldiTensor, e, M]
      have h2 : e (A * globalArnoldiTensor A B c) =
          M.toEuclideanLin (Matrix.arnoldiVec M (e B) c) := by
        rw [← toEuclideanLin_globalArnoldiOp]
        simp [globalArnoldiTensor, e, M]
      rw [h1, h2, Matrix.mul_assoc, Matrix.mul_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp [Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
    exact hlhs.trans hrc

/-- Concrete non-breakdown witness for classic tensor global Arnoldi on a coupled `2 × 1 × 2 × 1`
system with `m = 2`. -/
theorem globalArnoldi_witness :
    ∃ (A : Tensor4 2 1 2 1 ℝ) (B : Tensor4 2 1 1 1 ℝ),
      Module.finrank ℝ (tensorKrylovSubspace A B 2) = 2 ∧
      diamondProd (globalArnoldiBasis A B 2) (globalArnoldiBasis A B 2) = 1 ∧
      diamondProd (globalArnoldiBasis A B 2) (A * globalArnoldiBasis A B 1) =
        globalArnoldiHBar A B 1 := by
  let A₀ : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := ![![0, 1], ![-1, 0]]
  let B₀ : Matrix (Fin (2 * 1)) (Fin (1 * 1)) ℝ := ![![1], ![0]]
  let A : Tensor4 2 1 2 1 ℝ := (psiUnfold4 2 1 2 1 ℝ).symm A₀
  let B : Tensor4 2 1 1 1 ℝ := (psiUnfold4 2 1 1 1 ℝ).symm B₀
  let e := tensor4EuclideanEquiv 2 1 1 1
  have hli_T : LinearIndependent ℝ (fun r : Fin 2 ↦ A ^ (r : ℕ) * B) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hpsi : psiUnfold4 2 1 1 1 ℝ (∑ i : Fin 2, g i • (A ^ (i : ℕ) * B)) = 0 := by
      rw [hg, map_zero]
    rw [Fin.sum_univ_two, map_add, map_smul, map_smul, Fin.val_zero, Fin.val_one, pow_zero,
      pow_one, Matrix.one_mul, psiUnfold4_mul] at hpsi
    have hB : psiUnfold4 2 1 1 1 ℝ B = B₀ := (psiUnfold4 2 1 1 1 ℝ).apply_symm_apply _
    have hA : psiUnfold4 2 1 2 1 ℝ A = A₀ := (psiUnfold4 2 1 2 1 ℝ).apply_symm_apply _
    rw [hB, hA] at hpsi
    have hAB : A₀ * B₀ = ![![0], ![-1]] := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
      fin_cases i <;> fin_cases j <;> norm_num [A₀, B₀]
    rw [hAB] at hpsi
    have h0 : g 0 = 0 := by
      have h := congr_fun (congr_fun hpsi 0) 0
      change g 0 * 1 + g 1 * 0 = 0 at h
      linarith
    have h1 : g 1 = 0 := by
      have h' := congr_fun (congr_fun hpsi 1) 0
      change g 0 * 0 + g 1 * (-1) = 0 at h'
      linarith
    intro i; fin_cases i <;> [exact h0; exact h1]
  have hli : LinearIndependent ℝ (fun r : Fin 2 ↦
      ((globalArnoldiOp 1 1 A).toEuclideanLin ^ (r : ℕ)) (e B)) := by
    have heq : (fun r : Fin 2 ↦ ((globalArnoldiOp 1 1 A).toEuclideanLin ^ (r : ℕ)) (e B)) =
        fun r : Fin 2 ↦ e (A ^ (r : ℕ) * B) := by
      ext r; exact (congr_fun (congr_arg WithLp.ofLp (pow_toEuclideanLin_globalArnoldiOp A B r)) _)
    rw [heq]
    exact hli_T.map' e.toLinearMap e.ker
  have hdim : Module.finrank ℝ (tensorKrylovSubspace A B 2) = 2 := by
    rw [← finrank_tensorKrylovSubspace_eq]
    exact (Matrix.finrank_krylovSubspace_eq_iff_linearIndependent _ _ 2).mpr hli
  exact ⟨A, B, hdim, globalArnoldiBasis_diamond_self A B hdim,
    (globalArnoldi_hessenberg A B hdim).1⟩

end Papers.arxiv_2305_09361
