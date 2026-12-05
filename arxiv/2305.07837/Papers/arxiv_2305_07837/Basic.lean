module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Rui Yan, Ziyan Luo, Hong Yan,
   Gaohang Yu, "Variable T-Product and Zero-Padding Tensor Completion with Applications",
   arXiv:2305.07837, https://arxiv.org/abs/2305.07837. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import PaperLib.LinearAlgebra.TensorProduct.RealTensor
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Foundations for Variable T-Product and Zero-Padding Tensor Completion

Formalization of the foundational definitions, discrete Fourier identities, TCTF formulation,
variable tubal product, and variable T-product from Sections 2.1–2.3 and 3.1 of Qi, Yan, Luo,
Yan, and Yu (`arXiv:2305.07837`), together with counterexamples and sharp repairs for two algebraic
claims in Section 3.1.

## Main declarations

1. **Tensor notations and norms (§2.1)**:
   `tensorInner`, `tensorFrobNorm`, `tensorInfNorm` on `RealTensor d n`; `hadamardProd`;
   `Tensor3`, `RealTensor3`, `ComplexTensor3`, `frontalSlice`, `tubalScalar`, `subTensorSlices`,
   `realTensor3Equiv`, `tensor3Inner`, `tensor3FrobSq`, `tensor3FrobNorm`, `tensor3InfNorm`,
   `tensor3L1Norm`, and `complexTensor3FrobSq`.
2. **Mode-3 DFT process (§2.2)**:
   `dftOmega`, `dftMatrix`, `dftMatrix_conjTranspose_mul_self`, `dftMatrix_mul_conjTranspose`,
   `isUnit_dftMatrix`, `dftMatrix_inv_eq`, `dftAlongMode3`, `idftAlongMode3`,
   `idftAlongMode3_dftAlongMode3`, `tensor3FrobSq_eq_div_dftAlongMode3`, `dftBlockDiagMatrix`,
   and `tubalRank`.
3. **TCTF problem (§2.3)**:
   `projOmega`, `tctfObjective`, `IsTCTFFeasible`, and `isTCTFFeasible_iff_projOmega_sub_eq_zero`.
4. **Variable T-product and algebraic errata (§3.1)**:
   `varVecProd`, `varVecProd_eq_truncated_conv`, `tubalId`, `varVecProd_comm`, `varVecProd_tubalId`,
   `tubalId_varVecProd`, `erratum_varVecProd_not_associative`, `varVecProd_assoc_iff`,
   `tubalNonAssocCommRing`, `tubalCommRing`, `tubalModulus`, `tubalTranspose`, `IsSymmetricTubal`,
   `tubalTranspose_tubalTranspose`, `erratum_tubalTranspose_varVecProd`,
   `tubalTranspose_varVecProd_iff`, `varTProd`, `varTProd_assoc`, and `tProd`.

## Source correspondence

Corresponds to `ex_article.tex`:
- Section 2.1 (lines 92–104): general real tensor inner product, Frobenius and infinity norms,
  Hadamard product, and third-order tensor slices and tubal scalars.
- Section 2.2 (lines 105–138): unnormalized $p \times p$ DFT matrix, inversion, Parseval identity,
  Fourier block-diagonal matrix, and tensor tubal rank.
- Section 2.3 (lines 140–150): projection onto $\Omega$, TCTF objective, and feasibility.
- Section 3.1 (lines 157–232): variable vector product, tubal identity, ring-structure
  characterization, tubal modulus and transpose, transpose-product characterization, and variable
  T-product reducing to classical T-product at $v = p$.

## Formalization Notes

1. **Non-associativity of $\odot_v$ for $p < v < 2p - 1$ (Section 3.1)**:
   The paper states that $(\mathbb{R}^p, +, \odot_v)$ is a commutative ring with unity $\mathbf{e}$
   for all positive integers $v > p$. In fact, associativity fails whenever $p < v < 2p - 1$, as
   witnessed by `erratum_varVecProd_not_associative` at $p = 3, v = 4$. For $0 < p$ and $p \le v$,
   `varVecProd_assoc_iff` shows associativity holds if and only if $v = p$ or $2p - 1 \le v$; in
   general $(\mathbb{R}^p, +, \odot_v)$ is a `NonAssocCommRing` (`tubalNonAssocCommRing`).
2. **Failure of $(\mathbf{a} \odot_v \mathbf{b})^\top = \mathbf{b}^\top \odot_v \mathbf{a}^\top$
   for $p \ge 3$ and $v > p$ (Section 3.1)**:
   The paper claims $(\mathbf{a} \odot_v \mathbf{b})^\top = \mathbf{b}^\top \odot_v \mathbf{a}^\top$
   under the standing assumption $v > p$. This fails for all $p \ge 3$ and $v > p$ (including the
   paper's primary zero-padding choice $v = 2p - 1$), as witnessed by
   `erratum_tubalTranspose_varVecProd` at $p = 3, v > 3$. For $0 < p$ and $p \le v$,
   `tubalTranspose_varVecProd_iff` proves the identity holds for all $\mathbf{a}, \mathbf{b}$ if and
   only if $v = p$ or $p \le 2$.
-/

@[expose] public section

open PaperLib
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2305_07837

/-! ### Section 2.1: Tensor Notations and Norms -/

section TensorNotations

/-- Inner product of two general order-`d` real tensors in `RealTensor d n`. -/
noncomputable def tensorInner {d : ℕ} {n : Fin d → ℕ} (X Y : RealTensor d n) : ℝ := ⟪X, Y⟫_ℝ
/-- Definitional formula for `tensorInner`. -/
theorem tensorInner_def {d : ℕ} {n : Fin d → ℕ} (X Y : RealTensor d n) :
    tensorInner X Y = ⟪X, Y⟫_ℝ := rfl
/-- Coordinate sum formula for the real tensor inner product. -/
theorem tensorInner_eq_sum {d : ℕ} {n : Fin d → ℕ} (X Y : RealTensor d n) :
    tensorInner X Y = ∑ I : (j : Fin d) → Fin (n j), X I * Y I := by
  rw [tensorInner_def, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun I _ ↦ by simp [mul_comm]
/-- Symmetry of the real tensor inner product. -/
theorem tensorInner_comm {d : ℕ} {n : Fin d → ℕ} (X Y : RealTensor d n) :
    tensorInner X Y = tensorInner Y X := real_inner_comm Y X
/-- Nonnegativity of the self inner product `tensorInner X X`. -/
theorem tensorInner_self_nonneg {d : ℕ} {n : Fin d → ℕ} (X : RealTensor d n) :
    0 ≤ tensorInner X X := real_inner_self_nonneg

/-- Frobenius norm of a general order-`d` real tensor in `RealTensor d n`. -/
noncomputable def tensorFrobNorm {d : ℕ} {n : Fin d → ℕ} (X : RealTensor d n) : ℝ := ‖X‖
/-- Definitional formula for `tensorFrobNorm`. -/
theorem tensorFrobNorm_def {d : ℕ} {n : Fin d → ℕ} (X : RealTensor d n) :
    tensorFrobNorm X = ‖X‖ := rfl
/-- Nonnegativity of `tensorFrobNorm`. -/
theorem tensorFrobNorm_nonneg {d : ℕ} {n : Fin d → ℕ} (X : RealTensor d n) :
    0 ≤ tensorFrobNorm X := norm_nonneg X
/-- Square of the tensor Frobenius norm equals `tensorInner X X`. -/
theorem tensorFrobNorm_sq {d : ℕ} {n : Fin d → ℕ} (X : RealTensor d n) :
    tensorFrobNorm X ^ 2 = tensorInner X X := by
  rw [tensorFrobNorm_def, tensorInner_def, real_inner_self_eq_norm_sq]
/-- Frobenius norm equals `Real.sqrt (tensorInner X X)`. -/
theorem tensorFrobNorm_eq_sqrt {d : ℕ} {n : Fin d → ℕ} (X : RealTensor d n) :
    tensorFrobNorm X = Real.sqrt (tensorInner X X) := by
  rw [← tensorFrobNorm_sq X, Real.sqrt_sq (tensorFrobNorm_nonneg X)]

/-- Entrywise infinity norm of a general order-`d` real tensor in `RealTensor d n`. -/
noncomputable def tensorInfNorm {d : ℕ} {n : Fin d → ℕ} (X : RealTensor d n) : ℝ :=
  ((Finset.univ.sup fun I ↦ ‖X I‖₊ : NNReal) : ℝ)
/-- Definitional formula for `tensorInfNorm`. -/
theorem tensorInfNorm_def {d : ℕ} {n : Fin d → ℕ} (X : RealTensor d n) :
    tensorInfNorm X = ((Finset.univ.sup fun I ↦ ‖X I‖₊ : NNReal) : ℝ) := rfl
/-- Nonnegativity of `tensorInfNorm`. -/
theorem tensorInfNorm_nonneg {d : ℕ} {n : Fin d → ℕ} (X : RealTensor d n) :
    0 ≤ tensorInfNorm X := NNReal.coe_nonneg _
/-- Every entry of `X` has absolute value at most `tensorInfNorm X`. -/
theorem abs_apply_le_tensorInfNorm {d : ℕ} {n : Fin d → ℕ} (X : RealTensor d n)
    (I : (j : Fin d) → Fin (n j)) : |X I| ≤ tensorInfNorm X := by
  rw [tensorInfNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun I ↦ ‖X I‖₊) (Finset.mem_univ I))
/-- When all tensor mode dimensions are nonzero, `tensorInfNorm X` equals the nonempty maximum
`Finset.univ.sup' _ fun I ↦ |X I|`. -/
theorem tensorInfNorm_eq_sup' {d : ℕ} {n : Fin d → ℕ} [∀ j, NeZero (n j)]
    (X : RealTensor d n) :
    tensorInfNorm X =
      Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr ⟨fun j ↦ ⟨0, NeZero.pos (n j)⟩⟩)
        fun I ↦ |X I| := by
  have hne : (Finset.univ : Finset ((j : Fin d) → Fin (n j))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨fun j ↦ ⟨0, NeZero.pos (n j)⟩⟩
  have h0 : 0 ≤ Finset.univ.sup' hne fun I ↦ |X I| :=
    le_trans (abs_nonneg _)
      (Finset.le_sup' (fun I ↦ |X I|) (Finset.mem_univ (fun j ↦ ⟨0, NeZero.pos (n j)⟩)))
  refine le_antisymm ?_ (Finset.sup'_le hne _ fun I _ ↦ abs_apply_le_tensorInfNorm X I)
  rw [tensorInfNorm_def]
  have hsup : (Finset.univ.sup fun I ↦ ‖X I‖₊) ≤
      (⟨Finset.univ.sup' hne fun I ↦ |X I|, h0⟩ : NNReal) := by
    refine Finset.sup_le fun I _ ↦ NNReal.coe_le_coe.mp ?_
    rw [coe_nnNorm, Real.norm_eq_abs]
    exact Finset.le_sup' (fun J ↦ |X J|) (Finset.mem_univ I)
  exact NNReal.coe_le_coe.mpr hsup

/-- Componentwise Hadamard product of two identically indexed families. -/
def hadamardProd {ι α : Type*} [Mul α] (a b : ι → α) : ι → α := fun i ↦ a i * b i
/-- Definitional formula for `hadamardProd`. -/
theorem hadamardProd_def {ι α : Type*} [Mul α] (a b : ι → α) :
    hadamardProd a b = fun i ↦ a i * b i := rfl
/-- Pointwise evaluation formula for `hadamardProd`. -/
@[simp, grind =] theorem hadamardProd_apply {ι α : Type*} [Mul α] (a b : ι → α) (i : ι) :
    hadamardProd a b i = a i * b i := rfl
/-- Commutativity of the Hadamard product. -/
theorem hadamardProd_comm {ι α : Type*} [CommMagma α] (a b : ι → α) :
    hadamardProd a b = hadamardProd b a := funext fun i ↦ mul_comm (a i) (b i)
/-- Associativity of the Hadamard product. -/
theorem hadamardProd_assoc {ι α : Type*} [Semigroup α] (a b c : ι → α) :
    hadamardProd (hadamardProd a b) c = hadamardProd a (hadamardProd b c) :=
  funext fun i ↦ mul_assoc (a i) (b i) (c i)
/-- Left zero absorption for `hadamardProd`. -/
@[simp] theorem hadamardProd_zero_left {ι α : Type*} [MulZeroClass α] (b : ι → α) :
    hadamardProd (0 : ι → α) b = 0 := by ext i; simp
/-- Right zero absorption for `hadamardProd`. -/
@[simp] theorem hadamardProd_zero_right {ι α : Type*} [MulZeroClass α] (a : ι → α) :
    hadamardProd a (0 : ι → α) = 0 := by ext i; simp
/-- Left distributivity of `hadamardProd` over addition. -/
theorem hadamardProd_add_left {ι α : Type*} [Distrib α] (a₁ a₂ b : ι → α) :
    hadamardProd (a₁ + a₂) b = hadamardProd a₁ b + hadamardProd a₂ b :=
  funext fun i ↦ add_mul (a₁ i) (a₂ i) (b i)
/-- Right distributivity of `hadamardProd` over addition. -/
theorem hadamardProd_add_right {ι α : Type*} [Distrib α] (a b₁ b₂ : ι → α) :
    hadamardProd a (b₁ + b₂) = hadamardProd a b₁ + hadamardProd a b₂ :=
  funext fun i ↦ mul_add (a i) (b₁ i) (b₂ i)
/-- Left scalar compatibility for `hadamardProd`. -/
theorem hadamardProd_smul_left {ι α S : Type*} [Mul α] [SMul S α] [IsScalarTower S α α]
    (s : S) (a b : ι → α) : hadamardProd (s • a) b = s • hadamardProd a b :=
  funext fun i ↦ smul_mul_assoc s (a i) (b i)
/-- Right scalar compatibility for `hadamardProd`. -/
theorem hadamardProd_smul_right {ι α S : Type*} [Mul α] [SMul S α] [SMulCommClass S α α]
    (s : S) (a b : ι → α) : hadamardProd a (s • b) = s • hadamardProd a b :=
  funext fun i ↦ mul_smul_comm s (a i) (b i)

end TensorNotations

section ThirdOrderTensors

/-- Third-order tensor of shape `m × n × p` with entries in `R`. -/
abbrev Tensor3 (m n p : ℕ) (R : Type*) := Fin m → Fin n → Fin p → R
/-- Third-order real tensor of shape `m × n × p`. -/
abbrev RealTensor3 (m n p : ℕ) := Tensor3 m n p ℝ
/-- Third-order complex tensor of shape `m × n × v`. -/
abbrev ComplexTensor3 (m n v : ℕ) := Tensor3 m n v ℂ

/-- The `k`-th frontal slice `A(:, :, k)` of a third-order tensor `A`. -/
def frontalSlice {m n p : ℕ} {R : Type*} (A : Tensor3 m n p R) (k : Fin p) :
    Matrix (Fin m) (Fin n) R := fun i j ↦ A i j k
/-- Definitional formula for `frontalSlice`. -/
theorem frontalSlice_def {m n p : ℕ} {R : Type*} (A : Tensor3 m n p R) (k : Fin p) :
    frontalSlice A k = Matrix.of fun i j ↦ A i j k := rfl
/-- Pointwise entry evaluation for `frontalSlice`. -/
@[simp, grind =] theorem frontalSlice_apply {m n p : ℕ} {R : Type*} (A : Tensor3 m n p R)
    (k : Fin p) (i : Fin m) (j : Fin n) : frontalSlice A k i j = A i j k := rfl

/-- The `(i, j)` mode-3 fiber (tubal scalar) `A(i, j, :)` of a third-order tensor `A`. -/
def tubalScalar {m n p : ℕ} {R : Type*} (A : Tensor3 m n p R) (i : Fin m) (j : Fin n) :
    Fin p → R := fun k ↦ A i j k
/-- Definitional formula for `tubalScalar`. -/
theorem tubalScalar_def {m n p : ℕ} {R : Type*} (A : Tensor3 m n p R) (i : Fin m) (j : Fin n) :
    tubalScalar A i j = fun k ↦ A i j k := rfl
/-- Pointwise entry evaluation for `tubalScalar`. -/
@[simp, grind =] theorem tubalScalar_apply {m n p : ℕ} {R : Type*} (A : Tensor3 m n p R)
    (i : Fin m) (j : Fin n) (k : Fin p) : tubalScalar A i j k = A i j k := rfl

/-- Subtensor generated by the first `t` frontal slices of `A` (`t ≤ p`). -/
def subTensorSlices {m n p : ℕ} {R : Type*} (t : ℕ) (ht : t ≤ p) (A : Tensor3 m n p R) :
    Tensor3 m n t R := fun i j k ↦ A i j ⟨k.1, Nat.lt_of_lt_of_le k.isLt ht⟩
/-- Definitional formula for `subTensorSlices`. -/
theorem subTensorSlices_def {m n p : ℕ} {R : Type*} (t : ℕ) (ht : t ≤ p) (A : Tensor3 m n p R) :
    subTensorSlices t ht A = fun i j k ↦ A i j ⟨k.1, Nat.lt_of_lt_of_le k.isLt ht⟩ := rfl
/-- Pointwise entry evaluation for `subTensorSlices`. -/
@[simp, grind =] theorem subTensorSlices_apply {m n p : ℕ} {R : Type*} (t : ℕ) (ht : t ≤ p)
    (A : Tensor3 m n p R) (i : Fin m) (j : Fin n) (k : Fin t) :
    subTensorSlices t ht A i j k = A i j ⟨k.1, Nat.lt_of_lt_of_le k.isLt ht⟩ := rfl
/-- Taking all `p` frontal slices recovers the original tensor. -/
@[simp] theorem subTensorSlices_self {m n p : ℕ} {R : Type*} (A : Tensor3 m n p R) :
    subTensorSlices p le_rfl A = A := rfl

/-- Canonical equivalence between `Fin m × Fin n × Fin p` and dependent `Fin 3` multi-indices
for `![m, n, p]`. -/
def tensor3IndexEquiv (m n p : ℕ) :
    (Fin m × Fin n × Fin p) ≃ ((j : Fin 3) → Fin (![m, n, p] j)) where
  toFun idx j := match j with | ⟨0, _⟩ => idx.1 | ⟨1, _⟩ => idx.2.1 | ⟨2, _⟩ => idx.2.2
  invFun I := (I 0, I 1, I 2)
  left_inv _ := rfl
  right_inv I := by funext j; fin_cases j <;> rfl

/-- Canonical linear equivalence identifying `RealTensor3 m n p` with `RealTensor 3 ![m, n, p]`. -/
def realTensor3Equiv (m n p : ℕ) : RealTensor3 m n p ≃ₗ[ℝ] RealTensor 3 ![m, n, p] where
  toFun A := WithLp.toLp 2 fun I ↦ A (I 0) (I 1) (I 2)
  invFun X i j k := X (tensor3IndexEquiv m n p (i, j, k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := by ext i j k; rfl
  right_inv X := by
    ext I
    have h : tensor3IndexEquiv m n p (I 0, I 1, I 2) = I := by funext j; fin_cases j <;> rfl
    change X (tensor3IndexEquiv m n p (I 0, I 1, I 2)) = X I
    rw [h]

/-- Entry evaluation of `realTensor3Equiv`. -/
@[simp, grind =] theorem realTensor3Equiv_apply {m n p : ℕ} (A : RealTensor3 m n p)
    (I : (j : Fin 3) → Fin (![m, n, p] j)) : realTensor3Equiv m n p A I = A (I 0) (I 1) (I 2) := rfl
/-- Entry evaluation of `(realTensor3Equiv m n p).symm`. -/
@[simp, grind =] theorem realTensor3Equiv_symm_apply {m n p : ℕ} (X : RealTensor 3 ![m, n, p])
    (i : Fin m) (j : Fin n) (k : Fin p) :
    (realTensor3Equiv m n p).symm X i j k = X (tensor3IndexEquiv m n p (i, j, k)) := rfl

/-- Entrywise inner product of two real third-order tensors. -/
def tensor3Inner {m n p : ℕ} (A B : RealTensor3 m n p) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p, A i j k * B i j k
/-- Definitional formula for `tensor3Inner`. -/
theorem tensor3Inner_def {m n p : ℕ} (A B : RealTensor3 m n p) :
    tensor3Inner A B = ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p, A i j k * B i j k := rfl
/-- `tensor3Inner` agrees with `tensorInner` via `realTensor3Equiv`. -/
theorem tensor3Inner_eq_tensorInner {m n p : ℕ} (A B : RealTensor3 m n p) :
    tensor3Inner A B = tensorInner (realTensor3Equiv m n p A) (realTensor3Equiv m n p B) := by
  rw [tensor3Inner_def, tensorInner_eq_sum]
  have hprod : (∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p, A i j k * B i j k) =
      ∑ idx : Fin m × Fin n × Fin p, A idx.1 idx.2.1 idx.2.2 * B idx.1 idx.2.1 idx.2.2 := by
    rw [Fintype.sum_prod_type]
    symm
    exact Finset.sum_congr rfl fun i _ ↦ Fintype.sum_prod_type _
  rw [hprod]
  exact Fintype.sum_equiv (tensor3IndexEquiv m n p) _ _ fun idx ↦ by simp [tensor3IndexEquiv]
/-- Symmetry of `tensor3Inner`. -/
theorem tensor3Inner_comm {m n p : ℕ} (A B : RealTensor3 m n p) :
    tensor3Inner A B = tensor3Inner B A := by
  rw [tensor3Inner_eq_tensorInner, tensorInner_comm, ← tensor3Inner_eq_tensorInner]

/-- Squared Frobenius norm of a real third-order tensor. -/
def tensor3FrobSq {m n p : ℕ} (A : RealTensor3 m n p) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p, A i j k ^ 2
/-- Definitional formula for `tensor3FrobSq`. -/
theorem tensor3FrobSq_def {m n p : ℕ} (A : RealTensor3 m n p) :
    tensor3FrobSq A = ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p, A i j k ^ 2 := rfl
/-- `tensor3FrobSq A` equals `tensor3Inner A A`. -/
theorem tensor3FrobSq_eq_tensorInner_self {m n p : ℕ} (A : RealTensor3 m n p) :
    tensor3FrobSq A = tensor3Inner A A := by rw [tensor3FrobSq_def, tensor3Inner_def]; simp_rw [sq]
/-- Nonnegativity of `tensor3FrobSq`. -/
theorem tensor3FrobSq_nonneg {m n p : ℕ} (A : RealTensor3 m n p) : 0 ≤ tensor3FrobSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- `tensor3FrobSq A = 0` if and only if `A = 0`. -/
theorem tensor3FrobSq_eq_zero_iff {m n p : ℕ} (A : RealTensor3 m n p) :
    tensor3FrobSq A = 0 ↔ A = 0 := by
  constructor
  · intro h; ext i j k
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
      h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hj k (Finset.mem_univ k)
    exact sq_eq_zero_iff.mp hk
  · rintro rfl; simp [tensor3FrobSq_def]

/-- Frobenius norm of a real third-order tensor. -/
noncomputable def tensor3FrobNorm {m n p : ℕ} (A : RealTensor3 m n p) : ℝ :=
  Real.sqrt (tensor3FrobSq A)
/-- Definitional formula for `tensor3FrobNorm`. -/
theorem tensor3FrobNorm_def {m n p : ℕ} (A : RealTensor3 m n p) :
    tensor3FrobNorm A = Real.sqrt (tensor3FrobSq A) := rfl
/-- `tensor3FrobNorm` agrees with `tensorFrobNorm` via `realTensor3Equiv`. -/
theorem tensor3FrobNorm_eq_tensorFrobNorm {m n p : ℕ} (A : RealTensor3 m n p) :
    tensor3FrobNorm A = tensorFrobNorm (realTensor3Equiv m n p A) := by
  rw [tensor3FrobNorm_def, tensor3FrobSq_eq_tensorInner_self, tensor3Inner_eq_tensorInner,
    tensorFrobNorm_eq_sqrt]
/-- Nonnegativity of `tensor3FrobNorm`. -/
theorem tensor3FrobNorm_nonneg {m n p : ℕ} (A : RealTensor3 m n p) : 0 ≤ tensor3FrobNorm A :=
  Real.sqrt_nonneg _
/-- Squaring `tensor3FrobNorm A` recovers `tensor3FrobSq A`. -/
theorem tensor3FrobNorm_sq {m n p : ℕ} (A : RealTensor3 m n p) :
    tensor3FrobNorm A ^ 2 = tensor3FrobSq A := Real.sq_sqrt (tensor3FrobSq_nonneg A)
/-- `tensor3FrobNorm A = 0` if and only if `A = 0`. -/
theorem tensor3FrobNorm_eq_zero_iff {m n p : ℕ} (A : RealTensor3 m n p) :
    tensor3FrobNorm A = 0 ↔ A = 0 := by
  rw [tensor3FrobNorm_def, Real.sqrt_eq_zero (tensor3FrobSq_nonneg A), tensor3FrobSq_eq_zero_iff]

/-- Entrywise infinity norm of a real third-order tensor. -/
noncomputable def tensor3InfNorm {m n p : ℕ} (A : RealTensor3 m n p) : ℝ :=
  ((Finset.univ.sup fun idx : Fin m × Fin n × Fin p ↦ ‖A idx.1 idx.2.1 idx.2.2‖₊ : NNReal) : ℝ)
/-- Definitional formula for `tensor3InfNorm`. -/
theorem tensor3InfNorm_def {m n p : ℕ} (A : RealTensor3 m n p) :
    tensor3InfNorm A =
      ((Finset.univ.sup fun idx : Fin m × Fin n × Fin p ↦
        ‖A idx.1 idx.2.1 idx.2.2‖₊ : NNReal) : ℝ) := rfl
/-- `tensor3InfNorm` agrees with `tensorInfNorm` via `realTensor3Equiv`. -/
theorem tensor3InfNorm_eq_tensorInfNorm {m n p : ℕ} (A : RealTensor3 m n p) :
    tensor3InfNorm A = tensorInfNorm (realTensor3Equiv m n p A) := by
  rw [tensor3InfNorm_def, tensorInfNorm_def]
  congr 1
  refine le_antisymm (Finset.sup_le fun idx _ ↦ ?_) (Finset.sup_le fun I _ ↦ ?_)
  · have h : ‖A idx.1 idx.2.1 idx.2.2‖₊ =
        ‖realTensor3Equiv m n p A (tensor3IndexEquiv m n p idx)‖₊ := by simp [tensor3IndexEquiv]
    rw [h]
    exact Finset.le_sup (f := fun I ↦ ‖realTensor3Equiv m n p A I‖₊)
      (Finset.mem_univ (tensor3IndexEquiv m n p idx))
  · rw [realTensor3Equiv_apply]
    exact Finset.le_sup (f := fun idx : Fin m × Fin n × Fin p ↦ ‖A idx.1 idx.2.1 idx.2.2‖₊)
      (Finset.mem_univ (I 0, I 1, I 2))
/-- Nonnegativity of `tensor3InfNorm`. -/
theorem tensor3InfNorm_nonneg {m n p : ℕ} (A : RealTensor3 m n p) : 0 ≤ tensor3InfNorm A :=
  NNReal.coe_nonneg _
/-- Every entry of `A` has absolute value at most `tensor3InfNorm A`. -/
theorem abs_apply_le_tensor3InfNorm {m n p : ℕ} (A : RealTensor3 m n p)
    (i : Fin m) (j : Fin n) (k : Fin p) : |A i j k| ≤ tensor3InfNorm A := by
  rw [tensor3InfNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun idx : Fin m × Fin n × Fin p ↦ ‖A idx.1 idx.2.1 idx.2.2‖₊)
      (Finset.mem_univ (i, j, k)))

/-- Entrywise `ℓ₁` norm of a real third-order tensor. -/
def tensor3L1Norm {m n p : ℕ} (A : RealTensor3 m n p) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p, |A i j k|
/-- Definitional formula for `tensor3L1Norm`. -/
theorem tensor3L1Norm_def {m n p : ℕ} (A : RealTensor3 m n p) :
    tensor3L1Norm A = ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p, |A i j k| := rfl
/-- Nonnegativity of `tensor3L1Norm`. -/
theorem tensor3L1Norm_nonneg {m n p : ℕ} (A : RealTensor3 m n p) : 0 ≤ tensor3L1Norm A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
/-- `tensor3L1Norm A = 0` if and only if `A = 0`. -/
theorem tensor3L1Norm_eq_zero_iff {m n p : ℕ} (A : RealTensor3 m n p) :
    tensor3L1Norm A = 0 ↔ A = 0 := by
  constructor
  · intro h; ext i j k
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp
      h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp hi j (Finset.mem_univ j)
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
      hj k (Finset.mem_univ k)
    exact abs_eq_zero.mp hk
  · rintro rfl; simp [tensor3L1Norm_def]

/-- Squared Frobenius norm of a complex third-order tensor. -/
noncomputable def complexTensor3FrobSq {m n v : ℕ} (A : ComplexTensor3 m n v) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, ∑ l : Fin v, ‖A i j l‖ ^ 2
/-- Definitional formula for `complexTensor3FrobSq`. -/
theorem complexTensor3FrobSq_def {m n v : ℕ} (A : ComplexTensor3 m n v) :
    complexTensor3FrobSq A = ∑ i : Fin m, ∑ j : Fin n, ∑ l : Fin v, ‖A i j l‖ ^ 2 := rfl
/-- Nonnegativity of `complexTensor3FrobSq`. -/
theorem complexTensor3FrobSq_nonneg {m n v : ℕ} (A : ComplexTensor3 m n v) :
    0 ≤ complexTensor3FrobSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Slicewise sum representation of `complexTensor3FrobSq`. -/
theorem complexTensor3FrobSq_eq_sum_frontalSlice {m n v : ℕ} (A : ComplexTensor3 m n v) :
    complexTensor3FrobSq A =
      ∑ l : Fin v, ∑ i : Fin m, ∑ j : Fin n, ‖frontalSlice A l i j‖ ^ 2 := by
  rw [complexTensor3FrobSq_def]
  calc ∑ i : Fin m, ∑ j : Fin n, ∑ l : Fin v, ‖A i j l‖ ^ 2
      = ∑ i : Fin m, ∑ l : Fin v, ∑ j : Fin n, ‖A i j l‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ l : Fin v, ∑ i : Fin m, ∑ j : Fin n, ‖A i j l‖ ^ 2 := Finset.sum_comm

end ThirdOrderTensors

/-! ### Section 2.2: The DFT Process -/

section DFTProcess

private def finEquivZMod (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun i := (i.1 : ZMod p)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv i := Fin.ext (by dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
  right_inv x := ZMod.natCast_zmod_val x

/-- Primitive `p`-th root of unity `exp (-2πi / p)` used in the unnormalized DFT matrix. -/
noncomputable def dftOmega (p : ℕ) : ℂ := Complex.exp (-2 * Real.pi * Complex.I / (p : ℂ))
/-- Definitional formula for `dftOmega`. -/
theorem dftOmega_def (p : ℕ) :
    dftOmega p = Complex.exp (-2 * Real.pi * Complex.I / (p : ℂ)) := rfl
/-- `dftOmega p` has unit modulus. -/
theorem norm_dftOmega (p : ℕ) : ‖dftOmega p‖ = 1 := by
  rw [dftOmega_def,
    show -2 * Real.pi * Complex.I / (p : ℂ) =
      ((-2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
/-- For `0 < p`, `(dftOmega p) ^ p = 1`. -/
theorem dftOmega_pow_self {p : ℕ} (hp : 0 < p) : dftOmega p ^ p = 1 := by
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [dftOmega_def, ← Complex.exp_nat_mul,
    show (p : ℂ) * (-2 * Real.pi * Complex.I / (p : ℂ)) =
      ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hpne]; ring,
    Complex.exp_int_mul_two_pi_mul_I]

/-- Unnormalized `p × p` Discrete Fourier Transform matrix with entries `dftOmega p ^ (i * j)`. -/
noncomputable def dftMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j ↦ dftOmega p ^ (i.1 * j.1)
/-- Definitional formula for `dftMatrix`. -/
theorem dftMatrix_def (p : ℕ) :
    dftMatrix p = Matrix.of fun i j ↦ dftOmega p ^ (i.1 * j.1) := rfl
/-- Entrywise evaluation of `dftMatrix`. -/
@[simp, grind =] theorem dftMatrix_apply (p : ℕ) (i j : Fin p) :
    dftMatrix p i j = dftOmega p ^ (i.1 * j.1) := rfl
/-- Symmetry of `dftMatrix`: `(dftMatrix p)ᵀ = dftMatrix p`. -/
@[simp] theorem dftMatrix_transpose (p : ℕ) : (dftMatrix p)ᵀ = dftMatrix p := by
  ext i j; simp [dftMatrix_apply, mul_comm i.1 j.1]

/-- Entrywise identification of `dftMatrix` with `ZMod.stdAddChar` for nonzero `p`. -/
theorem dftMatrix_apply_eq_stdAddChar {p : ℕ} [NeZero p] (i j : Fin p) :
    dftMatrix p i j = ZMod.stdAddChar (-((i.1 : ZMod p) * (j.1 : ZMod p))) := by
  rw [dftMatrix_apply, dftOmega_def, ← Complex.exp_nat_mul]
  have hcast : (-((i.1 : ZMod p) * (j.1 : ZMod p))) =
      (((-(i.1 * j.1 : ℕ) : ℤ) : ℤ) : ZMod p) := by push_cast; ring
  rw [hcast, ZMod.stdAddChar_coe]; congr 1; push_cast; ring

private lemma star_dftMatrix_apply_eq_stdAddChar {p : ℕ} [NeZero p] (k i : Fin p) :
    star (dftMatrix p k i) = ZMod.stdAddChar ((i.1 : ZMod p) * (k.1 : ZMod p)) := by
  rw [dftMatrix_apply, dftOmega_def, ← Complex.exp_nat_mul, RCLike.star_def, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ ((k.1 * i.1 : ℕ) * (-2 * Real.pi * Complex.I / (p : ℂ))) =
      2 * Real.pi * Complex.I * (((i.1 * k.1 : ℕ) : ℤ) : ℂ) / (p : ℂ) := by
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]
    push_cast; ring
  rw [hconj, ← ZMod.stdAddChar_coe]; push_cast; ring_nf

/-- Orthogonality of the columns of `dftMatrix p`: `(dftMatrix p)ᴴ * dftMatrix p = p • 1`. -/
theorem dftMatrix_conjTranspose_mul_self {p : ℕ} (hp : 0 < p) :
    (dftMatrix p)ᴴ * dftMatrix p = (p : ℂ) • 1 := by
  have hne : NeZero p := ⟨hp.ne'⟩
  ext i j; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm (k : Fin p) :
      (dftMatrix p)ᴴ i k * dftMatrix p k j =
        ZMod.stdAddChar (((i.1 : ZMod p) - (j.1 : ZMod p)) * (k.1 : ZMod p)) := by
    rw [Matrix.conjTranspose_apply, star_dftMatrix_apply_eq_stdAddChar,
      dftMatrix_apply_eq_stdAddChar, ← AddChar.map_add_eq_mul]
    congr 1; ring
  simp_rw [hterm]
  change (∑ k : Fin p, ZMod.stdAddChar (((i.1 : ZMod p) - (j.1 : ZMod p)) * finEquivZMod p k)) = _
  rw [Fintype.sum_equiv (finEquivZMod p) _
    (fun k : ZMod p ↦ ZMod.stdAddChar (((i.1 : ZMod p) - (j.1 : ZMod p)) * k)) fun _ ↦ rfl]
  by_cases hij : i = j
  · subst hij; simp
  · have hdiff : (i.1 : ZMod p) - (j.1 : ZMod p) ≠ 0 := fun h0 ↦
      hij ((finEquivZMod p).injective (sub_eq_zero.mp h0))
    simp only [hij, ↓reduceIte, mul_zero]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hdiff)

/-- Orthogonality of the rows of `dftMatrix p`: `dftMatrix p * (dftMatrix p)ᴴ = p • 1`. -/
theorem dftMatrix_mul_conjTranspose {p : ℕ} (hp : 0 < p) :
    dftMatrix p * (dftMatrix p)ᴴ = (p : ℂ) • 1 := by
  have htranspose : dftMatrix p * (dftMatrix p)ᴴ = ((dftMatrix p)ᴴ * dftMatrix p)ᵀ := by
    ext i j; rw [Matrix.transpose_apply, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
        show dftMatrix p i k = dftMatrix p k i from by simp [mul_comm i.1 k.1],
        show dftMatrix p j k = dftMatrix p k j from by simp [mul_comm j.1 k.1], mul_comm]
  rw [htranspose, dftMatrix_conjTranspose_mul_self hp, Matrix.transpose_smul, Matrix.transpose_one]

/-- Invertibility of `dftMatrix p` for `0 < p`. -/
theorem isUnit_dftMatrix {p : ℕ} (hp : 0 < p) : IsUnit (dftMatrix p) := by
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hL : (((p : ℂ)⁻¹) • (dftMatrix p)ᴴ) * dftMatrix p = 1 := by
    rw [Matrix.smul_mul, dftMatrix_conjTranspose_mul_self hp, smul_smul, inv_mul_cancel₀ hpne,
      one_smul]
  have hR : dftMatrix p * (((p : ℂ)⁻¹) • (dftMatrix p)ᴴ) = 1 := by
    rw [Matrix.mul_smul, dftMatrix_mul_conjTranspose hp, smul_smul, inv_mul_cancel₀ hpne, one_smul]
  exact ⟨⟨dftMatrix p, ((p : ℂ)⁻¹) • (dftMatrix p)ᴴ, hR, hL⟩, rfl⟩

/-- Explicit inverse formula `(dftMatrix p)⁻¹ = p⁻¹ • (dftMatrix p)ᴴ` for `0 < p`. -/
theorem dftMatrix_inv_eq {p : ℕ} (hp : 0 < p) :
    (dftMatrix p)⁻¹ = ((p : ℂ)⁻¹) • (dftMatrix p)ᴴ := by
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  exact Matrix.inv_eq_right_inv <| by
    rw [Matrix.mul_smul, dftMatrix_mul_conjTranspose hp, smul_smul, inv_mul_cancel₀ hpne, one_smul]

/-- Mode-3 Discrete Fourier Transform of a real third-order tensor. -/
noncomputable def dftAlongMode3 {m n p : ℕ} (A : RealTensor3 m n p) : ComplexTensor3 m n p :=
  fun i j ↦ (dftMatrix p) *ᵥ (fun k ↦ (A i j k : ℂ))
/-- Definitional formula for `dftAlongMode3`. -/
theorem dftAlongMode3_def {m n p : ℕ} (A : RealTensor3 m n p) :
    dftAlongMode3 A = fun i j ↦ (dftMatrix p) *ᵥ (fun k ↦ (A i j k : ℂ)) := rfl
/-- Entrywise evaluation of `dftAlongMode3`. -/
@[simp, grind =] theorem dftAlongMode3_apply {m n p : ℕ} (A : RealTensor3 m n p)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    dftAlongMode3 A i j k = ∑ t : Fin p, dftOmega p ^ (k.1 * t.1) * (A i j t : ℂ) := by
  change ((dftMatrix p) *ᵥ (fun t ↦ (A i j t : ℂ))) k = _
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [dftMatrix_apply]

/-- Identification of each mode-3 DFT fiber with `ZMod.dft` from `CyclicPlancherel`. -/
theorem dftAlongMode3_apply_eq_zmodDft {m n p : ℕ} [NeZero p] (A : RealTensor3 m n p)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    dftAlongMode3 A i j k =
      ZMod.dft (fun t : ZMod p ↦ (A i j ⟨t.val, ZMod.val_lt t⟩ : ℂ)) (k.1 : ZMod p) := by
  let f : ZMod p → ℂ := fun t ↦ (A i j ⟨t.val, ZMod.val_lt t⟩ : ℂ)
  change ((dftMatrix p) *ᵥ (fun t ↦ (A i j t : ℂ))) k = ZMod.dft f (k.1 : ZMod p)
  rw [ZMod.dft_apply, Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (finEquivZMod p) _ _ fun t ↦ ?_
  rw [dftMatrix_apply_eq_stdAddChar, mul_comm (k.1 : ZMod p) (t.1 : ZMod p), smul_eq_mul]
  congr 2
  exact congrArg (A i j) ((finEquivZMod p).left_inv t).symm

/-- Additivity of `dftAlongMode3`. -/
theorem dftAlongMode3_add {m n p : ℕ} (A B : RealTensor3 m n p) :
    dftAlongMode3 (A + B) = dftAlongMode3 A + dftAlongMode3 B := by
  ext i j k; simp [dftAlongMode3_apply, mul_add, Finset.sum_add_distrib]
/-- Real scalar homogeneity of `dftAlongMode3`. -/
theorem dftAlongMode3_smul {m n p : ℕ} (c : ℝ) (A : RealTensor3 m n p) :
    dftAlongMode3 (c • A) = (c : ℂ) • dftAlongMode3 A := by
  ext i j k; simp [dftAlongMode3_apply, Finset.mul_sum, mul_left_comm]

/-- Inverse mode-3 Discrete Fourier Transform `(1 / p) * Fᴴ *ᵥ Cbar(i, j, :)`. -/
noncomputable def idftAlongMode3 {m n p : ℕ} (Cbar : ComplexTensor3 m n p) :
    ComplexTensor3 m n p := fun i j ↦ ((p : ℂ)⁻¹) • ((dftMatrix p)ᴴ *ᵥ (Cbar i j))
/-- Definitional formula for `idftAlongMode3`. -/
theorem idftAlongMode3_def {m n p : ℕ} (Cbar : ComplexTensor3 m n p) :
    idftAlongMode3 Cbar = fun i j ↦ ((p : ℂ)⁻¹) • ((dftMatrix p)ᴴ *ᵥ (Cbar i j)) := rfl
/-- Entrywise evaluation of `idftAlongMode3`. -/
@[simp, grind =] theorem idftAlongMode3_apply {m n p : ℕ} (Cbar : ComplexTensor3 m n p)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    idftAlongMode3 Cbar i j k = (p : ℂ)⁻¹ * ((dftMatrix p)ᴴ *ᵥ Cbar i j) k := rfl

/-- Left inverse identity `idftAlongMode3 (dftAlongMode3 A) = A` (embedded into `ℂ`) for `0 < p`. -/
theorem idftAlongMode3_dftAlongMode3 {m n p : ℕ} (hp : 0 < p) (A : RealTensor3 m n p) :
    idftAlongMode3 (dftAlongMode3 A) = fun i j k ↦ (A i j k : ℂ) := by
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  ext i j k
  change (((p : ℂ)⁻¹) • ((dftMatrix p)ᴴ *ᵥ ((dftMatrix p) *ᵥ (fun t ↦ (A i j t : ℂ))))) k = _
  rw [Matrix.mulVec_mulVec, dftMatrix_conjTranspose_mul_self hp, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hpne, one_mul]
/-- Pointwise roundtrip evaluation for `idftAlongMode3 (dftAlongMode3 A)`. -/
theorem idftAlongMode3_dftAlongMode3_apply {m n p : ℕ} (hp : 0 < p)
    (A : RealTensor3 m n p) (i : Fin m) (j : Fin n) (k : Fin p) :
    idftAlongMode3 (dftAlongMode3 A) i j k = (A i j k : ℂ) :=
  congrFun (congrFun (congrFun (idftAlongMode3_dftAlongMode3 hp A) i) j) k

/-- Parseval identity along mode 3: `‖C‖_F^2 = (1 / p) ‖dftAlongMode3 C‖_F^2` for `0 < p`. -/
theorem tensor3FrobSq_eq_div_dftAlongMode3 {m n p : ℕ} (hp : 0 < p) (C : RealTensor3 m n p) :
    tensor3FrobSq C = (1 / (p : ℝ)) * complexTensor3FrobSq (dftAlongMode3 C) := by
  have hne : NeZero p := ⟨hp.ne'⟩
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hfiber (i : Fin m) (j : Fin n) :
      ∑ k : Fin p, ‖dftAlongMode3 C i j k‖ ^ 2 = (p : ℝ) * ∑ k : Fin p, C i j k ^ 2 := by
    let f : ZMod p → ℂ := fun t ↦ (C i j ⟨t.val, ZMod.val_lt t⟩ : ℂ)
    have hparseval := ZMod.sum_norm_dft_sq_eq f
    have hlhs : ∑ k : ZMod p, ‖ZMod.dft f k‖ ^ 2 = ∑ k : Fin p, ‖dftAlongMode3 C i j k‖ ^ 2 :=
      (Fintype.sum_equiv (finEquivZMod p) _ _ fun k ↦ by
        rw [dftAlongMode3_apply_eq_zmodDft]; rfl).symm
    have hrhs : ∑ t : ZMod p, ‖f t‖ ^ 2 = ∑ k : Fin p, C i j k ^ 2 :=
      (Fintype.sum_equiv (finEquivZMod p) _ _ fun k ↦ by
        have hk : (⟨(finEquivZMod p k).val, ZMod.val_lt _⟩ : Fin p) = k :=
          (finEquivZMod p).left_inv k
        dsimp [f, finEquivZMod] at hk ⊢
        rw [hk, Complex.norm_real, Real.norm_eq_abs, sq_abs]).symm
    rw [hlhs, hrhs] at hparseval; exact hparseval
  rw [complexTensor3FrobSq_def, tensor3FrobSq_def]
  simp_rw [hfiber, ← Finset.mul_sum, ← mul_assoc, one_div, inv_mul_cancel₀ hpR, one_mul]

/-- Block-diagonal matrix formed from the frontal slices of `dftAlongMode3 C`. -/
noncomputable def dftBlockDiagMatrix {m n p : ℕ} (C : RealTensor3 m n p) :
    Matrix (Fin p × Fin m) (Fin p × Fin n) ℂ :=
  Matrix.blockDiagRect fun k ↦ frontalSlice (dftAlongMode3 C) k
/-- Definitional formula for `dftBlockDiagMatrix`. -/
theorem dftBlockDiagMatrix_def {m n p : ℕ} (C : RealTensor3 m n p) :
    dftBlockDiagMatrix C = Matrix.blockDiagRect fun k ↦ frontalSlice (dftAlongMode3 C) k := rfl
/-- Entrywise evaluation of `dftBlockDiagMatrix`. -/
@[simp, grind =] theorem dftBlockDiagMatrix_apply {m n p : ℕ} (C : RealTensor3 m n p)
    (k l : Fin p) (i : Fin m) (j : Fin n) :
    dftBlockDiagMatrix C (k, i) (l, j) = if k = l then dftAlongMode3 C i j k else 0 := rfl

/-- Tensor tubal rank `max_k rank((dftAlongMode3 C)(:, :, k))`. -/
noncomputable def tubalRank {m n p : ℕ} (C : RealTensor3 m n p) : ℕ :=
  Finset.univ.sup fun k ↦ (frontalSlice (dftAlongMode3 C) k).rank
/-- Definitional formula for `tubalRank`. -/
theorem tubalRank_def {m n p : ℕ} (C : RealTensor3 m n p) :
    tubalRank C = Finset.univ.sup fun k ↦ (frontalSlice (dftAlongMode3 C) k).rank := rfl
/-- Every Fourier frontal slice rank is bounded above by `tubalRank C`. -/
theorem rank_frontalSlice_le_tubalRank {m n p : ℕ} (C : RealTensor3 m n p) (k : Fin p) :
    (frontalSlice (dftAlongMode3 C) k).rank ≤ tubalRank C := by
  rw [tubalRank_def]
  exact Finset.le_sup (f := fun k ↦ (frontalSlice (dftAlongMode3 C) k).rank) (Finset.mem_univ k)
/-- Upper bound characterization of `tubalRank C ≤ r`. -/
theorem tubalRank_le_iff {m n p : ℕ} (C : RealTensor3 m n p) (r : ℕ) :
    tubalRank C ≤ r ↔ ∀ k : Fin p, (frontalSlice (dftAlongMode3 C) k).rank ≤ r := by
  rw [tubalRank_def, Finset.sup_le_iff]; simp

end DFTProcess

/-! ### Section 2.3: The TCTF Method -/

section TCTFMethod

/-- Projection operator `P_Ω` retaining entries in `Ω` and setting entries outside `Ω` to `0`. -/
noncomputable def projOmega {m n p : ℕ} {R : Type*} [Zero R]
    (Ω : Set (Fin m × Fin n × Fin p)) (A : Tensor3 m n p R) : Tensor3 m n p R := by
  classical exact fun i j k ↦ if (i, j, k) ∈ Ω then A i j k else 0

/-- Entrywise evaluation of `projOmega` using any decidability instance on `(i, j, k) ∈ Ω`. -/
theorem projOmega_apply {m n p : ℕ} {R : Type*} [Zero R]
    (Ω : Set (Fin m × Fin n × Fin p)) (A : Tensor3 m n p R)
    (i : Fin m) (j : Fin n) (k : Fin p) [Decidable ((i, j, k) ∈ Ω)] :
    projOmega Ω A i j k = if (i, j, k) ∈ Ω then A i j k else 0 := by
  rw [projOmega]; split_ifs <;> rfl

/-- Evaluation of `projOmega` on an observed entry `(i, j, k) ∈ Ω`. -/
@[simp] theorem projOmega_apply_of_mem {m n p : ℕ} {R : Type*} [Zero R]
    (Ω : Set (Fin m × Fin n × Fin p)) (A : Tensor3 m n p R)
    {i : Fin m} {j : Fin n} {k : Fin p} (h : (i, j, k) ∈ Ω) :
    projOmega Ω A i j k = A i j k := by
  classical rw [projOmega_apply]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
/-- Evaluation of `projOmega` on an unobserved entry `(i, j, k) ∉ Ω`. -/
@[simp] theorem projOmega_apply_of_notMem {m n p : ℕ} {R : Type*} [Zero R]
    (Ω : Set (Fin m × Fin n × Fin p)) (A : Tensor3 m n p R)
    {i : Fin m} {j : Fin n} {k : Fin p} (h : (i, j, k) ∉ Ω) :
    projOmega Ω A i j k = 0 := by
  classical rw [projOmega_apply]; exact ite_eq_right_iff.mpr fun hm ↦ absurd hm h
/-- Idempotence of `projOmega`. -/
@[simp] theorem projOmega_idempotent {m n p : ℕ} {R : Type*} [Zero R]
    (Ω : Set (Fin m × Fin n × Fin p)) (A : Tensor3 m n p R) :
    projOmega Ω (projOmega Ω A) = projOmega Ω A := by
  classical ext i j k; by_cases h : (i, j, k) ∈ Ω <;> simp [h]
/-- Additivity of `projOmega`. -/
theorem projOmega_add {m n p : ℕ} {R : Type*} [AddZeroClass R]
    (Ω : Set (Fin m × Fin n × Fin p)) (A B : Tensor3 m n p R) :
    projOmega Ω (A + B) = projOmega Ω A + projOmega Ω B := by
  classical ext i j k; by_cases h : (i, j, k) ∈ Ω <;> simp [h]
/-- Subtraction compatibility of `projOmega`. -/
theorem projOmega_sub {m n p : ℕ} {R : Type*} [AddGroup R]
    (Ω : Set (Fin m × Fin n × Fin p)) (A B : Tensor3 m n p R) :
    projOmega Ω (A - B) = projOmega Ω A - projOmega Ω B := by
  classical ext i j k; by_cases h : (i, j, k) ∈ Ω <;> simp [h]
/-- Scalar homogeneity of `projOmega`. -/
theorem projOmega_smul {m n p : ℕ} {R S : Type*} [Zero R] [SMulZeroClass S R]
    (Ω : Set (Fin m × Fin n × Fin p)) (s : S) (A : Tensor3 m n p R) :
    projOmega Ω (s • A) = s • projOmega Ω A := by
  classical ext i j k; by_cases h : (i, j, k) ∈ Ω <;> simp [h]

/-- TCTF objective function `(1 / (2p)) * ∑_k ‖Xhat^(k) Yhat^(k) - Cbar^(k)‖_F^2`. -/
noncomputable def tctfObjective {m n r p : ℕ} (C : RealTensor3 m n p)
    (Xhat : ComplexTensor3 m r p) (Yhat : ComplexTensor3 r n p) : ℝ :=
  (1 / (2 * (p : ℝ))) * ∑ k : Fin p, ∑ i : Fin m, ∑ j : Fin n,
    ‖(frontalSlice Xhat k * frontalSlice Yhat k - frontalSlice (dftAlongMode3 C) k) i j‖ ^ 2
/-- Definitional formula for `tctfObjective`. -/
theorem tctfObjective_def {m n r p : ℕ} (C : RealTensor3 m n p)
    (Xhat : ComplexTensor3 m r p) (Yhat : ComplexTensor3 r n p) :
    tctfObjective C Xhat Yhat = (1 / (2 * (p : ℝ))) * ∑ k : Fin p, ∑ i : Fin m, ∑ j : Fin n,
      ‖(frontalSlice Xhat k * frontalSlice Yhat k -
        frontalSlice (dftAlongMode3 C) k) i j‖ ^ 2 := rfl
/-- Nonnegativity of `tctfObjective`. -/
theorem tctfObjective_nonneg {m n r p : ℕ} (C : RealTensor3 m n p)
    (Xhat : ComplexTensor3 m r p) (Yhat : ComplexTensor3 r n p) :
    0 ≤ tctfObjective C Xhat Yhat := by
  rw [tctfObjective_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- For `0 < p`, `tctfObjective C Xhat Yhat = 0` iff every Fourier slice factors as
`frontalSlice Xhat k * frontalSlice Yhat k = frontalSlice (dftAlongMode3 C) k`. -/
theorem tctfObjective_eq_zero_iff {m n r p : ℕ} (hp : 0 < p) (C : RealTensor3 m n p)
    (Xhat : ComplexTensor3 m r p) (Yhat : ComplexTensor3 r n p) :
    tctfObjective C Xhat Yhat = 0 ↔ ∀ k : Fin p,
      frontalSlice Xhat k * frontalSlice Yhat k = frontalSlice (dftAlongMode3 C) k := by
  have hcoeff : (1 / (2 * (p : ℝ))) ≠ 0 := by positivity
  rw [tctfObjective_def, mul_eq_zero, or_iff_right hcoeff]
  constructor
  · intro hsum k; ext i j
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
      hsum k (Finset.mem_univ k)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hk i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hi j (Finset.mem_univ j)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hj))
  · intro hfac; exact Finset.sum_eq_zero fun k _ ↦ by simp [hfac k]

/-- TCTF feasibility predicate: `C` matches the observed data `G` on `Ω`. -/
def IsTCTFFeasible {m n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G C : RealTensor3 m n p) : Prop := ∀ i j k, (i, j, k) ∈ Ω → C i j k = G i j k
/-- Definitional formula for `IsTCTFFeasible`. -/
theorem isTCTFFeasible_def {m n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G C : RealTensor3 m n p) :
    IsTCTFFeasible Ω G C ↔ ∀ i j k, (i, j, k) ∈ Ω → C i j k = G i j k := Iff.rfl
/-- Unfolding characterization of `IsTCTFFeasible`. -/
@[simp, grind =] theorem isTCTFFeasible_iff {m n p : ℕ} {Ω : Set (Fin m × Fin n × Fin p)}
    {G C : RealTensor3 m n p} :
    IsTCTFFeasible Ω G C ↔ ∀ i j k, (i, j, k) ∈ Ω → C i j k = G i j k := Iff.rfl
/-- Reflexivity of `IsTCTFFeasible`. -/
theorem isTCTFFeasible_self {m n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) : IsTCTFFeasible Ω G G := fun _ _ _ _ ↦ rfl
/-- `IsTCTFFeasible Ω G C` holds if and only if `P_Ω (C - G) = 0`. -/
theorem isTCTFFeasible_iff_projOmega_sub_eq_zero {m n p : ℕ}
    (Ω : Set (Fin m × Fin n × Fin p)) (G C : RealTensor3 m n p) :
    IsTCTFFeasible Ω G C ↔ projOmega Ω (fun i j k ↦ C i j k - G i j k) = 0 := by
  classical
  constructor
  · intro h; ext i j k
    by_cases hmem : (i, j, k) ∈ Ω
    · simp [hmem, h i j k hmem]
    · simp [hmem]
  · intro h i j k hmem
    have hk := congrFun (congrFun (congrFun h i) j) k
    rw [projOmega_apply_of_mem _ _ hmem] at hk; exact sub_eq_zero.mp hk
/-- `IsTCTFFeasible Ω G C` holds if and only if `P_Ω C = P_Ω G`. -/
theorem isTCTFFeasible_iff_projOmega_eq {m n p : ℕ}
    (Ω : Set (Fin m × Fin n × Fin p)) (G C : RealTensor3 m n p) :
    IsTCTFFeasible Ω G C ↔ projOmega Ω C = projOmega Ω G := by
  rw [isTCTFFeasible_iff_projOmega_sub_eq_zero,
    show (fun i j k ↦ C i j k - G i j k) = C - G from rfl, projOmega_sub, sub_eq_zero]

end TCTFMethod

/-! ### Section 3.1: Variable T-Product and Algebraic Errata -/

section VariableVecProduct

/-- Variable product `a ⊙_v b` of two `p`-dimensional vectors with congruence modulus `v`.
Guarded by `0 < v` so `v = 0` yields `0`. -/
def varVecProd (v : ℕ) {R : Type*} [Semiring R] {p : ℕ} (a b : Fin p → R) : Fin p → R :=
  fun k ↦ ∑ i : Fin p, ∑ j : Fin p,
    if 0 < v ∧ (i.1 + j.1) % v = k.1 % v then a i * b j else 0
/-- Definitional formula for `varVecProd`. -/
theorem varVecProd_def (v : ℕ) {R : Type*} [Semiring R] {p : ℕ} (a b : Fin p → R) :
    varVecProd v a b = fun k ↦ ∑ i : Fin p, ∑ j : Fin p,
      if 0 < v ∧ (i.1 + j.1) % v = k.1 % v then a i * b j else 0 := rfl
/-- Pointwise entry evaluation of `varVecProd`. -/
@[simp, grind =] theorem varVecProd_apply (v : ℕ) {R : Type*} [Semiring R] {p : ℕ}
    (a b : Fin p → R) (k : Fin p) :
    varVecProd v a b k = ∑ i : Fin p, ∑ j : Fin p,
      if 0 < v ∧ (i.1 + j.1) % v = k.1 % v then a i * b j else 0 := rfl
/-- Simplified entry formula for `varVecProd` when `0 < v` and `p ≤ v`. -/
theorem varVecProd_apply_of_le {v p : ℕ} (hv : 0 < v) (hpv : p ≤ v) {R : Type*} [Semiring R]
    (a b : Fin p → R) (k : Fin p) :
    varVecProd v a b k = ∑ i : Fin p, ∑ j : Fin p,
      if (i.1 + j.1) % v = k.1 then a i * b j else 0 := by
  rw [varVecProd_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hk : k.1 % v = k.1 := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le k.isLt hpv)
  simp [hv, hk]
/-- When `0 < p` and `2 * p - 1 ≤ v`, `varVecProd v a b` equals the `p`-truncated convolution. -/
theorem varVecProd_apply_of_two_mul_sub_one_le {v p : ℕ} (hp : 0 < p) (hv : 2 * p - 1 ≤ v)
    {R : Type*} [Semiring R] (a b : Fin p → R) (k : Fin p) :
    varVecProd v a b k = ∑ i : Fin p, ∑ j : Fin p,
      if i.1 + j.1 = k.1 then a i * b j else 0 := by
  have hpv : p ≤ v := by omega
  rw [varVecProd_apply_of_le (lt_of_lt_of_le hp hpv) hpv]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega)]
/-- At `v = 2 * p - 1` (for `0 < p`), `varVecProd` is the `p`-truncated convolution. -/
theorem varVecProd_eq_truncated_conv {p : ℕ} (hp : 0 < p) {R : Type*} [Semiring R]
    (a b : Fin p → R) (k : Fin p) :
    varVecProd (2 * p - 1) a b k = ∑ i : Fin p, ∑ j : Fin p,
      if i.1 + j.1 = k.1 then a i * b j else 0 :=
  varVecProd_apply_of_two_mul_sub_one_le hp le_rfl a b k

/-- Left zero absorption for `varVecProd`. -/
@[simp] theorem varVecProd_zero_left (v : ℕ) {R : Type*} [Semiring R] {p : ℕ} (b : Fin p → R) :
    varVecProd v (0 : Fin p → R) b = 0 := by ext k; simp [varVecProd_apply]
/-- Right zero absorption for `varVecProd`. -/
@[simp] theorem varVecProd_zero_right (v : ℕ) {R : Type*} [Semiring R] {p : ℕ} (a : Fin p → R) :
    varVecProd v a (0 : Fin p → R) = 0 := by ext k; simp [varVecProd_apply]
/-- Left additivity of `varVecProd`. -/
theorem varVecProd_add_left (v : ℕ) {R : Type*} [Semiring R] {p : ℕ} (a₁ a₂ b : Fin p → R) :
    varVecProd v (a₁ + a₂) b = varVecProd v a₁ b + varVecProd v a₂ b := by
  ext k; simp only [varVecProd_apply, Pi.add_apply, add_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
/-- Right additivity of `varVecProd`. -/
theorem varVecProd_add_right (v : ℕ) {R : Type*} [Semiring R] {p : ℕ} (a b₁ b₂ : Fin p → R) :
    varVecProd v a (b₁ + b₂) = varVecProd v a b₁ + varVecProd v a b₂ := by
  ext k; simp only [varVecProd_apply, Pi.add_apply, mul_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
/-- Left scalar compatibility of `varVecProd`. -/
theorem varVecProd_smul_left (v : ℕ) {R : Type*} [Semiring R] {p : ℕ} (s : R)
    (a b : Fin p → R) : varVecProd v (s • a) b = s • varVecProd v a b := by
  ext k; simp only [varVecProd_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
/-- Right scalar compatibility of `varVecProd`. -/
theorem varVecProd_smul_right (v : ℕ) {R : Type*} [CommSemiring R] {p : ℕ} (s : R)
    (a b : Fin p → R) : varVecProd v a (s • b) = s • varVecProd v a b := by
  ext k; simp only [varVecProd_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    split_ifs <;> simp [mul_left_comm]

/-- Tubal identity element `e = (1, 0, ..., 0)` in `Fin p → R`. -/
def tubalId (p : ℕ) [NeZero p] {R : Type*} [Zero R] [One R] : Fin p → R :=
  fun k ↦ if k = ⟨0, NeZero.pos p⟩ then 1 else 0
/-- Definitional formula for `tubalId`. -/
theorem tubalId_def (p : ℕ) [NeZero p] {R : Type*} [Zero R] [One R] :
    (tubalId p : Fin p → R) = fun k ↦ if k.1 = 0 then 1 else 0 :=
  funext fun _ ↦ if_congr Fin.ext_iff rfl rfl
/-- Pointwise evaluation of `tubalId`. -/
@[simp, grind =] theorem tubalId_apply (p : ℕ) [NeZero p] {R : Type*} [Zero R] [One R]
    (k : Fin p) : (tubalId p : Fin p → R) k = if k.1 = 0 then 1 else 0 := by rw [tubalId_def]

/-- Commutativity of the variable vector product. -/
theorem varVecProd_comm (v : ℕ) {R : Type*} [CommSemiring R] {p : ℕ} (a b : Fin p → R) :
    varVecProd v a b = varVecProd v b a := by
  ext k; rw [varVecProd_apply, varVecProd_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [add_comm i.1 j.1, mul_comm (a i) (b j)]

/-- Right unit law `a ⊙_v e = a` when `p ≤ v` and `[NeZero p]`. -/
theorem varVecProd_tubalId {v p : ℕ} [NeZero p] (hpv : p ≤ v) {R : Type*} [Semiring R]
    (a : Fin p → R) : varVecProd v a (tubalId p) = a := by
  have hp : 0 < p := NeZero.pos p
  ext k; rw [varVecProd_apply_of_le (lt_of_lt_of_le hp hpv) hpv]
  have hinner (i : Fin p) :
      (∑ j : Fin p, if (i.1 + j.1) % v = k.1 then a i * tubalId p j else 0) =
        if i = k then a i else 0 := by
    rw [Finset.sum_eq_single ⟨0, hp⟩]
    · simp only [tubalId_apply, ↓reduceIte, mul_one, add_zero,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i.isLt hpv)]
      by_cases hik : i = k
      · simp [hik]
      · simp [hik, show i.1 ≠ k.1 from fun h ↦ hik (Fin.ext h)]
    · intro j _ hj; simp [tubalId_apply, show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]; simp

/-- Left unit law `e ⊙_v a = a` when `p ≤ v` and `[NeZero p]`. -/
theorem tubalId_varVecProd {v p : ℕ} [NeZero p] (hpv : p ≤ v) {R : Type*} [Semiring R]
    (a : Fin p → R) : varVecProd v (tubalId p) a = a := by
  have hp : 0 < p := NeZero.pos p
  ext k; rw [varVecProd_apply_of_le (lt_of_lt_of_le hp hpv) hpv, Finset.sum_eq_single ⟨0, hp⟩]
  · simp only [tubalId_apply, ↓reduceIte, one_mul, zero_add]
    rw [Finset.sum_eq_single k]
    · simp [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le k.isLt hpv)]
    · intro j _ hj
      simp [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le j.isLt hpv),
        show j.1 ≠ k.1 from fun h ↦ hj (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ k) h
  · intro i _ hi; simp [tubalId_apply, show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Counterexample witnessing non-associativity of `varVecProd` at `p = 3, v = 4`:
for `a = (0, 1, 0)`, `b = (0, 1, 0)`, `c = (0, 0, 1)`,
`(a ⊙_4 b) ⊙_4 c = (1, 0, 0) ≠ 0 = a ⊙_4 (b ⊙_4 c)`. -/
theorem erratum_varVecProd_not_associative :
    let a : Fin 3 → ℝ := ![0, 1, 0]
    let b : Fin 3 → ℝ := ![0, 1, 0]
    let c : Fin 3 → ℝ := ![0, 0, 1]
    varVecProd 4 (varVecProd 4 a b) c ≠ varVecProd 4 a (varVecProd 4 b c) := by
  intro a b c heq
  have hk := congrFun heq 0
  simp [varVecProd_apply, a, b, c, Fin.sum_univ_three] at hk

private lemma ite_sum_mul_eq {α β R : Type*} [NonUnitalNonAssocSemiring R] [Fintype α] [Fintype β]
    (P : Prop) [Decidable P] (Q : α → β → Prop) [∀ i j, Decidable (Q i j)]
    (f : α → β → R) (c : R) :
    (if P then (∑ i, ∑ j, if Q i j then f i j else 0) * c else 0) =
      ∑ i, ∑ j, if P ∧ Q i j then f i j * c else 0 := by
  split_ifs with h <;> simp [Finset.sum_mul, *]
private lemma ite_mul_sum_eq {α β R : Type*} [NonUnitalNonAssocSemiring R] [Fintype α] [Fintype β]
    (P : Prop) [Decidable P] (Q : α → β → Prop) [∀ j l, Decidable (Q j l)]
    (a : R) (g : α → β → R) :
    (if P then a * (∑ j, ∑ l, if Q j l then g j l else 0) else 0) =
      ∑ j, ∑ l, if P ∧ Q j l then a * g j l else 0 := by
  split_ifs with h <;> simp [Finset.mul_sum, *]
private def assocLeftEquiv (p : ℕ) :
    ((Fin p × Fin p) × (Fin p × Fin p)) ≃ ((Fin p × Fin p × Fin p) × Fin p) :=
  ⟨fun x ↦ ((x.2.1, x.2.2, x.1.2), x.1.1), fun y ↦ ((y.2, y.1.2.2), (y.1.1, y.1.2.1)),
    fun _ ↦ rfl, fun _ ↦ rfl⟩
private def assocRightEquiv (p : ℕ) :
    (Fin p × Fin p × (Fin p × Fin p)) ≃ ((Fin p × Fin p × Fin p) × Fin p) :=
  ⟨fun x ↦ ((x.1, x.2.2.1, x.2.2.2), x.2.1), fun y ↦ (y.1.1, y.2, (y.1.2.1, y.1.2.2)),
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Associativity of `varVecProd` whenever `0 < p` and either `v = p` or `2 * p - 1 ≤ v`. -/
theorem varVecProd_assoc_of_eq_or_two_mul_sub_one_le {v p : ℕ} (hp : 0 < p)
    (hv : v = p ∨ 2 * p - 1 ≤ v) {R : Type*} [Semiring R] (a b c : Fin p → R) :
    varVecProd v (varVecProd v a b) c = varVecProd v a (varVecProd v b c) := by
  have hpv : p ≤ v := by omega
  have hvpos : 0 < v := lt_of_lt_of_le hp hpv
  ext k
  have hexpand_left (P : Fin p → Fin p → Fin p → Prop) [∀ x y z, Decidable (P x y z)]
      (hP : ∀ (u w : Fin p → R) (z : Fin p),
        varVecProd v u w z = ∑ x : Fin p, ∑ y : Fin p, if P x y z then u x * w y else 0) :
      varVecProd v (varVecProd v a b) c k =
        ∑ t : Fin p × Fin p × Fin p, ∑ r : Fin p,
          if P r t.2.2 k ∧ P t.1 t.2.1 r then a t.1 * b t.2.1 * c t.2.2 else 0 := by
    rw [hP (varVecProd v a b) c k]; simp_rw [hP a b, ite_sum_mul_eq]
    have hs1 :
        (∑ r : Fin p, ∑ l : Fin p, ∑ i : Fin p, ∑ j : Fin p,
          if P r l k ∧ P i j r then a i * b j * c l else 0) =
          ∑ x : (Fin p × Fin p) × (Fin p × Fin p),
            if P x.1.1 x.1.2 k ∧ P x.2.1 x.2.2 x.1.1 then a x.2.1 * b x.2.2 * c x.1.2 else 0 := by
      simp_rw [Fintype.sum_prod_type]
    rw [hs1]
    refine (Fintype.sum_equiv (assocLeftEquiv p) _
      (fun y : (Fin p × Fin p × Fin p) × Fin p ↦
        if P y.2 y.1.2.2 k ∧ P y.1.1 y.1.2.1 y.2 then a y.1.1 * b y.1.2.1 * c y.1.2.2 else 0)
      fun _ ↦ rfl).trans ?_
    rw [Fintype.sum_prod_type]
  have hexpand_right (P : Fin p → Fin p → Fin p → Prop) [∀ x y z, Decidable (P x y z)]
      (hP : ∀ (u w : Fin p → R) (z : Fin p),
        varVecProd v u w z = ∑ x : Fin p, ∑ y : Fin p, if P x y z then u x * w y else 0) :
      varVecProd v a (varVecProd v b c) k =
        ∑ t : Fin p × Fin p × Fin p, ∑ s : Fin p,
          if P t.1 s k ∧ P t.2.1 t.2.2 s then a t.1 * (b t.2.1 * c t.2.2) else 0 := by
    rw [hP a (varVecProd v b c) k]; simp_rw [hP b c, ite_mul_sum_eq]
    have hs1 :
        (∑ i : Fin p, ∑ s : Fin p, ∑ j : Fin p, ∑ l : Fin p,
          if P i s k ∧ P j l s then a i * (b j * c l) else 0) =
          ∑ x : Fin p × Fin p × (Fin p × Fin p),
            if P x.1 x.2.1 k ∧ P x.2.2.1 x.2.2.2 x.2.1 then
              a x.1 * (b x.2.2.1 * c x.2.2.2)
            else 0 := by
      simp_rw [Fintype.sum_prod_type]
    rw [hs1]
    refine (Fintype.sum_equiv (assocRightEquiv p) _
      (fun y : (Fin p × Fin p × Fin p) × Fin p ↦
        if P y.1.1 y.2 k ∧ P y.1.2.1 y.1.2.2 y.2 then
          a y.1.1 * (b y.1.2.1 * c y.1.2.2)
        else 0) fun _ ↦ rfl).trans ?_
    rw [Fintype.sum_prod_type]
  rcases hv with rfl | hvle
  · have hP : ∀ (u w : Fin v → R) (z : Fin v),
        varVecProd v u w z = ∑ x : Fin v, ∑ y : Fin v,
          if (x.1 + y.1) % v = z.1 then u x * w y else 0 :=
      fun u w z ↦ varVecProd_apply_of_le hvpos le_rfl u w z
    rw [hexpand_left _ hP, hexpand_right _ hP]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rcases t with ⟨i, j, l⟩
    dsimp only
    rw [Finset.sum_eq_single ⟨(i.1 + j.1) % v, Nat.mod_lt _ hp⟩,
      Finset.sum_eq_single ⟨(j.1 + l.1) % v, Nat.mod_lt _ hp⟩]
    · dsimp only
      have h1 : ((i.1 + j.1) % v + l.1) % v = (i.1 + j.1 + l.1) % v := by simp [Nat.add_mod]
      have h2 : (i.1 + (j.1 + l.1) % v) % v = (i.1 + j.1 + l.1) % v := by
        simp [Nat.add_mod, add_assoc]
      simp only [h1, h2, mul_assoc, and_true]
    · intro s _ hs; simp [show (j.1 + l.1) % v ≠ s.1 from fun h ↦ hs (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr; simp [show (i.1 + j.1) % v ≠ r.1 from fun h ↦ hr (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hP : ∀ (u w : Fin p → R) (z : Fin p),
        varVecProd v u w z = ∑ x : Fin p, ∑ y : Fin p,
          if x.1 + y.1 = z.1 then u x * w y else 0 :=
      fun u w z ↦ varVecProd_apply_of_two_mul_sub_one_le hp hvle u w z
    rw [hexpand_left _ hP, hexpand_right _ hP]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rcases t with ⟨i, j, l⟩
    dsimp only
    by_cases hsum : i.1 + j.1 + l.1 = k.1
    · have hij : i.1 + j.1 < p := by have := k.isLt; omega
      have hjl : j.1 + l.1 < p := by have := k.isLt; omega
      rw [Finset.sum_eq_single ⟨i.1 + j.1, hij⟩, Finset.sum_eq_single ⟨j.1 + l.1, hjl⟩]
      · simp [hsum, show i.1 + (j.1 + l.1) = k.1 by omega, mul_assoc]
      · intro s _ hs; simp [show j.1 + l.1 ≠ s.1 from fun h ↦ hs (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr; simp [show i.1 + j.1 ≠ r.1 from fun h ↦ hr (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hsum,
        Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hsum]

private lemma varVecProd_basis_basis {v p : ℕ} (hv : 0 < v) (hpv : p ≤ v) (x y r : Fin p) :
    varVecProd v (Pi.single x (1 : ℝ)) (Pi.single y (1 : ℝ)) r =
      if (x.1 + y.1) % v = r.1 then 1 else 0 := by
  rw [varVecProd_apply_of_le hv hpv, Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ y) h
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Pi.single_eq_of_ne hi]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Exact associativity characterization for `varVecProd` when `0 < p` and `p ≤ v`:
associativity holds for all `a, b, c : Fin p → ℝ` iff `v = p` or `2 * p - 1 ≤ v`. -/
theorem varVecProd_assoc_iff {v p : ℕ} (hp : 0 < p) (hpv : p ≤ v) :
    (∀ a b c : Fin p → ℝ,
      varVecProd v (varVecProd v a b) c = varVecProd v a (varVecProd v b c)) ↔
      v = p ∨ 2 * p - 1 ≤ v := by
  constructor
  · intro hassoc
    by_contra hnot; push Not at hnot
    have hpv_lt : p < v := lt_of_le_of_ne hpv (Ne.symm hnot.1)
    have hv_lt : v < 2 * p - 1 := hnot.2
    have hp3 : 3 ≤ p := by omega
    have hvpos : 0 < v := lt_trans hp hpv_lt
    let i₀ : Fin p := ⟨v - p, by omega⟩
    let j₀ : Fin p := ⟨1, by omega⟩
    let l₀ : Fin p := ⟨p - 1, by omega⟩
    let a : Fin p → ℝ := Pi.single i₀ 1
    let b : Fin p → ℝ := Pi.single j₀ 1
    let c : Fin p → ℝ := Pi.single l₀ 1
    have hbc : varVecProd v b c = 0 := by
      ext s; rw [varVecProd_basis_basis hvpos hpv j₀ l₀ s, Pi.zero_apply]
      have hjl : (j₀.1 + l₀.1) % v = p := by
        dsimp [j₀, l₀]; rw [show 1 + (p - 1) = p by omega]; exact Nat.mod_eq_of_lt hpv_lt
      simp [hjl, (s.isLt).ne.symm]
    have hab : varVecProd v a b = Pi.single ⟨v - p + 1, by omega⟩ 1 := by
      ext r; rw [varVecProd_basis_basis hvpos hpv i₀ j₀ r]
      have hij : (i₀.1 + j₀.1) % v = v - p + 1 := Nat.mod_eq_of_lt (by dsimp [i₀, j₀]; omega)
      rw [hij]
      by_cases hr : r = ⟨v - p + 1, by omega⟩
      · subst hr; simp
      · simp [hr, show v - p + 1 ≠ r.1 from fun h ↦ hr (Fin.ext h.symm)]
    have hlhs : varVecProd v (varVecProd v a b) c ⟨0, hp⟩ = 1 := by
      rw [hab, varVecProd_basis_basis hvpos hpv ⟨v - p + 1, by omega⟩ l₀ ⟨0, hp⟩]
      have hsum : ((v - p + 1) + l₀.1) % v = 0 := by
        dsimp [l₀]; rw [show v - p + 1 + (p - 1) = v by omega, Nat.mod_self]
      simp [hsum]
    have hrhs : varVecProd v a (varVecProd v b c) ⟨0, hp⟩ = 0 := by
      rw [hbc, varVecProd_zero_right]; rfl
    have heq := congrFun (hassoc a b c) ⟨0, hp⟩
    rw [hlhs, hrhs] at heq; norm_num at heq
  · intro hv a b c; exact varVecProd_assoc_of_eq_or_two_mul_sub_one_le hp hv a b c

/-- Type synonym for `Fin p → R` carrying the variable tubal product `varVecProd v`
rather than pointwise Hadamard multiplication. -/
@[ext] structure TubalRing (p _v : ℕ) (R : Type*) where
  /-- Underlying `p`-dimensional vector. -/
  val : Fin p → R
/-- Equivalence identifying `TubalRing p v R` with `Fin p → R`. -/
def tubalRingEquiv (p v : ℕ) (R : Type*) : TubalRing p v R ≃ (Fin p → R) :=
  ⟨TubalRing.val, TubalRing.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance (p _v : ℕ) (R : Type*) [Zero R] : Zero (TubalRing p _v R) := ⟨⟨0⟩⟩
instance (p _v : ℕ) (R : Type*) [Add R] : Add (TubalRing p _v R) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
instance (p _v : ℕ) (R : Type*) [Neg R] : Neg (TubalRing p _v R) := ⟨fun a ↦ ⟨-a.val⟩⟩
instance (p _v : ℕ) (R : Type*) [Sub R] : Sub (TubalRing p _v R) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
instance (p _v : ℕ) (R : Type*) [SMul R R] : SMul R (TubalRing p _v R) :=
  ⟨fun r a ↦ ⟨fun k ↦ r • a.val k⟩⟩
instance (p _v : ℕ) (R : Type*) [AddCommMonoid R] : AddCommMonoid (TubalRing p _v R) where
  add_assoc a b c := by ext k; exact add_assoc _ _ _
  zero_add a := by ext k; exact zero_add _
  add_zero a := by ext k; exact add_zero _
  nsmul := nsmulRec
  add_comm a b := by ext k; exact add_comm _ _
instance (p _v : ℕ) (R : Type*) [AddCommGroup R] : AddCommGroup (TubalRing p _v R) where
  zsmul := zsmulRec
  neg_add_cancel a := by ext k; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext k; exact sub_eq_add_neg _ _
instance (p _v : ℕ) (R : Type*) [CommSemiring R] : Module R (TubalRing p _v R) where
  one_smul a := by ext k; exact one_smul R (a.val k)
  mul_smul r s a := by ext k; exact mul_smul r s (a.val k)
  smul_zero r := by ext k; exact smul_zero r
  smul_add r a b := by ext k; exact smul_add r (a.val k) (b.val k)
  add_smul r s a := by ext k; exact add_smul r s (a.val k)
  zero_smul a := by ext k; exact zero_smul R (a.val k)
instance (p _v : ℕ) [NeZero p] (R : Type*) [Zero R] [One R] : One (TubalRing p _v R) :=
  ⟨⟨tubalId p⟩⟩
instance (p v : ℕ) (R : Type*) [Semiring R] : Mul (TubalRing p v R) :=
  ⟨fun a b ↦ ⟨varVecProd v a.val b.val⟩⟩
instance (p _v : ℕ) [NeZero p] (R : Type*) [Semiring R] : NatCast (TubalRing p _v R) :=
  ⟨fun n ↦ ⟨(n : R) • (tubalId p : Fin p → R)⟩⟩
instance (p _v : ℕ) [NeZero p] (R : Type*) [Ring R] : IntCast (TubalRing p _v R) :=
  ⟨fun z ↦ ⟨(z : R) • (tubalId p : Fin p → R)⟩⟩

/-- Non-associative commutative unital ring structure `(TubalRing p v R, +, varVecProd v)`
for any nonzero `p ≤ v` over a commutative ring `R`. -/
@[instance_reducible]
def tubalNonAssocCommRing (p v : ℕ) [NeZero p] (hpv : p ≤ v) {R : Type*} [CommRing R] :
    NonAssocCommRing (TubalRing p v R) where
  mul_comm a b := TubalRing.ext (varVecProd_comm v a.val b.val)
  left_distrib a b c := TubalRing.ext (varVecProd_add_right v a.val b.val c.val)
  right_distrib a b c := TubalRing.ext (varVecProd_add_left v a.val b.val c.val)
  zero_mul a := TubalRing.ext (varVecProd_zero_left v a.val)
  mul_zero a := TubalRing.ext (varVecProd_zero_right v a.val)
  one_mul a := TubalRing.ext (tubalId_varVecProd hpv a.val)
  mul_one a := TubalRing.ext (varVecProd_tubalId hpv a.val)
  natCast_zero := by ext k; change ((0 : ℕ) : R) • (tubalId p : Fin p → R) k = 0; simp
  natCast_succ n := by
    ext k
    change ((n + 1 : ℕ) : R) • (tubalId p : Fin p → R) k =
      (n : R) • (tubalId p : Fin p → R) k + (tubalId p : Fin p → R) k
    simp; split_ifs <;> ring
  intCast_ofNat n := by
    ext k; change ((n : ℤ) : R) • (tubalId p : Fin p → R) k = (n : R) • (tubalId p : Fin p → R) k
    simp
  intCast_negSucc n := by
    ext k
    change (Int.negSucc n : R) • (tubalId p : Fin p → R) k =
      -(((n + 1 : ℕ) : R) • (tubalId p : Fin p → R) k)
    simp [Int.cast_negSucc]; split_ifs <;> ring

/-- Associative commutative unital ring structure `(TubalRing p v R, +, varVecProd v)` when
`v = p` or `2 * p - 1 ≤ v` (`[NeZero p]`, `p ≤ v`). -/
@[instance_reducible]
def tubalCommRing (p v : ℕ) [NeZero p] (hpv : p ≤ v) (hv : v = p ∨ 2 * p - 1 ≤ v)
    {R : Type*} [CommRing R] : CommRing (TubalRing p v R) where
  mul_comm a b := TubalRing.ext (varVecProd_comm v a.val b.val)
  left_distrib a b c := TubalRing.ext (varVecProd_add_right v a.val b.val c.val)
  right_distrib a b c := TubalRing.ext (varVecProd_add_left v a.val b.val c.val)
  zero_mul a := TubalRing.ext (varVecProd_zero_left v a.val)
  mul_zero a := TubalRing.ext (varVecProd_zero_right v a.val)
  one_mul a := TubalRing.ext (tubalId_varVecProd hpv a.val)
  mul_one a := TubalRing.ext (varVecProd_tubalId hpv a.val)
  mul_assoc a b c := TubalRing.ext (varVecProd_assoc_of_eq_or_two_mul_sub_one_le (NeZero.pos p) hv
    a.val b.val c.val)
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  natCast_zero := (tubalNonAssocCommRing p v hpv).natCast_zero
  natCast_succ := (tubalNonAssocCommRing p v hpv).natCast_succ
  intCast_ofNat := (tubalNonAssocCommRing p v hpv).intCast_ofNat
  intCast_negSucc := (tubalNonAssocCommRing p v hpv).intCast_negSucc

/-- Euclidean modulus `sqrt (∑_k a_k^2)` of a real tubal scalar. -/
noncomputable def tubalModulus {p : ℕ} (a : Fin p → ℝ) : ℝ :=
  Real.sqrt (∑ k : Fin p, a k ^ 2)
/-- Definitional formula for `tubalModulus`. -/
theorem tubalModulus_def {p : ℕ} (a : Fin p → ℝ) :
    tubalModulus a = Real.sqrt (∑ k : Fin p, a k ^ 2) := rfl
/-- Nonnegativity of `tubalModulus`. -/
theorem tubalModulus_nonneg {p : ℕ} (a : Fin p → ℝ) : 0 ≤ tubalModulus a := Real.sqrt_nonneg _
/-- Square of `tubalModulus a` equals `∑ k, a k ^ 2`. -/
theorem tubalModulus_sq {p : ℕ} (a : Fin p → ℝ) :
    tubalModulus a ^ 2 = ∑ k : Fin p, a k ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- `tubalModulus a = 0` if and only if `a = 0`. -/
theorem tubalModulus_eq_zero_iff {p : ℕ} (a : Fin p → ℝ) : tubalModulus a = 0 ↔ a = 0 := by
  rw [tubalModulus_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ funext fun k ↦ sq_eq_zero_iff.mp (h k (Finset.mem_univ k)),
    fun h k _ ↦ by subst h; simp⟩

/-- Tubal scalar transpose sending index `0` to `0` and `k ≠ 0` to `p - k`. -/
def tubalTranspose {p : ℕ} {R : Type*} (a : Fin p → R) : Fin p → R :=
  fun k ↦ if _ : k.1 = 0 then a ⟨0, Nat.zero_lt_of_lt k.isLt⟩ else a ⟨p - k.1, by omega⟩
/-- Definitional formula for `tubalTranspose`. -/
theorem tubalTranspose_def {p : ℕ} {R : Type*} (a : Fin p → R) :
    tubalTranspose a =
      fun k ↦ if _ : k.1 = 0 then a ⟨0, Nat.zero_lt_of_lt k.isLt⟩ else a ⟨p - k.1, by omega⟩ := rfl
/-- Zero-index evaluation of `tubalTranspose`. -/
@[simp] theorem tubalTranspose_zero {p : ℕ} {R : Type*} (hp : 0 < p) (a : Fin p → R) :
    tubalTranspose a ⟨0, hp⟩ = a ⟨0, hp⟩ := by simp [tubalTranspose_def]
/-- Nonzero-index evaluation of `tubalTranspose`. -/
theorem tubalTranspose_apply_ne_zero {p : ℕ} {R : Type*} (a : Fin p → R)
    {k : Fin p} (hk : k.1 ≠ 0) : tubalTranspose a k = a ⟨p - k.1, by omega⟩ := by
  simp [tubalTranspose_def, hk]
/-- Involution property `(aᵀ)ᵀ = a` of the tubal scalar transpose for all `p`. -/
@[simp] theorem tubalTranspose_tubalTranspose {p : ℕ} {R : Type*} (a : Fin p → R) :
    tubalTranspose (tubalTranspose a) = a := by
  ext k
  by_cases hk : k.1 = 0
  · have hk0 : k = ⟨0, Nat.zero_lt_of_lt k.isLt⟩ := Fin.ext hk
    rw [hk0, tubalTranspose_zero, tubalTranspose_zero]
  · have hsub_ne : (⟨p - k.1, by omega⟩ : Fin p).1 ≠ 0 := by dsimp; have := k.isLt; omega
    rw [tubalTranspose_apply_ne_zero _ hk, tubalTranspose_apply_ne_zero _ hsub_ne]
    exact congrArg a (Fin.ext (by dsimp; have := k.isLt; omega))

private def tubalRev (p : ℕ) (k : Fin p) : Fin p :=
  if _ : k.1 = 0 then ⟨0, Nat.zero_lt_of_lt k.isLt⟩ else ⟨p - k.1, by omega⟩

private lemma tubalRev_zero {p : ℕ} (hp : 0 < p) : tubalRev p ⟨0, hp⟩ = ⟨0, hp⟩ := by
  simp [tubalRev]

private lemma tubalRev_ne_zero {p : ℕ} {k : Fin p} (hk : k.1 ≠ 0) :
    tubalRev p k = ⟨p - k.1, by omega⟩ := by simp [tubalRev, hk]

private lemma tubalRev_involutive {p : ℕ} (k : Fin p) : tubalRev p (tubalRev p k) = k := by
  by_cases hk : k.1 = 0
  · have hk0 : k = ⟨0, Nat.zero_lt_of_lt k.isLt⟩ := Fin.ext hk
    rw [hk0, tubalRev_zero, tubalRev_zero]
  · have hne : (⟨p - k.1, by omega⟩ : Fin p).1 ≠ 0 := by dsimp; have := k.isLt; omega
    rw [tubalRev_ne_zero hk, tubalRev_ne_zero hne]
    exact Fin.ext (by dsimp; have := k.isLt; omega)

private def tubalRevEquiv (p : ℕ) : Fin p ≃ Fin p :=
  ⟨tubalRev p, tubalRev p, tubalRev_involutive, tubalRev_involutive⟩
private lemma tubalTranspose_eq_apply_tubalRev {p : ℕ} {R : Type*} (a : Fin p → R) (k : Fin p) :
    tubalTranspose a k = a (tubalRev p k) := by
  by_cases hk : k.1 = 0
  · have hk0 : k = ⟨0, Nat.zero_lt_of_lt k.isLt⟩ := Fin.ext hk
    rw [hk0, tubalTranspose_zero, tubalRev_zero]
  · rw [tubalTranspose_apply_ne_zero _ hk, tubalRev_ne_zero hk]

/-- Preservation of Euclidean modulus under `tubalTranspose`. -/
theorem tubalModulus_tubalTranspose {p : ℕ} (a : Fin p → ℝ) :
    tubalModulus (tubalTranspose a) = tubalModulus a := by
  rw [tubalModulus_def, tubalModulus_def]; congr 1
  exact Fintype.sum_equiv (tubalRevEquiv p) _ _ fun k ↦ by
    rw [tubalTranspose_eq_apply_tubalRev]; rfl

/-- Symmetry predicate for real tubal scalars: `aᵀ = a`. -/
def IsSymmetricTubal {p : ℕ} (a : Fin p → ℝ) : Prop := tubalTranspose a = a
/-- Definitional formula for `IsSymmetricTubal`. -/
theorem isSymmetricTubal_def {p : ℕ} (a : Fin p → ℝ) :
    IsSymmetricTubal a ↔ tubalTranspose a = a := Iff.rfl
/-- Unfolding characterization of `IsSymmetricTubal`. -/
@[simp, grind =] theorem isSymmetricTubal_iff {p : ℕ} {a : Fin p → ℝ} :
    IsSymmetricTubal a ↔ tubalTranspose a = a := Iff.rfl

/-- Counterexample showing that `(a ⊙_v b)ᵀ = bᵀ ⊙_v aᵀ` fails at `p = 3` for every `v > 3`
(including `v = 4` and the recommended zero-padding value `v = 2p - 1 = 5`). -/
theorem erratum_tubalTranspose_varVecProd {v : ℕ} (hv : 3 < v) :
    let a : Fin 3 → ℝ := ![0, 1, 0]
    let b : Fin 3 → ℝ := ![0, 1, 0]
    tubalTranspose (varVecProd v a b) ≠ varVecProd v (tubalTranspose b) (tubalTranspose a) := by
  intro a b heq
  have h1 := congrFun heq 1
  have hlhs : tubalTranspose (varVecProd v a b) 1 = 1 := by
    rw [tubalTranspose_apply_ne_zero _ (by decide : (1 : Fin 3).1 ≠ 0)]
    change varVecProd v a b 2 = 1
    rw [varVecProd_apply_of_le (by omega) (by omega)]
    simp [a, b, Fin.sum_univ_three, Nat.mod_eq_of_lt (by omega : 2 < v)]
  have hta : tubalTranspose a = ![0, 0, 1] := by
    ext k; fin_cases k <;> simp [a, tubalTranspose_def]
  have hrhs : varVecProd v (tubalTranspose b) (tubalTranspose a) 1 = 0 := by
    change varVecProd v (tubalTranspose a) (tubalTranspose a) 1 = 0
    rw [hta, varVecProd_apply_of_le (by omega) (by omega)]
    have h4v : 4 % v ≠ 1 := by
      rcases eq_or_lt_of_le (show 4 ≤ v by omega) with rfl | h4lt
      · decide
      · rw [Nat.mod_eq_of_lt h4lt]; omega
    simp [Fin.sum_univ_three, h4v]
  rw [hlhs, hrhs] at h1; norm_num at h1
/-- Concrete counterexample for `(a ⊙_v b)ᵀ = bᵀ ⊙_v aᵀ` at `p = 3, v = 4`. -/
theorem erratum_tubalTranspose_varVecProd_four :
    let a : Fin 3 → ℝ := ![0, 1, 0]
    let b : Fin 3 → ℝ := ![0, 1, 0]
    tubalTranspose (varVecProd 4 a b) ≠ varVecProd 4 (tubalTranspose b) (tubalTranspose a) :=
  erratum_tubalTranspose_varVecProd (by omega)
/-- Concrete counterexample for `(a ⊙_v b)ᵀ = bᵀ ⊙_v aᵀ` at `p = 3, v = 5` (`v = 2p - 1`). -/
theorem erratum_tubalTranspose_varVecProd_five :
    let a : Fin 3 → ℝ := ![0, 1, 0]
    let b : Fin 3 → ℝ := ![0, 1, 0]
    tubalTranspose (varVecProd 5 a b) ≠ varVecProd 5 (tubalTranspose b) (tubalTranspose a) :=
  erratum_tubalTranspose_varVecProd (by omega)

/-- Repaired transpose-product law: `(a ⊙_v b)ᵀ = bᵀ ⊙_v aᵀ` holds whenever `0 < p`, `p ≤ v`,
and either `v = p` or `p ≤ 2`. -/
theorem tubalTranspose_varVecProd_of_eq_or_le_two {v p : ℕ} (hp : 0 < p) (hpv : p ≤ v)
    (hv : v = p ∨ p ≤ 2) (a b : Fin p → ℝ) :
    tubalTranspose (varVecProd v a b) = varVecProd v (tubalTranspose b) (tubalTranspose a) := by
  rcases hv with rfl | hp2
  · have hne : NeZero v := ⟨hp.ne'⟩
    ext k
    have hrev_zmod (x : Fin v) : ((tubalRev v x).1 : ZMod v) = -(x.1 : ZMod v) := by
      by_cases hx : x.1 = 0
      · have hx0 : x = ⟨0, hp⟩ := Fin.ext hx
        rw [hx0, tubalRev_zero hp]; simp
      · rw [tubalRev_ne_zero hx, Nat.cast_sub x.isLt.le, ZMod.natCast_self, zero_sub]
    have hrev_trans (f : Fin v → ℝ) (x : Fin v) : tubalTranspose f x = f (tubalRev v x) :=
      tubalTranspose_eq_apply_tubalRev f x
    rw [hrev_trans, varVecProd_apply_of_le hp le_rfl, varVecProd_apply_of_le hp le_rfl,
      Finset.sum_comm]
    refine Fintype.sum_equiv (tubalRevEquiv v) _ _ fun j ↦ ?_
    refine Fintype.sum_equiv (tubalRevEquiv v) _ _ fun i ↦ ?_
    change (if (i.1 + j.1) % v = (tubalRev v k).1 then a i * b j else 0) =
      if ((tubalRev v j).1 + (tubalRev v i).1) % v = k.1 then
        tubalTranspose b (tubalRev v j) * tubalTranspose a (tubalRev v i)
      else 0
    rw [hrev_trans b _, hrev_trans a _, tubalRev_involutive, tubalRev_involutive]
    have hcond :
        ((i.1 + j.1) % v = (tubalRev v k).1) ↔
          (((tubalRev v j).1 + (tubalRev v i).1) % v = k.1) := by
      have hi_lt : (i.1 + j.1) % v < v := Nat.mod_lt _ hp
      have hji_lt : ((tubalRev v j).1 + (tubalRev v i).1) % v < v := Nat.mod_lt _ hp
      rw [← Fin.ext_iff (a := ⟨(i.1 + j.1) % v, hi_lt⟩) (b := tubalRev v k),
        ← Fin.ext_iff (a := ⟨((tubalRev v j).1 + (tubalRev v i).1) % v, hji_lt⟩) (b := k)]
      rw [← (finEquivZMod v).injective.eq_iff, ← (finEquivZMod v).injective.eq_iff]
      simp only [finEquivZMod, Equiv.coe_fn_mk, ZMod.natCast_mod, Nat.cast_add, hrev_zmod]
      constructor <;> intro h <;> linear_combination -h
    by_cases hc : (i.1 + j.1) % v = (tubalRev v k).1
    · simp only [hc, ↓reduceIte, hcond.mp hc, mul_comm (a i) (b j)]
    · simp only [hc, ↓reduceIte, mt hcond.mpr hc]
  · have htr (f : Fin p → ℝ) : tubalTranspose f = f := by
      ext k
      by_cases hk : k.1 = 0
      · have hk0 : k = ⟨0, hp⟩ := Fin.ext hk; rw [hk0, tubalTranspose_zero]
      · rw [tubalTranspose_apply_ne_zero f hk]
        exact congrArg f (Fin.ext (by dsimp; have := k.isLt; omega))
    rw [htr, htr, htr, varVecProd_comm]

/-- Exact characterization of the transpose-product law for `0 < p` and `p ≤ v`:
`(a ⊙_v b)ᵀ = bᵀ ⊙_v aᵀ` holds for all `a, b : Fin p → ℝ` iff `v = p` or `p ≤ 2`. -/
theorem tubalTranspose_varVecProd_iff {v p : ℕ} (hp : 0 < p) (hpv : p ≤ v) :
    (∀ a b : Fin p → ℝ,
      tubalTranspose (varVecProd v a b) = varVecProd v (tubalTranspose b) (tubalTranspose a)) ↔
      v = p ∨ p ≤ 2 := by
  constructor
  · intro hlaw
    by_contra hnot; push Not at hnot
    have hpv_lt : p < v := lt_of_le_of_ne hpv (Ne.symm hnot.1)
    have hp3 : 3 ≤ p := by omega
    have hvpos : 0 < v := lt_trans hp hpv_lt
    let e1 : Fin p → ℝ := Pi.single ⟨1, by omega⟩ 1
    let ep1 : Fin p → ℝ := Pi.single ⟨p - 1, by omega⟩ 1
    have hlhs : tubalTranspose (varVecProd v e1 e1) ⟨p - 2, by omega⟩ = 1 := by
      rw [tubalTranspose_apply_ne_zero _ (by dsimp; omega)]
      have hidx : (⟨p - (p - 2), by omega⟩ : Fin p) = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, varVecProd_basis_basis hvpos hpv ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩]
      simp [Nat.mod_eq_of_lt (show 1 + 1 < v by omega)]
    have hte1 : tubalTranspose e1 = ep1 := by
      ext k
      by_cases hk : k.1 = 0
      · have hk0 : k = ⟨0, hp⟩ := Fin.ext hk
        rw [hk0, tubalTranspose_zero]
        have h0p : (⟨0, hp⟩ : Fin p) ≠ ⟨p - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp [e1, ep1, Pi.single_eq_of_ne h0p]
      · rw [tubalTranspose_apply_ne_zero _ hk]
        by_cases hkp : k.1 = p - 1
        · have h1 : (⟨p - k.1, by omega⟩ : Fin p) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hk_eq : k = ⟨p - 1, by omega⟩ := Fin.ext hkp
          rw [h1, hk_eq]; simp [e1, ep1]
        · have hk1 : k ≠ ⟨p - 1, by omega⟩ := Fin.ne_of_val_ne hkp
          have hk2 : (⟨p - k.1, by omega⟩ : Fin p) ≠ ⟨1, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; have := k.isLt; omega)
          simp [e1, ep1, Pi.single_eq_of_ne hk1, Pi.single_eq_of_ne hk2]
    have hrhs : varVecProd v (tubalTranspose e1) (tubalTranspose e1) ⟨p - 2, by omega⟩ = 0 := by
      rw [hte1, varVecProd_basis_basis hvpos hpv ⟨p - 1, by omega⟩ ⟨p - 1, by omega⟩
        ⟨p - 2, by omega⟩]
      have hne : ((p - 1) + (p - 1)) % v ≠ p - 2 := by
        rcases lt_or_ge (2 * p - 2) v with hlt | hge
        · rw [show (p - 1) + (p - 1) = 2 * p - 2 by omega, Nat.mod_eq_of_lt hlt]; omega
        · rw [show (p - 1) + (p - 1) = 2 * p - 2 by omega, Nat.mod_eq_sub_mod hge,
            Nat.mod_eq_of_lt (by omega)]; omega
      simp [hne]
    have heq := congrFun (hlaw e1 e1) ⟨p - 2, by omega⟩
    rw [hlhs, hrhs] at heq; norm_num at heq
  · intro hv a b; exact tubalTranspose_varVecProd_of_eq_or_le_two hp hpv hv a b

/-- Variable T-product `A *_v B` of third-order tensors via `varVecProd v`. -/
def varTProd (v : ℕ) {R : Type*} [Semiring R] {m q n p : ℕ}
    (A : Tensor3 m q p R) (B : Tensor3 q n p R) : Tensor3 m n p R :=
  fun i j ↦ ∑ l : Fin q, varVecProd v (fun k ↦ A i l k) (fun k ↦ B l j k)
/-- Definitional formula for `varTProd`. -/
theorem varTProd_def (v : ℕ) {R : Type*} [Semiring R] {m q n p : ℕ}
    (A : Tensor3 m q p R) (B : Tensor3 q n p R) :
    varTProd v A B = fun i j ↦ ∑ l : Fin q, varVecProd v (fun k ↦ A i l k) (fun k ↦ B l j k) :=
  rfl
/-- Pointwise entry evaluation of `varTProd`. -/
@[simp, grind =] theorem varTProd_apply (v : ℕ) {R : Type*} [Semiring R] {m q n p : ℕ}
    (A : Tensor3 m q p R) (B : Tensor3 q n p R) (i : Fin m) (j : Fin n) (k : Fin p) :
    varTProd v A B i j k = ∑ l : Fin q, varVecProd v (tubalScalar A i l) (tubalScalar B l j) k := by
  change (∑ l : Fin q, varVecProd v (tubalScalar A i l) (tubalScalar B l j)) k = _
  simp [Finset.sum_apply]
/-- Tubal scalar formula for `varTProd`. -/
theorem varTProd_tubalScalar (v : ℕ) {R : Type*} [Semiring R] {m q n p : ℕ}
    (A : Tensor3 m q p R) (B : Tensor3 q n p R) (i : Fin m) (j : Fin n) :
    tubalScalar (varTProd v A B) i j =
      ∑ l : Fin q, varVecProd v (tubalScalar A i l) (tubalScalar B l j) := rfl

/-- Left zero absorption for `varTProd`. -/
@[simp] theorem varTProd_zero_left (v : ℕ) {R : Type*} [Semiring R] {m q n p : ℕ}
    (B : Tensor3 q n p R) : varTProd v (0 : Tensor3 m q p R) B = 0 := by
  ext i j k; simp [varTProd_apply]
/-- Right zero absorption for `varTProd`. -/
@[simp] theorem varTProd_zero_right (v : ℕ) {R : Type*} [Semiring R] {m q n p : ℕ}
    (A : Tensor3 m q p R) : varTProd v A (0 : Tensor3 q n p R) = 0 := by
  ext i j k; simp [varTProd_apply]
/-- Left additivity of `varTProd`. -/
theorem varTProd_add_left (v : ℕ) {R : Type*} [Semiring R] {m q n p : ℕ}
    (A₁ A₂ : Tensor3 m q p R) (B : Tensor3 q n p R) :
    varTProd v (A₁ + A₂) B = varTProd v A₁ B + varTProd v A₂ B := by
  ext i j k; simp only [varTProd_apply, Pi.add_apply]
  simp_rw [show ∀ l, tubalScalar (A₁ + A₂) i l = tubalScalar A₁ i l + tubalScalar A₂ i l from
    fun _ ↦ rfl, varVecProd_add_left, Pi.add_apply, Finset.sum_add_distrib]
/-- Right additivity of `varTProd`. -/
theorem varTProd_add_right (v : ℕ) {R : Type*} [Semiring R] {m q n p : ℕ}
    (A : Tensor3 m q p R) (B₁ B₂ : Tensor3 q n p R) :
    varTProd v A (B₁ + B₂) = varTProd v A B₁ + varTProd v A B₂ := by
  ext i j k; simp only [varTProd_apply, Pi.add_apply]
  simp_rw [show ∀ l, tubalScalar (B₁ + B₂) l j = tubalScalar B₁ l j + tubalScalar B₂ l j from
    fun _ ↦ rfl, varVecProd_add_right, Pi.add_apply, Finset.sum_add_distrib]
/-- Left scalar homogeneity of `varTProd`. -/
theorem varTProd_smul_left (v : ℕ) {R : Type*} [Semiring R] {m q n p : ℕ}
    (s : R) (A : Tensor3 m q p R) (B : Tensor3 q n p R) :
    varTProd v (s • A) B = s • varTProd v A B := by
  ext i j k; simp only [varTProd_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [show tubalScalar (s • A) i l = s • tubalScalar A i l from rfl,
      varVecProd_smul_left, Pi.smul_apply, smul_eq_mul]
/-- Right scalar homogeneity of `varTProd`. -/
theorem varTProd_smul_right (v : ℕ) {R : Type*} [CommSemiring R] {m q n p : ℕ}
    (s : R) (A : Tensor3 m q p R) (B : Tensor3 q n p R) :
    varTProd v A (s • B) = s • varTProd v A B := by
  ext i j k; simp only [varTProd_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [show tubalScalar (s • B) l j = s • tubalScalar B l j from rfl,
      varVecProd_smul_right, Pi.smul_apply, smul_eq_mul]

private lemma varVecProd_sum_left (v : ℕ) {R : Type*} [Semiring R] {p : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → Fin p → R) (b : Fin p → R) :
    varVecProd v (∑ x ∈ s, f x) b = ∑ x ∈ s, varVecProd v (f x) b := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, varVecProd_add_left, ih]
private lemma varVecProd_sum_right (v : ℕ) {R : Type*} [Semiring R] {p : ℕ} {ι : Type*}
    (a : Fin p → R) (s : Finset ι) (g : ι → Fin p → R) :
    varVecProd v a (∑ y ∈ s, g y) = ∑ y ∈ s, varVecProd v a (g y) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert y s hy ih => rw [Finset.sum_insert hy, Finset.sum_insert hy, varVecProd_add_right, ih]

/-- Associativity of `varTProd` whenever `0 < p` and either `v = p` or `2 * p - 1 ≤ v`. -/
theorem varTProd_assoc {v p m q r n : ℕ} (hp : 0 < p) (hv : v = p ∨ 2 * p - 1 ≤ v)
    {R : Type*} [Semiring R] (A : Tensor3 m q p R) (B : Tensor3 q r p R) (C : Tensor3 r n p R) :
    varTProd v (varTProd v A B) C = varTProd v A (varTProd v B C) := by
  ext i j k; simp only [varTProd_apply]
  have hleft (s : Fin r) : varVecProd v (tubalScalar (varTProd v A B) i s) (tubalScalar C s j) =
      ∑ l : Fin q, varVecProd v (varVecProd v (tubalScalar A i l) (tubalScalar B l s))
        (tubalScalar C s j) := by rw [varTProd_tubalScalar]; exact varVecProd_sum_left v _ _ _
  have hright (l : Fin q) : varVecProd v (tubalScalar A i l) (tubalScalar (varTProd v B C) l j) =
      ∑ s : Fin r, varVecProd v (tubalScalar A i l)
        (varVecProd v (tubalScalar B l s) (tubalScalar C s j)) := by
    rw [varTProd_tubalScalar]; exact varVecProd_sum_right v _ _ _
  simp_rw [hleft, hright, Finset.sum_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun s _ ↦ by
    rw [varVecProd_assoc_of_eq_or_two_mul_sub_one_le hp hv]

/-- Counterexample showing non-associativity of `varTProd` on `1 × 1 × 3` tensors at `v = 4`. -/
theorem erratum_varTProd_not_associative :
    let A : RealTensor3 1 1 3 := fun _ _ ↦ ![0, 1, 0]
    let B : RealTensor3 1 1 3 := fun _ _ ↦ ![0, 1, 0]
    let C : RealTensor3 1 1 3 := fun _ _ ↦ ![0, 0, 1]
    varTProd 4 (varTProd 4 A B) C ≠ varTProd 4 A (varTProd 4 B C) := by
  intro A B C heq; apply erratum_varVecProd_not_associative; ext k
  simpa [varTProd_apply, A, B, C, tubalScalar_apply] using
    congrFun (congrFun (congrFun heq 0) 0) k

/-- Classical T-product `A * B = A *_p B`. -/
def tProd {R : Type*} [Semiring R] {m q n p : ℕ}
    (A : Tensor3 m q p R) (B : Tensor3 q n p R) : Tensor3 m n p R := varTProd p A B
/-- Definitional formula for `tProd`. -/
theorem tProd_def {R : Type*} [Semiring R] {m q n p : ℕ}
    (A : Tensor3 m q p R) (B : Tensor3 q n p R) : tProd A B = varTProd p A B := rfl
/-- Reduction `A *_v B = A * B` when `v = p`. -/
theorem varTProd_eq_tProd_of_eq {R : Type*} [Semiring R] {m q n p v : ℕ} (hv : v = p)
    (A : Tensor3 m q p R) (B : Tensor3 q n p R) : varTProd v A B = tProd A B := by subst hv; rfl

end VariableVecProduct

end Papers.arxiv_2305_07837
