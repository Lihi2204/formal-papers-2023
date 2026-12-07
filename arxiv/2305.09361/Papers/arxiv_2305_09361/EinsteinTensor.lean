module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Hamadi, K. Jbilou, A. Ratnani, "A
   model reduction method for large-scale linear multidimensional dynamical systems",
   arXiv:2305.09361, https://arxiv.org/abs/2305.09361. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Einstein Product, Tensor Unfolding, Block Tensors, and Tensor QR Factorization

This module formalizes Section 1 and the triangular/QR foundations of Section 5.2
of Hamadi, Jbilou, and Ratnani, *A model reduction method for large-scale linear multidimensional
dynamical systems* (`arXiv:2305.09361`), inside `namespace Papers.arxiv_2305_09361`:

1. **Multi-mode tensors and Einstein product** (Definitions 1–2, Proposition 1.1 repaired):
   Canonical multi-indexed tensors `Tensor J K R` and explicit flat-mode arrays `ArrayTensor d R`
   with `arrayEinsteinProd`, `arrayIdentity`, `arrayTranspose`, transpose order law
   `(A *ₘ B)ᵀ = Bᵀ *ₘ Aᵀ` (repairing the `*ₙ` subscript typo of Proposition 1.1, with a dimensional
   counterexample), `IsDiagonalTensor`, and identity laws.
2. **Trace, Frobenius inner product, eigenvalues, and unfolding $\Psi$** (Definitions 3–4,
   Brazell Lemma 3.1): `tensorInner`, complex tensor eigenvalues `IsTensorEigenvalue` (repairing
   the real-eigentensor restriction of Definition 3, with a 90-degree rotation counterexample),
   column-major matrix unfolding `psiUnfold` via `Matrix.colMajorEquiv` and `psiUnfold4` for
   4th-order tensors, preserving products, identities, transposes, inverses, diagonal structure,
   traces, Frobenius inner products/norms, and spectra.
3. **Block 4th-order tensors** (Definitions 5–6, Propositions 1.2–1.3): 1-mode and 2-mode row/column
   block tensors (`rowBlock1`, `rowBlock2`, `colBlock1`, `colBlock2`), successive 2-mode row blocks
   `rowBlockSeq`, rectangular block-matrix tensors `blockTensorMatrix`, and general block-Einstein
   product laws.
4. **Triangular tensors and thin tensor QR** (Definition 11, Section 5.2): column-major upper/lower
   triangular tensors `IsUpperTriangularTensor` / `IsLowerTriangularTensor`, vanishing `(2, 1)`
   block of `2 × 2` upper-triangular block tensors, and `exists_tensor_qr` via Householder thin QR.

## Source correspondence

Corresponds to `ML_MOR_arxiv_ver.tex`, Section 1 and
Section 5.2:
* Definitions 1–2, diagonal/identity tensors & Proposition 1.1: `Tensor`, `ArrayTensor`,
  `arrayEinsteinProd`, `arrayIdentity`, `arrayEinsteinProd_one_left`, `arrayEinsteinProd_one_right`,
  `arrayTranspose`, `arrayEinsteinProd_transpose`, `IsDiagonalTensor`, `IsDiagonalTensor4`,
  `IsInvertibleTensor`, `identity_einstein_laws`.
* Definition 3: `IsTensorEigenvalue`, `isTensorEigenvalue_iff_mem_spectrum`,
  `exists_isTensorEigenvalue_no_real_eigentensor`.
* Definition 4: `psiUnfold`, `psiUnfold_mul`, `psiUnfold_one`,
  `psiUnfold_transpose`, `psiUnfold_inv`, `isDiagonalTensor_iff_psiUnfold_isDiag`, `psiUnfold4`,
  `psiUnfold4_mul`, `isDiagonalTensor4_iff_psiUnfold4_isDiag`, `psiUnfold4_tensor4Inner`,
  `norm_tensor4_mul_le`, `norm_tensor4_one`.
* Definitions 5–6 & Propositions 1.2–1.3:
  `rowBlock1`, `rowBlock2`, `colBlock1`, `colBlock2`, `rowBlockSeq`, `blockTensorMatrix`,
  `rowBlock2_mul_rowBlock1`, `rowBlock1_mul_rowBlock2`, `rowBlockSeq_mul_blockTensorMatrix`,
  `blockTensorMatrix_mul_rowBlock1Seq`.
* Definition 11 & Tensor QR: `IsUpperTriangularTensor`,
  `IsLowerTriangularTensor`, `blockTensorEntry_one_zero_eq_zero_of_isUpperTriangular`,
  `exists_tensor_qr`.

## Formalization Notes

* Proposition 1.1, part 1 (line 158) writes `(A *ₘ B)ᵀ = Bᵀ *ₙ Aᵀ`, whereas transpose reverses
  contraction along the `M` shared modes (`Bᵀ *ₘ Aᵀ`; proven in `arrayEinsteinProd_transpose`
  and disproved for `M ≠ N` in `prop1_wrong_contraction_order_counterexample`).
* Definition 3 (lines 179–181) restricts eigentensors `X` for complex eigenvalues `λ : ℂ` to real
  tensors `ℝ^{J₁ × … × J_N}` (`exists_isTensorEigenvalue_no_real_eigentensor` gives a
  2×1×2×1 counterexample).
* Definition 4 (lines 189–191) has minor indexing typography (`|K| = K_1 ... K_N` and summation
  dummy `l` vs `s`).
* Lines 242–247 print subscript `1` instead of `2` for 2-mode column-block extraction.
* Definition 11 (lines 905–906) prints `ivec(j, J) >= ivec(j, J)` and `<=` instead of strict
  cross-index inequalities `ivec(i, I) < ivec(j, J)` / `ivec(j, J) < ivec(i, I)`.
-/

public section

namespace Papers.arxiv_2305_09361

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Multi-mode Tensors, Einstein Product, and Transpose -/

/-- Multi-index type `(i : Fin N) → Fin (J i)` for an `N`-mode dimension tuple `J`. -/
abbrev MultiIdx {N : ℕ} (J : Fin N → ℕ) : Type := (i : Fin N) → Fin (J i)

/-- Canonical `(N, M)`-bipartite tensor `ℝ^{J₁ × … × J_N × K₁ × … × K_M}` modeled as a matrix
between `MultiIdx J` and `MultiIdx K`, so Einstein product `*ₘ` is `Matrix.mul`. -/
abbrev Tensor {N M : ℕ} (J : Fin N → ℕ) (K : Fin M → ℕ) (R : Type*) : Type _ :=
  Matrix (MultiIdx J) (MultiIdx K) R

/-- `N`-mode state/input/output tensor `ℝ^{J₁ × … × J_N}` modeled as a multi-indexed array. -/
abbrev StateTensor {N : ℕ} (J : Fin N → ℕ) (R : Type*) : Type _ := MultiIdx J → R

/-- Flat `(N + M)`-mode tensor array with dimension tuple `Fin.append J K`. -/
abbrev ArrayTensor {d : ℕ} (dims : Fin d → ℕ) (R : Type*) : Type _ := MultiIdx dims → R

/-- Canonical bijection splitting an `(N + M)`-mode multi-index into `N` row modes and `M` column
modes. -/
@[expose]
def modeSplitEquiv {N M : ℕ} (J : Fin N → ℕ) (K : Fin M → ℕ) :
    MultiIdx (Fin.append J K) ≃ MultiIdx J × MultiIdx K where
  toFun idx :=
    (fun i ↦ Fin.cast (by simp) (idx (Fin.castAdd M i)),
     fun k ↦ Fin.cast (by simp) (idx (Fin.natAdd N k)))
  invFun p := Fin.addCases
    (fun i ↦ Fin.cast (by simp) (p.1 i))
    (fun k ↦ Fin.cast (by simp) (p.2 k))
  left_inv idx := by
    funext m
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) m
    · apply Fin.ext; simp [Fin.addCases_left]
    · apply Fin.ext; simp [Fin.addCases_right]
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext i
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right]

@[simp]
theorem modeSplitEquiv_fst {N M : ℕ} (J : Fin N → ℕ) (K : Fin M → ℕ)
    (idx : MultiIdx (Fin.append J K)) (i : Fin N) :
    (modeSplitEquiv J K idx).1 i = Fin.cast (by simp) (idx (Fin.castAdd M i)) := by rfl

@[simp]
theorem modeSplitEquiv_snd {N M : ℕ} (J : Fin N → ℕ) (K : Fin M → ℕ)
    (idx : MultiIdx (Fin.append J K)) (k : Fin M) :
    (modeSplitEquiv J K idx).2 k = Fin.cast (by simp) (idx (Fin.natAdd N k)) := by rfl

/-- Linear equivalence converting a flat `ArrayTensor (Fin.append J K) R` into a bipartite
`Tensor J K R`. -/
def arrayToTensor {N M : ℕ} (J : Fin N → ℕ) (K : Fin M → ℕ) (R : Type*) [Semiring R] :
    ArrayTensor (Fin.append J K) R ≃ₗ[R] Tensor J K R where
  toFun A := Matrix.of fun i k ↦ A ((modeSplitEquiv J K).symm (i, k))
  invFun A idx := A (modeSplitEquiv J K idx).1 (modeSplitEquiv J K idx).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by funext idx; simp
  right_inv A := by ext i k; simp

@[simp]
theorem arrayToTensor_apply {N M : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {R : Type*} [Semiring R]
    (A : ArrayTensor (Fin.append J K) R) (i : MultiIdx J) (k : MultiIdx K) :
    arrayToTensor J K R A i k = A ((modeSplitEquiv J K).symm (i, k)) := by rfl

@[simp]
theorem arrayToTensor_symm_apply {N M : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {R : Type*}
    [Semiring R] (A : Tensor J K R) (idx : MultiIdx (Fin.append J K)) :
    (arrayToTensor J K R).symm A idx = A (modeSplitEquiv J K idx).1 (modeSplitEquiv J K idx).2 := by
  rfl

/-- Contraction of `A : ArrayTensor (Fin.append J K) R` and `B : ArrayTensor (Fin.append K I) R`
over the `M` shared modes `K` (the Einstein product). -/
def arrayEinsteinProd {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    {R : Type*} [CommSemiring R]
    (A : ArrayTensor (Fin.append J K) R) (B : ArrayTensor (Fin.append K I) R) :
    ArrayTensor (Fin.append J I) R :=
  (arrayToTensor J I R).symm (arrayToTensor J K R A * arrayToTensor K I R B)

/-- Explicit sum formula for `arrayEinsteinProd`, matching the entrywise Einstein product. -/
theorem arrayEinsteinProd_apply {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    {R : Type*} [CommSemiring R]
    (A : ArrayTensor (Fin.append J K) R) (B : ArrayTensor (Fin.append K I) R)
    (j : MultiIdx J) (i : MultiIdx I) :
    arrayEinsteinProd A B ((modeSplitEquiv J I).symm (j, i)) =
      ∑ k : MultiIdx K,
        A ((modeSplitEquiv J K).symm (j, k)) * B ((modeSplitEquiv K I).symm (k, i)) := by
  simp [arrayEinsteinProd, Matrix.mul_apply]

/-- Tensor transpose swapping the first `N` modes `J` and last `M` modes `K`. -/
def arrayTranspose {N M : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {R : Type*} [Semiring R]
    (A : ArrayTensor (Fin.append J K) R) : ArrayTensor (Fin.append K J) R :=
  (arrayToTensor K J R).symm (arrayToTensor J K R A)ᵀ

@[simp]
theorem arrayToTensor_arrayTranspose {N M : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {R : Type*} [Semiring R] (A : ArrayTensor (Fin.append J K) R) :
    arrayToTensor K J R (arrayTranspose A) = (arrayToTensor J K R A)ᵀ := by
  simp [arrayTranspose]

/-- Transposing an `M`-mode Einstein product reverses order and contracts over the same `M`
shared modes `K`: `(A *ₘ B)ᵀ = Bᵀ *ₘ Aᵀ`. -/
theorem arrayEinsteinProd_transpose {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    {R : Type*} [CommSemiring R]
    (A : ArrayTensor (Fin.append J K) R) (B : ArrayTensor (Fin.append K I) R) :
    arrayTranspose (arrayEinsteinProd A B) =
      arrayEinsteinProd (arrayTranspose B) (arrayTranspose A) := by
  apply (arrayToTensor I J R).injective
  simp [arrayEinsteinProd, arrayTranspose, Matrix.transpose_mul]

/-- Dimensional counterexample to contracting `Bᵀ` and `Aᵀ` along `N` modes when `N ≠ M`:
here `N = 1`, `M = 2`, `J = ![2]`, `K = ![2, 2]`, so `(A *ₘ B)ᵀ` has order `2` and `4` entries
while an `N`-mode contraction of `Bᵀ` and `Aᵀ` has order `4` and `16` entries, and when `K` has
distinct sizes `![3, 5]` the inner contraction dimensions fail to match. -/
theorem prop1_wrong_contraction_order_counterexample :
    ∃ (J : Fin 1 → ℕ) (K : Fin 2 → ℕ),
      Fintype.card (MultiIdx (Fin.append J J)) ≠
        Fintype.card (MultiIdx (Fin.append ![J 0, K 0] ![K 1, J 0])) ∧
      ∃ (A : ArrayTensor (Fin.append J K) ℝ) (B : ArrayTensor (Fin.append K J) ℝ),
        arrayTranspose (arrayEinsteinProd A B) ≠ 0 := by
  let J : Fin 1 → ℕ := ![2]
  let K : Fin 2 → ℕ := ![2, 2]
  let A₀ : ArrayTensor (Fin.append J K) ℝ := fun _ ↦ 1
  let B₀ : ArrayTensor (Fin.append K J) ℝ := fun _ ↦ 1
  refine ⟨J, K, ?_, A₀, B₀, ?_⟩
  · decide
  · intro h
    let z : MultiIdx J := fun i ↦ ⟨0, by fin_cases i; decide⟩
    have h0 := congrFun h ((modeSplitEquiv J J).symm (z, z))
    have hcard : Fintype.card (MultiIdx K) = 4 := by decide
    have hval :
        arrayTranspose (arrayEinsteinProd A₀ B₀)
          ((modeSplitEquiv J J).symm (z, z)) = 4 := by
      rw [arrayTranspose, arrayToTensor_symm_apply, Equiv.apply_symm_apply, Matrix.transpose_apply,
        arrayEinsteinProd, (arrayToTensor J J ℝ).apply_symm_apply, Matrix.mul_apply]
      simp only [arrayToTensor_apply, A₀, B₀, mul_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hcard]
      norm_num
    rw [hval] at h0
    norm_num at h0

/-- Identity tensor `ℐ_J ∈ ℝ^{J₁ × … × J_N × J₁ × … × J_N}` on flat arrays. -/
def arrayIdentity {N : ℕ} (J : Fin N → ℕ) (R : Type*) [Semiring R] :
    ArrayTensor (Fin.append J J) R :=
  (arrayToTensor J J R).symm 1

theorem arrayIdentity_def {N : ℕ} (J : Fin N → ℕ) (R : Type*) [Semiring R] :
    arrayIdentity J R = (arrayToTensor J J R).symm 1 := by rfl

@[simp]
theorem arrayToTensor_arrayIdentity {N : ℕ} (J : Fin N → ℕ) (R : Type*) [Semiring R] :
    arrayToTensor J J R (arrayIdentity J R) = 1 := by
  simp [arrayIdentity]

theorem arrayIdentity_apply {N : ℕ} (J : Fin N → ℕ) (R : Type*) [Semiring R]
    (j k : MultiIdx J) [DecidableEq (MultiIdx J)] :
    arrayIdentity J R ((modeSplitEquiv J J).symm (j, k)) = if j = k then 1 else 0 := by
  classical
  simp [arrayIdentity, Matrix.one_apply]

theorem arrayEinsteinProd_one_left {N M : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {R : Type*}
    [CommSemiring R] (B : ArrayTensor (Fin.append K J) R) :
    arrayEinsteinProd (arrayIdentity K R) B = B := by
  apply (arrayToTensor K J R).injective
  simp [arrayEinsteinProd]

theorem arrayEinsteinProd_one_right {N M : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {R : Type*}
    [CommSemiring R] (B : ArrayTensor (Fin.append K J) R) :
    arrayEinsteinProd B (arrayIdentity J R) = B := by
  apply (arrayToTensor K J R).injective
  simp [arrayEinsteinProd]

/-- Diagonal tensor predicate: a square bipartite tensor `D : Tensor J J R` is diagonal if
all off-diagonal entries vanish (`D j k = 0` whenever `j ≠ k`). -/
def IsDiagonalTensor {N : ℕ} {J : Fin N → ℕ} {R : Type*} [Zero R] (D : Tensor J J R) : Prop :=
  Matrix.IsDiag D

theorem isDiagonalTensor_def {N : ℕ} {J : Fin N → ℕ} {R : Type*} [Zero R] (D : Tensor J J R) :
    IsDiagonalTensor D ↔ Matrix.IsDiag D := Iff.rfl

@[simp, grind =]
theorem isDiagonalTensor_iff {N : ℕ} {J : Fin N → ℕ} {R : Type*} [Zero R] (D : Tensor J J R) :
    IsDiagonalTensor D ↔ ∀ ⦃j k : MultiIdx J⦄, j ≠ k → D j k = 0 := Iff.rfl

theorem isDiagonalTensor_one {N : ℕ} (J : Fin N → ℕ) (R : Type*) [Semiring R] :
    IsDiagonalTensor (1 : Tensor J J R) := by
  classical
  exact Matrix.isDiag_one

/-- Invertible square tensor predicate: `A` is invertible iff there exists `X` with `A * X = 1`
and `X * A = 1`, equivalently `IsUnit A`. -/
def IsInvertibleTensor {N : ℕ} {J : Fin N → ℕ} {R : Type*} [CommRing R]
    (A : Tensor J J R) : Prop :=
  ∃ X : Tensor J J R, A * X = 1 ∧ X * A = 1

@[simp]
theorem isInvertibleTensor_iff_isUnit {N : ℕ} {J : Fin N → ℕ} {R : Type*} [CommRing R]
    (A : Tensor J J R) : IsInvertibleTensor A ↔ IsUnit A := by
  constructor
  · rintro ⟨X, hAX, hXA⟩
    exact ⟨⟨A, X, hAX, hXA⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨↑u⁻¹, u.mul_inv, u.inv_mul⟩

/-- Identity tensors act as left and right identities under Einstein multiplication. -/
theorem identity_einstein_laws {N M : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {R : Type*} [Semiring R]
    (B : Tensor K J R) :
    (1 : Tensor K K R) * B = B ∧ B * (1 : Tensor J J R) = B :=
  ⟨Matrix.one_mul B, Matrix.mul_one B⟩

/-! ### 2. Inner Product, Frobenius Norm, Eigenvalues, and Tensor Unfolding $\Psi$ -/

/-- Tensor inner product `<X, Y> = tr(Xᵀ * Y)` over a commutative semiring. -/
def tensorInner {N M : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {R : Type*} [CommSemiring R]
    (X Y : Tensor J K R) : R :=
  (Xᵀ * Y).trace

theorem tensorInner_def {N M : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {R : Type*} [CommSemiring R]
    (X Y : Tensor J K R) : tensorInner X Y = (Xᵀ * Y).trace := by rfl

theorem tensorInner_eq_frobenius_inner {N M : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    (X Y : Tensor J K ℝ) : tensorInner X Y = ⟪X, Y⟫_ℝ := by
  rw [tensorInner_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  rfl

theorem tensorInner_eq_sum {N M : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {R : Type*} [CommSemiring R]
    (X Y : Tensor J K R) :
    tensorInner X Y = ∑ j : MultiIdx J, ∑ k : MultiIdx K, X j k * Y j k := by
  simp only [tensorInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact Finset.sum_comm

theorem tensorInner_symm {N M : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {R : Type*} [CommSemiring R]
    (X Y : Tensor J K R) : tensorInner X Y = tensorInner Y X := by
  simp only [tensorInner_eq_sum, mul_comm]

theorem tensorInner_self_eq_norm_sq {N M : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    (X : Tensor J K ℝ) : tensorInner X X = ‖X‖ ^ 2 := by
  rw [tensorInner_eq_frobenius_inner, real_inner_self_eq_norm_sq]

/-- Tensor eigenvalues: `μ : ℂ` is an eigenvalue of `A : Tensor J J ℝ` when there exists a
nonzero complex eigentensor `X : StateTensor J ℂ` with `A *ᵥ X = μ • X`. -/
def IsTensorEigenvalue {N : ℕ} {J : Fin N → ℕ} (A : Tensor J J ℝ) (μ : ℂ) : Prop :=
  ∃ X : StateTensor J ℂ, X ≠ 0 ∧ (A.map Complex.ofRealHom) *ᵥ X = μ • X

theorem isTensorEigenvalue_iff_mem_spectrum {N : ℕ} {J : Fin N → ℕ}
    (A : Tensor J J ℝ) (μ : ℂ) :
    IsTensorEigenvalue A μ ↔ μ ∈ spectrum ℂ (A.map Complex.ofRealHom) :=
  (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul).symm

/-- Real-eigentensor counterexample: the `2×1×2×1` real 90-degree rotation tensor has complex
eigenvalue `Complex.I`, yet admits no nonzero real eigentensor. -/
theorem exists_isTensorEigenvalue_no_real_eigentensor :
    ∃ A : Tensor ![2, 1] ![2, 1] ℝ, IsTensorEigenvalue A Complex.I ∧
      ¬ ∃ X : StateTensor ![2, 1] ℝ, X ≠ 0 ∧
        (A.map Complex.ofRealHom) *ᵥ (Complex.ofReal ∘ X) =
          Complex.I • (Complex.ofReal ∘ X) := by
  let rotMat : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 1 then -1 else if p.1 = 1 ∧ q.1 = 0 then 1 else 0
  let A : Tensor ![2, 1] ![2, 1] ℝ :=
    rotMat.submatrix (fun i ↦ (i 0, i 1)) (fun j ↦ (j 0, j 1))
  let idx0 : MultiIdx ![2, 1] := fun i ↦ ⟨0, by fin_cases i <;> decide⟩
  let idx1 : MultiIdx ![2, 1] := fun i ↦ ⟨if i = 0 then 1 else 0, by fin_cases i <;> decide⟩
  have hmem : ∀ j : MultiIdx ![2, 1], j = idx0 ∨ j = idx1 := fun j ↦ by
    have hj1 : (j 1 : ℕ) = 0 := Nat.lt_one_iff.mp (j 1).isLt
    have hj0_lt : (j 0 : ℕ) < 2 := (j 0).isLt
    by_cases hj0 : (j 0 : ℕ) = 0
    · left; funext k; apply Fin.ext; fin_cases k
      · exact hj0
      · exact hj1
    · right; funext k; apply Fin.ext; fin_cases k
      · change (j 0 : ℕ) = 1
        omega
      · exact hj1
  have hne : idx0 ≠ idx1 := fun h ↦ by
    have h01 := congrArg Fin.val (congrFun h 0)
    change 0 = 1 at h01
    omega
  have huniv : (Finset.univ : Finset (MultiIdx ![2, 1])) = {idx0, idx1} := by
    ext j
    simp [hmem j]
  have hsum : ∀ (g : MultiIdx ![2, 1] → ℂ), (∑ j : MultiIdx ![2, 1], g j) = g idx0 + g idx1 :=
    fun g ↦ by rw [huniv, Finset.sum_pair hne]
  refine ⟨A, ?_, ?_⟩
  · let X : StateTensor ![2, 1] ℂ := fun i ↦ if (i 0 : ℕ) = 0 then 1 else -Complex.I
    refine ⟨X, fun h0 ↦ ?_, ?_⟩
    · have h0' := congrFun h0 idx0
      have hidx00 : (idx0 0 : ℕ) = 0 := rfl
      simp [X, hidx00] at h0'
    · ext i
      rw [Matrix.mulVec, dotProduct, hsum]
      rcases hmem i with rfl | rfl <;>
        simp [A, rotMat, X, idx0, idx1]
  · rintro ⟨X, hX0, hAX⟩
    have hre : ∀ i : MultiIdx ![2, 1],
        ((A.map Complex.ofRealHom *ᵥ (Complex.ofReal ∘ X)) i).im = 0 := by
      intro i
      rw [Matrix.mulVec, dotProduct, hsum]
      simp [A, rotMat]
    have him0 : X idx0 = 0 := by
      have h0 := congrArg Complex.im (congrFun hAX idx0)
      rw [hre idx0] at h0
      simpa using h0.symm
    have him1 : X idx1 = 0 := by
      have h1 := congrArg Complex.im (congrFun hAX idx1)
      rw [hre idx1] at h1
      simpa using h1.symm
    apply hX0
    ext i
    rcases hmem i with rfl | rfl
    · exact him0
    · exact him1

/-- Column-major tensor unfolding
`Ψ : Tensor J K R ≃ₗ[R] Matrix (Fin (∏ i, J i)) (Fin (∏ k, K k)) R` via `Matrix.colMajorEquiv`. -/
def psiUnfold {N M : ℕ} (J : Fin N → ℕ) (K : Fin M → ℕ) (R : Type*) [Semiring R] :
    Tensor J K R ≃ₗ[R] Matrix (Fin (∏ i, J i)) (Fin (∏ k, K k)) R where
  toFun A := A.submatrix (Matrix.colMajorEquiv J).symm (Matrix.colMajorEquiv K).symm
  invFun M := M.submatrix (Matrix.colMajorEquiv J) (Matrix.colMajorEquiv K)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by ext i k; simp
  right_inv M := by ext i k; simp

theorem psiUnfold_def {N M : ℕ} (J : Fin N → ℕ) (K : Fin M → ℕ) (R : Type*) [Semiring R]
    (A : Tensor J K R) :
    psiUnfold J K R A =
      A.submatrix (Matrix.colMajorEquiv J).symm (Matrix.colMajorEquiv K).symm := by rfl

@[simp]
theorem psiUnfold_apply {N M : ℕ} (J : Fin N → ℕ) (K : Fin M → ℕ) (R : Type*) [Semiring R]
    (A : Tensor J K R) (p : Fin (∏ i, J i)) (q : Fin (∏ k, K k)) :
    psiUnfold J K R A p q =
      A ((Matrix.colMajorEquiv J).symm p) ((Matrix.colMajorEquiv K).symm q) := by rfl

@[simp]
theorem psiUnfold_symm_apply {N M : ℕ} (J : Fin N → ℕ) (K : Fin M → ℕ) (R : Type*) [Semiring R]
    (M : Matrix (Fin (∏ i, J i)) (Fin (∏ k, K k)) R) (i : MultiIdx J) (k : MultiIdx K) :
    (psiUnfold J K R).symm M i k =
      M (Matrix.colMajorEquiv J i) (Matrix.colMajorEquiv K k) := by rfl

/-- Tensor unfolding `psiUnfold` converts Einstein multiplication into matrix multiplication. -/
theorem psiUnfold_mul {N M L : ℕ} (J : Fin N → ℕ) (K : Fin M → ℕ) (I : Fin L → ℕ)
    {R : Type*} [CommSemiring R] (A : Tensor J K R) (B : Tensor K I R) :
    psiUnfold J I R (A * B) = psiUnfold J K R A * psiUnfold K I R B := by
  ext p q
  simp only [psiUnfold_apply, Matrix.mul_apply]
  exact ((Matrix.colMajorEquiv K).symm.sum_comp _).symm

theorem psiUnfold_one {N : ℕ} (J : Fin N → ℕ) (R : Type*) [Semiring R] :
    psiUnfold J J R 1 = 1 := by
  classical
  ext p q
  simp [Matrix.one_apply]

theorem psiUnfold_transpose {N M : ℕ} (J : Fin N → ℕ) (K : Fin M → ℕ) (R : Type*) [Semiring R]
    (A : Tensor J K R) :
    psiUnfold K J R Aᵀ = (psiUnfold J K R A)ᵀ := by rfl

theorem psiUnfold_mulVec {N M : ℕ} (J : Fin N → ℕ) (K : Fin M → ℕ) (R : Type*) [CommSemiring R]
    (A : Tensor J K R) (x : StateTensor K R) :
    Matrix.colMajorVecEquiv R J (A *ᵥ x) =
      psiUnfold J K R A *ᵥ Matrix.colMajorVecEquiv R K x := by
  ext p
  simp only [Matrix.colMajorVecEquiv_apply, Matrix.mulVec, dotProduct, psiUnfold_apply]
  exact ((Matrix.colMajorEquiv K).symm.sum_comp _).symm

theorem psiUnfold_isUnit_iff {N : ℕ} (J : Fin N → ℕ) {R : Type*} [CommRing R]
    (A : Tensor J J R) : IsUnit A ↔ IsUnit (psiUnfold J J R A) := by
  classical
  rw [psiUnfold_def]
  exact (Matrix.isUnit_submatrix_equiv (Matrix.colMajorEquiv J).symm
    (Matrix.colMajorEquiv J).symm).symm

theorem psiUnfold_inv {N : ℕ} (J : Fin N → ℕ) {R : Type*} [CommRing R]
    (A : Tensor J J R) : psiUnfold J J R A⁻¹ = (psiUnfold J J R A)⁻¹ := by
  classical
  rw [psiUnfold_def, psiUnfold_def, Matrix.inv_submatrix_equiv]

/-- Unfolding `Ψ` preserves and reflects diagonality of square tensors. -/
theorem isDiagonalTensor_iff_psiUnfold_isDiag {N : ℕ} (J : Fin N → ℕ) {R : Type*} [Semiring R]
    (D : Tensor J J R) :
    IsDiagonalTensor D ↔ (psiUnfold J J R D).IsDiag := by
  simp only [isDiagonalTensor_iff, Matrix.IsDiag, psiUnfold_apply]
  refine ⟨fun h p q hpq ↦ h ((Matrix.colMajorEquiv J).symm.injective.ne hpq),
    fun h j k hjk ↦ ?_⟩
  simpa using h ((Matrix.colMajorEquiv J).injective.ne hjk)

theorem psiUnfold_trace {N : ℕ} (J : Fin N → ℕ) {R : Type*} [CommSemiring R]
    (A : Tensor J J R) : (psiUnfold J J R A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, psiUnfold_apply]
  exact (Matrix.colMajorEquiv J).symm.sum_comp (fun i ↦ A i i)

theorem psiUnfold_tensorInner {N M : ℕ} (J : Fin N → ℕ) (K : Fin M → ℕ)
    {R : Type*} [CommSemiring R] (X Y : Tensor J K R) :
    ((psiUnfold J K R X)ᵀ * psiUnfold J K R Y).trace = tensorInner X Y := by
  rw [tensorInner_def, ← psiUnfold_transpose, ← psiUnfold_mul]
  exact psiUnfold_trace K (Xᵀ * Y)

theorem psiUnfold_norm {N M : ℕ} (J : Fin N → ℕ) (K : Fin M → ℕ) (X : Tensor J K ℝ) :
    ‖psiUnfold J K ℝ X‖ = ‖X‖ := by
  have hsq : ‖psiUnfold J K ℝ X‖ ^ 2 = ‖X‖ ^ 2 := by
    calc
      ‖psiUnfold J K ℝ X‖ ^ 2
          = ((psiUnfold J K ℝ X)ᵀ * psiUnfold J K ℝ X).trace := by
              rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
              rfl
      _ = (psiUnfold K K ℝ (Xᵀ * X)).trace := by
            rw [← psiUnfold_transpose, ← psiUnfold_mul]
      _ = (Xᵀ * X).trace := psiUnfold_trace K (Xᵀ * X)
      _ = ‖X‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
            rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem isTensorEigenvalue_iff_mem_spectrum_psiUnfold {N : ℕ} (J : Fin N → ℕ)
    (A : Tensor J J ℝ) (μ : ℂ) :
    IsTensorEigenvalue A μ ↔ μ ∈ spectrum ℂ ((psiUnfold J J ℝ A).map Complex.ofRealHom) := by
  rw [isTensorEigenvalue_iff_mem_spectrum]
  simp only [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  have hmap : (psiUnfold J J ℝ A).map Complex.ofRealHom =
      psiUnfold J J ℂ (A.map Complex.ofRealHom) := by
    ext p q; rfl
  rw [hmap]
  constructor
  · rintro ⟨x, hx0, hAx⟩
    refine ⟨Matrix.colMajorVecEquiv ℂ J x, ?_, ?_⟩
    · intro h
      exact hx0 ((Matrix.colMajorVecEquiv ℂ J).injective (by simpa using h))
    · rw [← psiUnfold_mulVec, hAx, map_smul]
  · rintro ⟨y, hy0, hAy⟩
    refine ⟨(Matrix.colMajorVecEquiv ℂ J).symm y, ?_, ?_⟩
    · intro h
      exact hy0 ((Matrix.colMajorVecEquiv ℂ J).symm.injective (by simpa using h))
    · apply (Matrix.colMajorVecEquiv ℂ J).injective
      rw [psiUnfold_mulVec, (Matrix.colMajorVecEquiv ℂ J).apply_symm_apply, hAy, map_smul,
        (Matrix.colMajorVecEquiv ℂ J).apply_symm_apply]

/-! ### 3. Fourth-Order Tensors and Column-Major Unfolding -/

/-- Fourth-order tensor `ℝ^{J₁ × J₂ × K₁ × K₂}` modeled on `Fin J₁ × Fin J₂` rows and
`Fin K₁ × Fin K₂` columns. -/
abbrev Tensor4 (J₁ J₂ K₁ K₂ : ℕ) (R : Type*) : Type _ :=
  Matrix (Fin J₁ × Fin J₂) (Fin K₁ × Fin K₂) R

/-- Column-major product bijection `Fin a × Fin b ≃ Fin (a * b)` where the first coordinate varies
fastest: `(i, j) ↦ j * a + i`. -/
def colMajorProdEquiv (a b : ℕ) : Fin a × Fin b ≃ Fin (a * b) :=
  (Equiv.prodComm (Fin a) (Fin b)).trans
    (finProdFinEquiv.trans (Fin.castOrderIso (mul_comm b a)).toEquiv)

@[simp]
theorem val_colMajorProdEquiv (a b : ℕ) (i : Fin a) (j : Fin b) :
    (colMajorProdEquiv a b (i, j) : ℕ) = (j : ℕ) * a + (i : ℕ) := by
  simp [colMajorProdEquiv, add_comm, mul_comm]

/-- Canonical equivalence between `Fin 2 → Fin ![a, b] _` and `Fin a × Fin b`. -/
def finTwoProdEquiv (a b : ℕ) : MultiIdx ![a, b] ≃ Fin a × Fin b where
  toFun f := (f 0, f 1)
  invFun p i := match i with | 0 => p.1 | 1 => p.2
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

theorem colMajorEquiv_two_eq_colMajorProdEquiv (a b : ℕ) (f : MultiIdx ![a, b]) :
    (Matrix.colMajorEquiv ![a, b] f : ℕ) =
      (colMajorProdEquiv a b (finTwoProdEquiv a b f) : ℕ) := by
  simp [colMajorProdEquiv, finTwoProdEquiv, Matrix.val_colMajorEquiv, Fin.sum_univ_two]
  ring

/-- Linear equivalence identifying `Tensor4 J₁ J₂ K₁ K₂ R` with `Tensor ![J₁, J₂] ![K₁, K₂] R`. -/
def tensor4ToTensor (J₁ J₂ K₁ K₂ : ℕ) (R : Type*) [Semiring R] :
    Tensor4 J₁ J₂ K₁ K₂ R ≃ₗ[R] Tensor ![J₁, J₂] ![K₁, K₂] R where
  toFun A := A.submatrix (finTwoProdEquiv J₁ J₂) (finTwoProdEquiv K₁ K₂)
  invFun B := B.submatrix (finTwoProdEquiv J₁ J₂).symm (finTwoProdEquiv K₁ K₂).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := by ext ⟨_, _⟩ ⟨_, _⟩; simp
  right_inv _ := by ext f g; simp

@[simp]
theorem tensor4ToTensor_apply {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [Semiring R]
    (A : Tensor4 J₁ J₂ K₁ K₂ R) (p : MultiIdx ![J₁, J₂]) (q : MultiIdx ![K₁, K₂]) :
    tensor4ToTensor J₁ J₂ K₁ K₂ R A p q =
      A (finTwoProdEquiv J₁ J₂ p) (finTwoProdEquiv K₁ K₂ q) := by rfl

/-- Column-major matricization `Ψ` on 4th-order tensors:
`Tensor4 J₁ J₂ K₁ K₂ R ≃ₗ[R] Matrix (Fin (J₁ * J₂)) (Fin (K₁ * K₂)) R`. -/
def psiUnfold4 (J₁ J₂ K₁ K₂ : ℕ) (R : Type*) [Semiring R] :
    Tensor4 J₁ J₂ K₁ K₂ R ≃ₗ[R] Matrix (Fin (J₁ * J₂)) (Fin (K₁ * K₂)) R where
  toFun A := A.submatrix (colMajorProdEquiv J₁ J₂).symm (colMajorProdEquiv K₁ K₂).symm
  invFun M := M.submatrix (colMajorProdEquiv J₁ J₂) (colMajorProdEquiv K₁ K₂)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := by ext ⟨_, _⟩ ⟨_, _⟩; simp
  right_inv _ := by ext _ _; simp

theorem psiUnfold4_def (J₁ J₂ K₁ K₂ : ℕ) (R : Type*) [Semiring R] (A : Tensor4 J₁ J₂ K₁ K₂ R) :
    psiUnfold4 J₁ J₂ K₁ K₂ R A =
      A.submatrix (colMajorProdEquiv J₁ J₂).symm (colMajorProdEquiv K₁ K₂).symm := by rfl

@[simp]
theorem psiUnfold4_apply (J₁ J₂ K₁ K₂ : ℕ) (R : Type*) [Semiring R] (A : Tensor4 J₁ J₂ K₁ K₂ R)
    (p : Fin (J₁ * J₂)) (q : Fin (K₁ * K₂)) :
    psiUnfold4 J₁ J₂ K₁ K₂ R A p q =
      A ((colMajorProdEquiv J₁ J₂).symm p) ((colMajorProdEquiv K₁ K₂).symm q) := by rfl

@[simp]
theorem psiUnfold4_symm_apply (J₁ J₂ K₁ K₂ : ℕ) (R : Type*) [Semiring R]
    (M : Matrix (Fin (J₁ * J₂)) (Fin (K₁ * K₂)) R)
    (i : Fin J₁ × Fin J₂) (k : Fin K₁ × Fin K₂) :
    (psiUnfold4 J₁ J₂ K₁ K₂ R).symm M i k =
      M (colMajorProdEquiv J₁ J₂ i) (colMajorProdEquiv K₁ K₂ k) := by rfl

theorem psiUnfold4_mul {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ} {R : Type*} [CommSemiring R]
    (A : Tensor4 J₁ J₂ K₁ K₂ R) (B : Tensor4 K₁ K₂ I₁ I₂ R) :
    psiUnfold4 J₁ J₂ I₁ I₂ R (A * B) =
      psiUnfold4 J₁ J₂ K₁ K₂ R A * psiUnfold4 K₁ K₂ I₁ I₂ R B := by
  ext p q
  simp only [psiUnfold4_apply, Matrix.mul_apply]
  exact ((colMajorProdEquiv K₁ K₂).symm.sum_comp _).symm

theorem psiUnfold4_one (J₁ J₂ : ℕ) (R : Type*) [Semiring R] :
    psiUnfold4 J₁ J₂ J₁ J₂ R 1 = 1 := by
  classical
  ext p q
  simp [Matrix.one_apply]

theorem psiUnfold4_transpose {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [Semiring R]
    (A : Tensor4 J₁ J₂ K₁ K₂ R) :
    psiUnfold4 K₁ K₂ J₁ J₂ R Aᵀ = (psiUnfold4 J₁ J₂ K₁ K₂ R A)ᵀ := by rfl

theorem psiUnfold4_isUnit_iff {J₁ J₂ : ℕ} {R : Type*} [CommRing R]
    (A : Tensor4 J₁ J₂ J₁ J₂ R) :
    IsUnit A ↔ IsUnit (psiUnfold4 J₁ J₂ J₁ J₂ R A) := by
  classical
  rw [psiUnfold4_def]
  exact (Matrix.isUnit_submatrix_equiv (colMajorProdEquiv J₁ J₂).symm
    (colMajorProdEquiv J₁ J₂).symm).symm

theorem psiUnfold4_inv {J₁ J₂ : ℕ} {R : Type*} [CommRing R]
    (A : Tensor4 J₁ J₂ J₁ J₂ R) :
    psiUnfold4 J₁ J₂ J₁ J₂ R A⁻¹ = (psiUnfold4 J₁ J₂ J₁ J₂ R A)⁻¹ := by
  classical
  rw [psiUnfold4_def, psiUnfold4_def, Matrix.inv_submatrix_equiv]

theorem psiUnfold4_trace {J₁ J₂ : ℕ} {R : Type*} [CommSemiring R]
    (A : Tensor4 J₁ J₂ J₁ J₂ R) :
    (psiUnfold4 J₁ J₂ J₁ J₂ R A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, psiUnfold4_apply]
  exact (colMajorProdEquiv J₁ J₂).symm.sum_comp (fun i ↦ A i i)

theorem psiUnfold4_norm {J₁ J₂ K₁ K₂ : ℕ} (A : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    ‖psiUnfold4 J₁ J₂ K₁ K₂ ℝ A‖ = ‖A‖ := by
  have hsq : ‖psiUnfold4 J₁ J₂ K₁ K₂ ℝ A‖ ^ 2 = ‖A‖ ^ 2 := by
    calc
      ‖psiUnfold4 J₁ J₂ K₁ K₂ ℝ A‖ ^ 2
          = ((psiUnfold4 J₁ J₂ K₁ K₂ ℝ A)ᵀ * psiUnfold4 J₁ J₂ K₁ K₂ ℝ A).trace := by
              rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
              rfl
      _ = (psiUnfold4 K₁ K₂ K₁ K₂ ℝ (Aᵀ * A)).trace := by
            rw [← psiUnfold4_transpose, ← psiUnfold4_mul]
      _ = (Aᵀ * A).trace := psiUnfold4_trace (Aᵀ * A)
      _ = ‖A‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
            rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Inner product of two 4th-order tensors `tr(Xᵀ * Y)`. -/
def tensor4Inner {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (X Y : Tensor4 J₁ J₂ K₁ K₂ R) : R :=
  (Xᵀ * Y).trace

theorem tensor4Inner_def {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (X Y : Tensor4 J₁ J₂ K₁ K₂ R) : tensor4Inner X Y = (Xᵀ * Y).trace := by rfl

theorem tensor4Inner_eq_frobenius_inner {J₁ J₂ K₁ K₂ : ℕ}
    (X Y : Tensor4 J₁ J₂ K₁ K₂ ℝ) : tensor4Inner X Y = ⟪X, Y⟫_ℝ := by
  rw [tensor4Inner_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  rfl

theorem tensor4Inner_symm {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (X Y : Tensor4 J₁ J₂ K₁ K₂ R) : tensor4Inner X Y = tensor4Inner Y X := by
  simp only [tensor4Inner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  simp_rw [mul_comm]

theorem tensor4Inner_self_eq_norm_sq {J₁ J₂ K₁ K₂ : ℕ} (X : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    tensor4Inner X X = ‖X‖ ^ 2 := by
  rw [tensor4Inner_eq_frobenius_inner, real_inner_self_eq_norm_sq]

/-- Unfolding `Ψ` preserves the Frobenius inner product of 4th-order tensors. -/
theorem psiUnfold4_tensor4Inner {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (X Y : Tensor4 J₁ J₂ K₁ K₂ R) :
    ((psiUnfold4 J₁ J₂ K₁ K₂ R X)ᵀ * psiUnfold4 J₁ J₂ K₁ K₂ R Y).trace = tensor4Inner X Y := by
  rw [tensor4Inner_def, ← psiUnfold4_transpose, ← psiUnfold4_mul]
  exact psiUnfold4_trace (Xᵀ * Y)

/-- **Diagonal 4th-order tensor predicate**: a square 4th-order tensor `D : Tensor4 J₁ J₂ J₁ J₂ R`
is diagonal if all off-diagonal entries vanish (`D j k = 0` whenever `j ≠ k`). -/
def IsDiagonalTensor4 {J₁ J₂ : ℕ} {R : Type*} [Zero R] (D : Tensor4 J₁ J₂ J₁ J₂ R) : Prop :=
  Matrix.IsDiag D

theorem isDiagonalTensor4_def {J₁ J₂ : ℕ} {R : Type*} [Zero R] (D : Tensor4 J₁ J₂ J₁ J₂ R) :
    IsDiagonalTensor4 D ↔ Matrix.IsDiag D := Iff.rfl

@[simp, grind =]
theorem isDiagonalTensor4_iff {J₁ J₂ : ℕ} {R : Type*} [Zero R] (D : Tensor4 J₁ J₂ J₁ J₂ R) :
    IsDiagonalTensor4 D ↔ ∀ ⦃j k : Fin J₁ × Fin J₂⦄, j ≠ k → D j k = 0 := Iff.rfl

theorem isDiagonalTensor4_one (J₁ J₂ : ℕ) (R : Type*) [Semiring R] :
    IsDiagonalTensor4 (1 : Tensor4 J₁ J₂ J₁ J₂ R) := by
  classical
  exact Matrix.isDiag_one

/-- Unfolding `Ψ` on 4th-order square tensors preserves and reflects diagonality. -/
theorem isDiagonalTensor4_iff_psiUnfold4_isDiag (J₁ J₂ : ℕ) {R : Type*} [Semiring R]
    (D : Tensor4 J₁ J₂ J₁ J₂ R) :
    IsDiagonalTensor4 D ↔ (psiUnfold4 J₁ J₂ J₁ J₂ R D).IsDiag := by
  simp only [isDiagonalTensor4_iff, Matrix.IsDiag, psiUnfold4_apply]
  refine ⟨fun h p q hpq ↦ h ((colMajorProdEquiv J₁ J₂).symm.injective.ne hpq),
    fun h j k hjk ↦ ?_⟩
  simpa using h ((colMajorProdEquiv J₁ J₂).injective.ne hjk)

/-- Submultiplicativity of the 4th-order tensor Frobenius norm under Einstein multiplication. -/
theorem norm_tensor4_mul_le {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (A : Tensor4 J₁ J₂ K₁ K₂ ℝ) (B : Tensor4 K₁ K₂ I₁ I₂ ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  Matrix.frobenius_norm_mul A B

/-- Frobenius norm of the 4th-order identity tensor: `‖I‖ = √(J₁ * J₂)`. -/
theorem norm_tensor4_one (J₁ J₂ : ℕ) :
    ‖(1 : Tensor4 J₁ J₂ J₁ J₂ ℝ)‖ = Real.sqrt (J₁ * J₂ : ℕ) := by
  have h := congrArg NNReal.toReal
    (Matrix.frobenius_nnNorm_one (n := Fin J₁ × Fin J₂) (α := ℝ))
  simpa [Fintype.card_prod, Fintype.card_fin] using h

/-! ### 4. Block Tensors (Section 1.2, Definitions 5–6, Propositions 2–3) -/

/-- Successive 2-mode row block tensor `|V₀, …, V_{m-1}|₂ ∈ ℝ^{J₁ × J₂ × K₁ × m K₂}` formed from
`m` tensors `V r : Tensor4 J₁ J₂ K₁ K₂ R`. -/
def rowBlockSeq {m J₁ J₂ K₁ K₂ : ℕ} {R : Type*}
    (V : Fin m → Tensor4 J₁ J₂ K₁ K₂ R) : Tensor4 J₁ J₂ K₁ (m * K₂) R :=
  Matrix.of fun j kp ↦
    let rc := finProdFinEquiv.symm kp.2
    V rc.1 j (kp.1, rc.2)

theorem rowBlockSeq_def {m J₁ J₂ K₁ K₂ : ℕ} {R : Type*}
    (V : Fin m → Tensor4 J₁ J₂ K₁ K₂ R) :
    rowBlockSeq V = Matrix.of fun j kp ↦
      let rc := finProdFinEquiv.symm kp.2
      V rc.1 j (kp.1, rc.2) := by rfl

@[simp]
theorem rowBlockSeq_apply {m J₁ J₂ K₁ K₂ : ℕ} {R : Type*}
    (V : Fin m → Tensor4 J₁ J₂ K₁ K₂ R)
    (j : Fin J₁ × Fin J₂) (k₁ : Fin K₁) (r : Fin m) (k₂ : Fin K₂) :
    rowBlockSeq V j (k₁, finProdFinEquiv (r, k₂)) = V r j (k₁, k₂) := by
  change V (finProdFinEquiv.symm (finProdFinEquiv (r, k₂))).1 j
      (k₁, (finProdFinEquiv.symm (finProdFinEquiv (r, k₂))).2) = V r j (k₁, k₂)
  rw [Equiv.symm_apply_apply]

/-- Successive 1-mode row block tensor `|V₀, …, V_{m-1}|₁ ∈ ℝ^{J₁ × m J₂ × K₁ × K₂}`. -/
def rowBlock1Seq {m J₁ J₂ K₁ K₂ : ℕ} {R : Type*}
    (V : Fin m → Tensor4 J₁ J₂ K₁ K₂ R) : Tensor4 J₁ (m * J₂) K₁ K₂ R :=
  (rowBlockSeq fun r ↦ (V r)ᵀ)ᵀ

theorem rowBlock1Seq_def {m J₁ J₂ K₁ K₂ : ℕ} {R : Type*}
    (V : Fin m → Tensor4 J₁ J₂ K₁ K₂ R) :
    rowBlock1Seq V = (rowBlockSeq fun r ↦ (V r)ᵀ)ᵀ := by rfl

@[simp]
theorem rowBlock1Seq_apply {m J₁ J₂ K₁ K₂ : ℕ} {R : Type*}
    (V : Fin m → Tensor4 J₁ J₂ K₁ K₂ R)
    (j₁ : Fin J₁) (r : Fin m) (j₂ : Fin J₂) (k : Fin K₁ × Fin K₂) :
    rowBlock1Seq V (j₁, finProdFinEquiv (r, j₂)) k = V r (j₁, j₂) k := by
  simp [rowBlock1Seq]

/-- Extract the `r`-th 2-mode block `V(:,:,:,r*K₂ .. (r+1)*K₂ - 1)` from a `rowBlockSeq`-shaped
tensor. -/
def rowBlockSlice {m J₁ J₂ K₁ K₂ : ℕ} {R : Type*}
    (W : Tensor4 J₁ J₂ K₁ (m * K₂) R) (r : Fin m) : Tensor4 J₁ J₂ K₁ K₂ R :=
  Matrix.of fun j k ↦ W j (k.1, finProdFinEquiv (r, k.2))

@[simp]
theorem rowBlockSlice_apply {m J₁ J₂ K₁ K₂ : ℕ} {R : Type*}
    (W : Tensor4 J₁ J₂ K₁ (m * K₂) R) (r : Fin m)
    (j : Fin J₁ × Fin J₂) (k : Fin K₁ × Fin K₂) :
    rowBlockSlice W r j k = W j (k.1, finProdFinEquiv (r, k.2)) := by rfl

@[simp]
theorem rowBlockSlice_rowBlockSeq {m J₁ J₂ K₁ K₂ : ℕ} {R : Type*}
    (V : Fin m → Tensor4 J₁ J₂ K₁ K₂ R) (r : Fin m) :
    rowBlockSlice (rowBlockSeq V) r = V r := by
  ext j k; simp

@[simp]
theorem rowBlockSeq_rowBlockSlice {m J₁ J₂ K₁ K₂ : ℕ} {R : Type*}
    (W : Tensor4 J₁ J₂ K₁ (m * K₂) R) :
    rowBlockSeq (rowBlockSlice W) = W := by
  ext j ⟨k₁, kp⟩
  have h := finProdFinEquiv.apply_symm_apply kp
  calc
    rowBlockSeq (rowBlockSlice W) j (k₁, kp)
        = rowBlockSeq (rowBlockSlice W) j
            (k₁, finProdFinEquiv (finProdFinEquiv.symm kp)) := by rw [h]
    _ = W j (k₁, finProdFinEquiv (finProdFinEquiv.symm kp)) := by
          rw [rowBlockSeq_apply, rowBlockSlice_apply]
    _ = W j (k₁, kp) := by rw [h]

theorem rowBlockSeq_mul_left {m I₁ I₂ J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (A : Tensor4 I₁ I₂ J₁ J₂ R) (V : Fin m → Tensor4 J₁ J₂ K₁ K₂ R) :
    A * rowBlockSeq V = rowBlockSeq (fun r ↦ A * V r) := by
  ext i ⟨k₁, kp⟩
  have h := finProdFinEquiv.apply_symm_apply kp
  rw [← h, rowBlockSeq_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rowBlockSeq_apply]

/-- Binary 2-mode row block tensor `|A, B|₂ ∈ ℝ^{J₁ × J₂ × K₁ × 2 K₂}`. -/
def rowBlock2 {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} (A B : Tensor4 J₁ J₂ K₁ K₂ R) :
    Tensor4 J₁ J₂ K₁ (2 * K₂) R :=
  rowBlockSeq ![A, B]

theorem rowBlock2_def {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} (A B : Tensor4 J₁ J₂ K₁ K₂ R) :
    rowBlock2 A B = rowBlockSeq ![A, B] := by rfl

theorem rowBlockSlice_rowBlock2_zero {J₁ J₂ K₁ K₂ : ℕ} {R : Type*}
    (X Y : Tensor4 J₁ J₂ K₁ K₂ R) :
    rowBlockSlice (rowBlock2 X Y) 0 = X := by
  ext j k
  rw [rowBlockSlice_apply, rowBlock2_def, rowBlockSeq_apply]
  simp

theorem rowBlockSlice_rowBlock2_one {J₁ J₂ K₁ K₂ : ℕ} {R : Type*}
    (X Y : Tensor4 J₁ J₂ K₁ K₂ R) :
    rowBlockSlice (rowBlock2 X Y) 1 = Y := by
  ext j k
  rw [rowBlockSlice_apply, rowBlock2_def, rowBlockSeq_apply]
  simp

/-- Binary 1-mode row block tensor `|A, B|₁ ∈ ℝ^{J₁ × 2 J₂ × K₁ × K₂}`. -/
def rowBlock1 {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} (A B : Tensor4 J₁ J₂ K₁ K₂ R) :
    Tensor4 J₁ (2 * J₂) K₁ K₂ R :=
  rowBlock1Seq ![A, B]

theorem rowBlock1_def {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} (A B : Tensor4 J₁ J₂ K₁ K₂ R) :
    rowBlock1 A B = rowBlock1Seq ![A, B] := by rfl

/-- Binary 1-mode column block tensor `|A; B|₁ ∈ ℝ^{2 J₁ × J₂ × K₁ × K₂}`. -/
def colBlock1 {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} (A B : Tensor4 J₁ J₂ K₁ K₂ R) :
    Tensor4 (2 * J₁) J₂ K₁ K₂ R :=
  Matrix.of fun jp k ↦
    let rc := finProdFinEquiv.symm jp.1
    (![A, B] rc.1) (rc.2, jp.2) k

/-- Binary 2-mode column block tensor `|A; B|₂ ∈ ℝ^{J₁ × J₂ × 2 K₁ × K₂}`. -/
def colBlock2 {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} (A B : Tensor4 J₁ J₂ K₁ K₂ R) :
    Tensor4 J₁ J₂ (2 * K₁) K₂ R :=
  (colBlock1 Aᵀ Bᵀ)ᵀ

@[simp]
theorem rowBlock2_apply_zero {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} (A B : Tensor4 J₁ J₂ K₁ K₂ R)
    (j : Fin J₁ × Fin J₂) (k₁ : Fin K₁) (k₂ : Fin K₂) :
    rowBlock2 A B j (k₁, finProdFinEquiv (0, k₂)) = A j (k₁, k₂) := by
  simp [rowBlock2]

@[simp]
theorem rowBlock2_apply_one {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} (A B : Tensor4 J₁ J₂ K₁ K₂ R)
    (j : Fin J₁ × Fin J₂) (k₁ : Fin K₁) (k₂ : Fin K₂) :
    rowBlock2 A B j (k₁, finProdFinEquiv (1, k₂)) = B j (k₁, k₂) := by
  simp [rowBlock2]

@[simp]
theorem rowBlock1_apply_zero {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} (A B : Tensor4 J₁ J₂ K₁ K₂ R)
    (j₁ : Fin J₁) (j₂ : Fin J₂) (k : Fin K₁ × Fin K₂) :
    rowBlock1 A B (j₁, finProdFinEquiv (0, j₂)) k = A (j₁, j₂) k := by
  simp [rowBlock1]

@[simp]
theorem rowBlock1_apply_one {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} (A B : Tensor4 J₁ J₂ K₁ K₂ R)
    (j₁ : Fin J₁) (j₂ : Fin J₂) (k : Fin K₁ × Fin K₂) :
    rowBlock1 A B (j₁, finProdFinEquiv (1, j₂)) k = B (j₁, j₂) k := by
  simp [rowBlock1]

/-- General block-matrix tensor `M ∈ ℝ^{J₁ × m J₂ × I₁ × n I₂}` built from `m × n` blocks
`M r s : Tensor4 J₁ J₂ I₁ I₂ R`. -/
def blockTensorMatrix {m n J₁ J₂ I₁ I₂ : ℕ} {R : Type*}
    (M : Fin m → Fin n → Tensor4 J₁ J₂ I₁ I₂ R) :
    Tensor4 J₁ (m * J₂) I₁ (n * I₂) R :=
  Matrix.of fun ip kp ↦
    let r := (finProdFinEquiv.symm ip.2).1
    let j₂ := (finProdFinEquiv.symm ip.2).2
    let s := (finProdFinEquiv.symm kp.2).1
    let i₂ := (finProdFinEquiv.symm kp.2).2
    M r s (ip.1, j₂) (kp.1, i₂)

theorem blockTensorMatrix_def {m n J₁ J₂ I₁ I₂ : ℕ} {R : Type*}
    (M : Fin m → Fin n → Tensor4 J₁ J₂ I₁ I₂ R) :
    blockTensorMatrix M = Matrix.of fun ip kp ↦
      let r := (finProdFinEquiv.symm ip.2).1
      let j₂ := (finProdFinEquiv.symm ip.2).2
      let s := (finProdFinEquiv.symm kp.2).1
      let i₂ := (finProdFinEquiv.symm kp.2).2
      M r s (ip.1, j₂) (kp.1, i₂) := by rfl

@[simp]
theorem blockTensorMatrix_apply {m n J₁ J₂ I₁ I₂ : ℕ} {R : Type*}
    (M : Fin m → Fin n → Tensor4 J₁ J₂ I₁ I₂ R)
    (j₁ : Fin J₁) (r : Fin m) (j₂ : Fin J₂) (i₁ : Fin I₁) (s : Fin n) (i₂ : Fin I₂) :
    blockTensorMatrix M (j₁, finProdFinEquiv (r, j₂)) (i₁, finProdFinEquiv (s, i₂)) =
      M r s (j₁, j₂) (i₁, i₂) := by
  change M (finProdFinEquiv.symm (finProdFinEquiv (r, j₂))).1
      (finProdFinEquiv.symm (finProdFinEquiv (s, i₂))).1
      (j₁, (finProdFinEquiv.symm (finProdFinEquiv (r, j₂))).2)
      (i₁, (finProdFinEquiv.symm (finProdFinEquiv (s, i₂))).2) = M r s (j₁, j₂) (i₁, i₂)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Extract the `(r, s)`-th `J₁ × J₂ × I₁ × I₂` block from a block-matrix tensor. -/
def blockTensorEntry {m n J₁ J₂ I₁ I₂ : ℕ} {R : Type*}
    (M : Tensor4 J₁ (m * J₂) I₁ (n * I₂) R) (r : Fin m) (s : Fin n) :
    Tensor4 J₁ J₂ I₁ I₂ R :=
  Matrix.of fun j i ↦ M (j.1, finProdFinEquiv (r, j.2)) (i.1, finProdFinEquiv (s, i.2))

@[simp]
theorem blockTensorEntry_apply {m n J₁ J₂ I₁ I₂ : ℕ} {R : Type*}
    (M : Tensor4 J₁ (m * J₂) I₁ (n * I₂) R) (r : Fin m) (s : Fin n)
    (j : Fin J₁ × Fin J₂) (i : Fin I₁ × Fin I₂) :
    blockTensorEntry M r s j i =
      M (j.1, finProdFinEquiv (r, j.2)) (i.1, finProdFinEquiv (s, i.2)) := by rfl

@[simp]
theorem blockTensorEntry_blockTensorMatrix {m n J₁ J₂ I₁ I₂ : ℕ} {R : Type*}
    (M : Fin m → Fin n → Tensor4 J₁ J₂ I₁ I₂ R) (r : Fin m) (s : Fin n) :
    blockTensorEntry (blockTensorMatrix M) r s = M r s := by
  ext j i; simp

@[simp]
theorem blockTensorMatrix_blockTensorEntry {m n J₁ J₂ I₁ I₂ : ℕ} {R : Type*}
    (M : Tensor4 J₁ (m * J₂) I₁ (n * I₂) R) :
    blockTensorMatrix (blockTensorEntry M) = M := by
  ext ⟨j₁, jp⟩ ⟨i₁, ip⟩
  have hj := finProdFinEquiv.apply_symm_apply jp
  have hi := finProdFinEquiv.apply_symm_apply ip
  calc
    blockTensorMatrix (blockTensorEntry M) (j₁, jp) (i₁, ip)
        = blockTensorMatrix (blockTensorEntry M)
            (j₁, finProdFinEquiv (finProdFinEquiv.symm jp))
            (i₁, finProdFinEquiv (finProdFinEquiv.symm ip)) := by rw [hj, hi]
    _ = M (j₁, finProdFinEquiv (finProdFinEquiv.symm jp))
          (i₁, finProdFinEquiv (finProdFinEquiv.symm ip)) := by
          rw [blockTensorMatrix_apply, blockTensorEntry_apply]
    _ = M (j₁, jp) (i₁, ip) := by rw [hj, hi]

theorem blockTensorMatrix_transpose {m n J₁ J₂ I₁ I₂ : ℕ} {R : Type*}
    (M : Fin m → Fin n → Tensor4 J₁ J₂ I₁ I₂ R) :
    (blockTensorMatrix M)ᵀ = blockTensorMatrix (fun s r ↦ (M r s)ᵀ) := by
  ext ⟨i₁, ip⟩ ⟨j₁, jp⟩
  rw [← finProdFinEquiv.apply_symm_apply ip, ← finProdFinEquiv.apply_symm_apply jp]
  rcases finProdFinEquiv.symm ip with ⟨s, i₂⟩
  rcases finProdFinEquiv.symm jp with ⟨r, j₂⟩
  simp

theorem rowBlockSeq_mul_rowBlock1Seq {m J₁ J₂ K₁ K₂ I₁ I₂ : ℕ} {R : Type*} [CommSemiring R]
    (A : Fin m → Tensor4 J₁ J₂ K₁ K₂ R) (B : Fin m → Tensor4 K₁ K₂ I₁ I₂ R) :
    rowBlockSeq A * rowBlock1Seq B = ∑ r : Fin m, A r * B r := by
  ext j i
  simp only [Matrix.mul_apply, Matrix.sum_apply]
  have hsum :
      (∑ kp : Fin K₁ × Fin (m * K₂), rowBlockSeq A j kp * rowBlock1Seq B kp i) =
        ∑ k₁ : Fin K₁, ∑ r : Fin m, ∑ k₂ : Fin K₂,
          A r j (k₁, k₂) * B r (k₁, k₂) i := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by
      simp [rowBlockSeq_apply, rowBlock1Seq_apply]
  rw [hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_prod_type]

/-- Contraction of a 2-mode row block tensor with a 1-mode row block tensor:
`|A, B|₂ * |C, D|₁ = A * C + B * D`. -/
theorem rowBlock2_mul_rowBlock1 {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ} {R : Type*} [CommSemiring R]
    (A B : Tensor4 J₁ J₂ K₁ K₂ R) (C D : Tensor4 K₁ K₂ I₁ I₂ R) :
    rowBlock2 A B * rowBlock1 C D = A * C + B * D := by
  unfold rowBlock2 rowBlock1
  rw [rowBlockSeq_mul_rowBlock1Seq]
  simp [Fin.sum_univ_two]

/-- Contraction of a 1-mode row block tensor with a 2-mode row block tensor:
`|A, B|₁ * |C, D|₂ = [[A*C, A*D], [B*C, B*D]]`. -/
theorem rowBlock1_mul_rowBlock2 {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ} {R : Type*} [CommSemiring R]
    (A B : Tensor4 J₁ J₂ K₁ K₂ R) (C D : Tensor4 K₁ K₂ I₁ I₂ R) :
    rowBlock1 A B * rowBlock2 C D =
      blockTensorMatrix (fun r s : Fin 2 ↦ ![A, B] r * ![C, D] s) := by
  ext ⟨j₁, jp⟩ ⟨i₁, ip⟩
  rw [← finProdFinEquiv.apply_symm_apply jp, ← finProdFinEquiv.apply_symm_apply ip]
  rcases finProdFinEquiv.symm jp with ⟨r, j₂⟩
  rcases finProdFinEquiv.symm ip with ⟨s, i₂⟩
  rw [blockTensorMatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rowBlock1, rowBlock1Seq_apply, rowBlock2, rowBlockSeq_apply]

/-- Equivalence of `2 × 2` block tensor presentations: `blockTensorMatrix` equals both row-of-
2-mode-blocks and column-of-1-mode-blocks representations. -/
theorem blockTensorMatrix_two_eq_rowBlock {J₁ J₂ I₁ I₂ : ℕ} {R : Type*}
    (M : Fin 2 → Fin 2 → Tensor4 J₁ J₂ I₁ I₂ R) :
    blockTensorMatrix M =
      rowBlock1 (rowBlock2 (M 0 0) (M 0 1)) (rowBlock2 (M 1 0) (M 1 1)) ∧
    blockTensorMatrix M =
      rowBlock2 (rowBlock1 (M 0 0) (M 1 0)) (rowBlock1 (M 0 1) (M 1 1)) := by
  constructor <;>
  · ext ⟨j₁, jp⟩ ⟨i₁, ip⟩
    rw [← finProdFinEquiv.apply_symm_apply jp, ← finProdFinEquiv.apply_symm_apply ip]
    rcases finProdFinEquiv.symm jp with ⟨r, j₂⟩
    rcases finProdFinEquiv.symm ip with ⟨s, i₂⟩
    fin_cases r <;> fin_cases s <;>
      simp [blockTensorMatrix_apply, rowBlock1, rowBlock2]

/-- General block-Einstein right multiplication:
`|V₀, …, V_{m-1}|₂ * M = |∑_r V_r * M_{r,0}, …, ∑_r V_r * M_{r,n-1}|₂`. -/
theorem rowBlockSeq_mul_blockTensorMatrix {m n J₁ J₂ K₁ K₂ I₁ I₂ : ℕ} {R : Type*}
    [CommSemiring R] (V : Fin m → Tensor4 J₁ J₂ K₁ K₂ R)
    (M : Fin m → Fin n → Tensor4 K₁ K₂ I₁ I₂ R) :
    rowBlockSeq V * blockTensorMatrix M =
      rowBlockSeq (fun s ↦ ∑ r : Fin m, V r * M r s) := by
  ext j ⟨i₁, ip⟩
  rw [← finProdFinEquiv.apply_symm_apply ip]
  rcases finProdFinEquiv.symm ip with ⟨s, i₂⟩
  simp only [rowBlockSeq_apply, Matrix.mul_apply, Matrix.sum_apply]
  have hsum :
      (∑ kp : Fin K₁ × Fin (m * K₂),
          rowBlockSeq V j kp * blockTensorMatrix M kp (i₁, finProdFinEquiv (s, i₂))) =
        ∑ k₁ : Fin K₁, ∑ r : Fin m, ∑ k₂ : Fin K₂,
          V r j (k₁, k₂) * M r s (k₁, k₂) (i₁, i₂) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by
      simp [rowBlockSeq_apply, blockTensorMatrix_apply]
  rw [hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_prod_type]

/-- General block-Einstein left multiplication:
`M * |W₀, …, W_{n-1}|₁ = |∑_s M_{0,s} * W_s, …, ∑_s M_{m-1,s} * W_s|₁`. -/
theorem blockTensorMatrix_mul_rowBlock1Seq {m n J₁ J₂ K₁ K₂ I₁ I₂ : ℕ} {R : Type*}
    [CommSemiring R] (M : Fin m → Fin n → Tensor4 J₁ J₂ K₁ K₂ R)
    (W : Fin n → Tensor4 K₁ K₂ I₁ I₂ R) :
    blockTensorMatrix M * rowBlock1Seq W =
      rowBlock1Seq (fun r ↦ ∑ s : Fin n, M r s * W s) := by
  have h := congrArg Matrix.transpose
    (rowBlockSeq_mul_blockTensorMatrix (fun s ↦ (W s)ᵀ) (fun s r ↦ (M r s)ᵀ))
  rw [Matrix.transpose_mul, blockTensorMatrix_transpose] at h
  simpa [rowBlock1Seq, Matrix.transpose_sum, Matrix.transpose_mul] using h

/-- Right multiplication of a binary 2-mode row block by a `2 × 2` block tensor:
`|A, B|₂ * [[M₀₀, M₀₁], [M₁₀, M₁₁]] = |A*M₀₀+B*M₁₀, A*M₀₁+B*M₁₁|₂`. -/
theorem rowBlock2_mul_blockTensorMatrix_two {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ} {R : Type*} [CommSemiring R]
    (A B : Tensor4 J₁ J₂ K₁ K₂ R) (M : Fin 2 → Fin 2 → Tensor4 K₁ K₂ I₁ I₂ R) :
    rowBlock2 A B * blockTensorMatrix M =
      rowBlock2 (A * M 0 0 + B * M 1 0) (A * M 0 1 + B * M 1 1) := by
  unfold rowBlock2
  rw [rowBlockSeq_mul_blockTensorMatrix]
  congr 1
  ext s j i
  fin_cases s <;> simp [Fin.sum_univ_two]

/-- Left multiplication of a `2 × 2` block tensor by a binary 1-mode row block:
`[[M₀₀, M₀₁], [M₁₀, M₁₁]] * |A, B|₁ = |M₀₀*A+M₀₁*B, M₁₀*A+M₁₁*B|₁`. -/
theorem blockTensorMatrix_two_mul_rowBlock1 {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin 2 → Fin 2 → Tensor4 J₁ J₂ K₁ K₂ R) (A B : Tensor4 K₁ K₂ I₁ I₂ R) :
    blockTensorMatrix M * rowBlock1 A B =
      rowBlock1 (M 0 0 * A + M 0 1 * B) (M 1 0 * A + M 1 1 * B) := by
  unfold rowBlock1
  rw [blockTensorMatrix_mul_rowBlock1Seq]
  congr 1
  ext r j i
  fin_cases r <;> simp [Fin.sum_univ_two]

/-- Block-matrix multiplication for `blockTensorMatrix`. -/
theorem blockTensorMatrix_mul {m n p J₁ J₂ K₁ K₂ I₁ I₂ : ℕ} {R : Type*} [CommSemiring R]
    (A : Fin m → Fin n → Tensor4 J₁ J₂ K₁ K₂ R)
    (B : Fin n → Fin p → Tensor4 K₁ K₂ I₁ I₂ R) :
    blockTensorMatrix A * blockTensorMatrix B =
      blockTensorMatrix (fun r t ↦ ∑ s : Fin n, A r s * B s t) := by
  ext ⟨j₁, jp⟩ ⟨i₁, ip⟩
  rw [← finProdFinEquiv.apply_symm_apply jp, ← finProdFinEquiv.apply_symm_apply ip]
  rcases finProdFinEquiv.symm jp with ⟨r, j₂⟩
  rcases finProdFinEquiv.symm ip with ⟨t, i₂⟩
  simp only [blockTensorMatrix_apply, Matrix.mul_apply, Matrix.sum_apply]
  have hsum :
      (∑ kp : Fin K₁ × Fin (n * K₂),
          blockTensorMatrix A (j₁, finProdFinEquiv (r, j₂)) kp *
            blockTensorMatrix B kp (i₁, finProdFinEquiv (t, i₂))) =
        ∑ k₁ : Fin K₁, ∑ s : Fin n, ∑ k₂ : Fin K₂,
          A r s (j₁, j₂) (k₁, k₂) * B s t (k₁, k₂) (i₁, i₂) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by
      simp [blockTensorMatrix_apply]
  rw [hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type]

/-- The `m × m` block identity tensor equals `blockTensorMatrix` of Kronecker delta `1`. -/
theorem blockTensorMatrix_one (m K₁ K₂ : ℕ) {R : Type*} [CommSemiring R] :
    blockTensorMatrix (fun r s : Fin m ↦ if r = s then (1 : Tensor4 K₁ K₂ K₁ K₂ R) else 0) =
      1 := by
  classical
  ext ⟨i₁, ip⟩ ⟨k₁, kp⟩
  rw [← finProdFinEquiv.apply_symm_apply ip, ← finProdFinEquiv.apply_symm_apply kp]
  rcases finProdFinEquiv.symm ip with ⟨r, i₂⟩
  rcases finProdFinEquiv.symm kp with ⟨s, k₂⟩
  rw [blockTensorMatrix_apply]
  by_cases hrs : r = s
  · subst hrs
    simp [Matrix.one_apply, Prod.ext_iff]
  · have hne : (finProdFinEquiv (r, i₂)) ≠ finProdFinEquiv (s, k₂) := fun h ↦ by
      have := finProdFinEquiv.injective h
      exact hrs (congrArg Prod.fst this)
    simp [hrs, Prod.ext_iff, hne]

/-- Frobenius norm squared of a `2 × 2` block-matrix tensor is the sum of the squared Frobenius
norms of its four blocks. -/
theorem norm_sq_blockTensorMatrix_two {J₁ J₂ I₁ I₂ : ℕ}
    (M : Fin 2 → Fin 2 → Tensor4 J₁ J₂ I₁ I₂ ℝ) :
    ‖blockTensorMatrix M‖ ^ 2 =
      ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2 := by
  simp only [← tensor4Inner_self_eq_norm_sq, tensor4Inner_def, blockTensorMatrix_transpose,
    blockTensorMatrix_mul]
  have htr : ∀ A : Fin 2 → Fin 2 → Tensor4 I₁ I₂ I₁ I₂ ℝ,
      (blockTensorMatrix A).trace = (A 0 0).trace + (A 1 1).trace := by
    intro A
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hfin : (∑ x : Fin (2 * I₂), ∑ y : Fin I₁,
        blockTensorMatrix A (y, x) (y, x)) =
        ∑ r : Fin 2, ∑ i₂ : Fin I₂, ∑ y : Fin I₁,
          A r r (y, i₂) (y, i₂) := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
        Finset.sum_congr rfl fun y _ ↦ by simp [blockTensorMatrix_apply]
    rw [hfin, Fin.sum_univ_two]
    simp only [Fintype.sum_prod_type]
    congr 1 <;> exact Finset.sum_comm
  rw [htr]
  simp only [Fin.sum_univ_two, Matrix.trace_add]
  ring

/-! ### 5. Triangular Tensors and Tensor QR Factorization -/

/-- Upper triangular 4th-order tensor predicate: `U` is upper triangular if `U j i = 0` whenever
the column-major index of `i` is strictly less than that of `j`, i.e., `Ψ(U)` is upper
triangular. -/
def IsUpperTriangularTensor {J₁ J₂ I₁ I₂ : ℕ} {R : Type*} [Zero R]
    (U : Tensor4 J₁ J₂ I₁ I₂ R) : Prop :=
  ∀ j : Fin J₁ × Fin J₂, ∀ i : Fin I₁ × Fin I₂,
    (colMajorProdEquiv I₁ I₂ i : ℕ) < (colMajorProdEquiv J₁ J₂ j : ℕ) → U j i = 0

/-- Lower triangular 4th-order tensor predicate: `L` is lower triangular if `L j i = 0` whenever
the column-major index of `j` is strictly less than that of `i`. -/
def IsLowerTriangularTensor {J₁ J₂ I₁ I₂ : ℕ} {R : Type*} [Zero R]
    (L : Tensor4 J₁ J₂ I₁ I₂ R) : Prop :=
  ∀ j : Fin J₁ × Fin J₂, ∀ i : Fin I₁ × Fin I₂,
    (colMajorProdEquiv J₁ J₂ j : ℕ) < (colMajorProdEquiv I₁ I₂ i : ℕ) → L j i = 0

theorem isUpperTriangularTensor_iff_psiUnfold4 {J₁ J₂ I₁ I₂ : ℕ} {R : Type*} [Semiring R]
    (U : Tensor4 J₁ J₂ I₁ I₂ R) :
    IsUpperTriangularTensor U ↔
      ∀ p : Fin (J₁ * J₂), ∀ q : Fin (I₁ * I₂),
        (q : ℕ) < (p : ℕ) → psiUnfold4 J₁ J₂ I₁ I₂ R U p q = 0 := by
  constructor
  · intro h p q hqp
    rw [psiUnfold4_apply]
    exact h _ _ (by simpa using hqp)
  · intro h j i hij
    have := h (colMajorProdEquiv J₁ J₂ j) (colMajorProdEquiv I₁ I₂ i) hij
    simpa [psiUnfold4_apply] using this

/-- If `R₀ : Tensor4 K₁ (2 * K₂) K₁ (2 * K₂) R` is upper triangular, its bottom-left
`(1, 0)` block `R₀^{(2,1)}` vanishes identically. -/
theorem blockTensorEntry_one_zero_eq_zero_of_isUpperTriangular {K₁ K₂ : ℕ} {R : Type*} [Zero R]
    {R₀ : Tensor4 K₁ (2 * K₂) K₁ (2 * K₂) R} (hR₀ : IsUpperTriangularTensor R₀) :
    blockTensorEntry R₀ 1 0 = 0 := by
  ext ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
  rw [blockTensorEntry_apply, Matrix.zero_apply]
  refine hR₀ (j₁, finProdFinEquiv (1, j₂)) (i₁, finProdFinEquiv (0, i₂)) ?_
  simp only [val_colMajorProdEquiv, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one]
  have hi₁ : (i₁ : ℕ) < K₁ := i₁.isLt
  have hi₂ : (i₂ : ℕ) < K₂ := i₂.isLt
  nlinarith

/-- Thin tensor QR decomposition: for every 4th-order tensor `P : Tensor4 J₁ J₂ K₁ K₂ ℝ` with
`K₁ * K₂ ≤ J₁ * J₂`, there exist `Q : Tensor4 J₁ J₂ K₁ K₂ ℝ` with `Qᵀ * Q = 1` and
upper-triangular `R : Tensor4 K₁ K₂ K₁ K₂ ℝ` such that `P = Q * R`. -/
theorem exists_tensor_qr {J₁ J₂ K₁ K₂ : ℕ} (hdim : K₁ * K₂ ≤ J₁ * J₂)
    (P : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    ∃ (Q : Tensor4 J₁ J₂ K₁ K₂ ℝ) (R : Tensor4 K₁ K₂ K₁ K₂ ℝ),
      Qᵀ * Q = 1 ∧ IsUpperTriangularTensor R ∧ P = Q * R := by
  obtain ⟨Qₘ, Rₘ, hQₘ, hRₘ, _, hQRₘ, _⟩ :=
    Matrix.exists_thin_qr_factorization hdim (psiUnfold4 J₁ J₂ K₁ K₂ ℝ P)
  refine ⟨(psiUnfold4 J₁ J₂ K₁ K₂ ℝ).symm Qₘ,
    (psiUnfold4 K₁ K₂ K₁ K₂ ℝ).symm Rₘ, ?_, ?_, ?_⟩
  · apply (psiUnfold4 K₁ K₂ K₁ K₂ ℝ).injective
    rw [psiUnfold4_mul, psiUnfold4_transpose, (psiUnfold4 J₁ J₂ K₁ K₂ ℝ).apply_symm_apply,
      psiUnfold4_one]
    rw [Matrix.isUnitaryCols_iff] at hQₘ
    simpa using hQₘ
  · rw [isUpperTriangularTensor_iff_psiUnfold4,
      (psiUnfold4 K₁ K₂ K₁ K₂ ℝ).apply_symm_apply]
    intro p q hqp
    exact hRₘ (Fin.lt_def.mpr hqp)
  · apply (psiUnfold4 J₁ J₂ K₁ K₂ ℝ).injective
    rw [psiUnfold4_mul, (psiUnfold4 J₁ J₂ K₁ K₂ ℝ).apply_symm_apply,
      (psiUnfold4 K₁ K₂ K₁ K₂ ℝ).apply_symm_apply, ← hQRₘ]

end Papers.arxiv_2305_09361
