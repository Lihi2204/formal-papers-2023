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

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import Papers.arxiv_2302_03160.Defs

/-!
# Tensor Product Stretching Maps and Their Algebraic Properties

This module formalizes Section 3 (Example `ex:ex_1`) and Section 4 (up to the permutation
proposition) of Vyacheslav Futorny, Mikhail Neklyudov, and Kaiming Zhao,
*Stretching maps for tensors* (`arXiv:2302.03160`):

1. **Canonical tensor-product stretching function `F_{TP}` (`tpMap`)**: built directly on
   `Matrix.colMajorEquiv` (`PaperLib.LinearAlgebra.TensorProduct.OuterProduct`), establishing
   rectangular index sets `rectSet n` (`rectSetEquiv n`), dot-product weight representation
   `tpMap_eq_dotProductMap` (`tpWeights n`), injectivity, exact image `{0, ..., ∏ s, n s - 1}`,
   and collapse of convolution `convMul` to standard matrix multiplication.
2. **Tensor product map `\rho_{n_1, ..., n_l}` (`tensorProductMap`) and vector map
   `\rho^0_{n_1, ..., n_l}` (`vecTensorProductMap`)**: constructed on canonical indexed tensor
   products `⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R` (`PiTensorProduct`), identified
   with the restricted stretching maps `restrictedStretchingMap (tpMap n)` and
   `restrictedVecStretchingMap (tpMap n)`, together with matrix-unit expansion
   `tensorProductMap_eq_sum_single` and pure-tensor vector evaluation
   `vecTensorProductMap_tprod_apply`.
3. **Homomorphism and algebra isomorphism properties**: `tensorProductMap_convMul`,
   `vecTensorProductMap_convAction`, `tensorHyperdet_convMul` (Corollary `cor:ProductRule_1`),
   and `tensorProductMap_tprod_mul`, `tensorProductMap_tprod_one`, `tensorProductMapEquiv`,
   `tensorProductAlgEquiv`, `tensorProductMap_bijective`, together with scoped `Semiring`/`Ring`
   and `Algebra R` instances on `⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R`, associativity
   (`tensorConvMul_assoc`), two-sided identity (`tensorConvMul_tprod_one_left`,
   `tensorConvMul_tprod_one_right`), and bilinearity (`tensorConvMul_add_left`,
   `tensorConvMul_add_right`, `tensorConvMul_smul_left`, `tensorConvMul_smul_right`) of
   `tensorConvMul` (Corollary `cor:RhoProperties`).
4. **Transpose `\star`, similarity invariance, stretching example `I_k \otimes A`, and
   coordinate-mode permutation `R_\sigma`**: `transpose_tensorProductMap`,
   `isSimilar_tensorProductMap_tprod` (Corollary `cor:RhoProperties-star`),
   `tensorProductMap_one_tmul`, `tensorProductMap_one_tmul_block`,
   `tensorProductMap_one_tmul_algHom`, `permTensorProductMap_tprod`,
   `permTensorProductMap_rev_tprod`, `permTensorProductMap_comp`,
   `permTensorProductMap_const_comp`, `permTensorProductMap_inv`,
   `permTensorProductMap_eq_permOp_of_dim_eq`, `permOp_eq_permTensorProductMap_of_dim_eq`,
   `permTensorProductMap_single`, `permTensorProductMap_bijective`,
   `permTensorProductMap_isometry`, non-degenerate witnesses
   `isSimilar_tensorProductMap_tprod_witness` and `permTensorProductMap_witness`, and
   counterexamples for the two index-order slips in Section 4.

## Main declarations

* `Papers.«arxiv-2302.03160».rectIndex`, `Papers.«arxiv-2302.03160».rectSet`,
  `Papers.«arxiv-2302.03160».rectSetEquiv`, `Papers.«arxiv-2302.03160».tpMap`,
  `Papers.«arxiv-2302.03160».tpWeights`, `Papers.«arxiv-2302.03160».tpMap_eq_dotProductMap`,
  `Papers.«arxiv-2302.03160».tpMap_injective`, `Papers.«arxiv-2302.03160».tpMap_mem_range_iff`:
  rectangular multi-index type, rectangular subset of `\mathbb{Z}^l`, and canonical
  tensor-product stretching map `F_{TP}`.
* `Papers.«arxiv-2302.03160».tensorMatEquiv`, `Papers.«arxiv-2302.03160».tensorProductMap`,
  `Papers.«arxiv-2302.03160».tensorProductMapEquiv`,
  `Papers.«arxiv-2302.03160».tensorProductMap_eq_sum_single`,
  `Papers.«arxiv-2302.03160».vecTensorProductMap`,
  `Papers.«arxiv-2302.03160».vecTensorProductMap_tprod_apply`: canonical tensor-product stretching
  maps.
* `Papers.«arxiv-2302.03160».tensorProductMap_convMul`,
  `Papers.«arxiv-2302.03160».vecTensorProductMap_convAction`,
  `Papers.«arxiv-2302.03160».tensorHyperdet_convMul`: Corollary `cor:ProductRule_1`.
* `Papers.«arxiv-2302.03160».tensorMatEquiv_tensorConvMul_apply`,
  `Papers.«arxiv-2302.03160».tensorProductMap_tprod_mul`,
  `Papers.«arxiv-2302.03160».tensorProductMap_tprod_one`,
  `Papers.«arxiv-2302.03160».tensorProductAlgEquiv`,
  `Papers.«arxiv-2302.03160».tensorProductMap_bijective`,
  `Papers.«arxiv-2302.03160».tensorConvMul_assoc`,
  `Papers.«arxiv-2302.03160».tensorConvMul_tprod_one_left`,
  `Papers.«arxiv-2302.03160».tensorConvMul_tprod_one_right`,
  `Papers.«arxiv-2302.03160».tensorConvMul_add_left`,
  `Papers.«arxiv-2302.03160».tensorConvMul_add_right`,
  `Papers.«arxiv-2302.03160».tensorConvMul_smul_left`,
  `Papers.«arxiv-2302.03160».tensorConvMul_smul_right`: Corollary `cor:RhoProperties`.
* `Papers.«arxiv-2302.03160».transpose_tensorProductMap`,
  `Papers.«arxiv-2302.03160».isSimilar_tensorProductMap_tprod`,
  `Papers.«arxiv-2302.03160».isSimilar_tensorProductMap_tprod_witness`:
  Corollary `cor:RhoProperties-star`.
* `Papers.«arxiv-2302.03160».tensorProductMap_one_tmul`,
  `Papers.«arxiv-2302.03160».tensorProductMap_one_tmul_block`,
  `Papers.«arxiv-2302.03160».tensorProductMap_one_tmul_algHom`,
  `Papers.«arxiv-2302.03160».permTensorProductMap`,
  `Papers.«arxiv-2302.03160».permTensorProductMap_tprod`,
  `Papers.«arxiv-2302.03160».permTensorProductMap_rev_tprod`,
  `Papers.«arxiv-2302.03160».permTensorProductMap_comp`,
  `Papers.«arxiv-2302.03160».permTensorProductMap_const_comp`,
  `Papers.«arxiv-2302.03160».permTensorProductMap_inv`,
  `Papers.«arxiv-2302.03160».permTensorProductMap_eq_permOp_of_dim_eq`,
  `Papers.«arxiv-2302.03160».permOp_eq_permTensorProductMap_of_dim_eq`,
  `Papers.«arxiv-2302.03160».permTensorProductMap_single`,
  `Papers.«arxiv-2302.03160».permTensorProductMap_bijective`,
  `Papers.«arxiv-2302.03160».permTensorProductMap_isometry`,
  `Papers.«arxiv-2302.03160».permTensorProductMap_witness`: stretching example and
  mode-permutation operators `R_\sigma`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.03160`):
* Section 3, `\label{ex:ex_1}` and Remark: `rectIndex`, `rectSet`, `rectSetEquiv`, `tpMap`,
  `tpWeights`, `tpMap_eq_dotProductMap`, `tpMap_injective`, `tpMap_mem_range_iff`,
  `convMul_tpMap_eq_mul`.
* Section 4: `\rho_{n_1, ..., n_l}` and `\rho^0_{n_1, ..., n_l}` (`tensorProductMap`,
  `tensorProductMap_eq_sum_single`, `vecTensorProductMap`, `vecTensorProductMap_tprod_apply`),
  `\label{cor:ProductRule_1}` (`tensorProductMap_convMul`, `vecTensorProductMap_convAction`,
  `tensorHyperdet_convMul`), `\label{cor:RhoProperties}` (`tensorMatEquiv_tensorConvMul_apply`,
  `tensorProductMap_tprod_mul`, `tensorProductMap_tprod_one`, `tensorProductMapEquiv`,
  `tensorProductAlgEquiv`, `tensorProductMap_bijective`, `tensorConvMul_assoc`,
  `tensorConvMul_tprod_one_left`, `tensorConvMul_tprod_one_right`, `tensorConvMul_add_left`,
  `tensorConvMul_add_right`, `tensorConvMul_smul_left`, `tensorConvMul_smul_right`),
  `\label{cor:RhoProperties-star}` (`transpose_tensorProductMap`,
  `isSimilar_tensorProductMap_tprod`), stretching example (`tensorProductMap_one_tmul`,
  `tensorProductMap_one_tmul_block`, `tensorProductMap_one_tmul_algHom`), and Proposition on
  `R_\sigma` (`permTensorProductMap_tprod`, `permTensorProductMap_rev_tprod`,
  `permTensorProductMap_comp`, `permTensorProductMap_const_comp`, `permTensorProductMap_inv`,
  `permTensorProductMap_eq_permOp_of_dim_eq`, `permOp_eq_permTensorProductMap_of_dim_eq`,
  `permTensorProductMap_single`, `permTensorProductMap_bijective`,
  `permTensorProductMap_isometry`).

## Formalization notes

1. In Corollary `cor:RhoProperties-star`(a), the paper writes
   `(\rho_{n_1, ..., n_l}(T))^t = \rho_{n_l, ..., n_1}(\star T)`, reversing the dimension tuple
   even though `(\star T)_{i,j} = T_{j,i}` preserves `(n_1, ..., n_l)`; see
   `transpose_tensorProductMap` and `erratum_transpose_tensorProductMap_reverse_false`.
2. In the Proposition on `R_\sigma`, the paper writes
   `R_\sigma(\rho_{n_1, ..., n_l}(B_1 \otimes ... \otimes B_l))` equals
   `\rho_{n_{\sigma(1)}, ..., n_{\sigma(l)}}(B_{\sigma(1)} \otimes ... \otimes B_{\sigma(l)})`,
   which holds up to similarity (and on the nose when `n_{\sigma(s)} = n_s`) but fails as an
   exact matrix equality in general when the dimensions `n_s` differ; see
   `permTensorProductMap_tprod`, `isSimilar_permTensorProductMap_of_dim_eq`, and
   `erratum_permTensorProductMap_unequalDims_false`.
-/

@[expose] public section

namespace Papers.arxiv_2302_03160

open scoped Matrix TensorProduct Kronecker

/-! ### 1. Rectangular index sets and the canonical `F_{TP}` map (Example `ex:ex_1`) -/

section CanonicalTPMap

/-- The finite rectangular multi-index type `\prod_{s=1}^l {0, ..., n_s - 1}`. -/
abbrev rectIndex {l : ℕ} (n : Fin l → ℕ) : Type :=
  (s : Fin l) → Fin (n s)

/-- The rectangular subset `\mathbb{A} = \prod_{s=1}^l ([0, n_s - 1] \cap \mathbb{Z}) \subset
\mathbb{Z}^l`. -/
def rectSet {l : ℕ} (n : Fin l → ℕ) : Set (Fin l → ℤ) :=
  { i | ∀ s, 0 ≤ i s ∧ i s < (n s : ℤ) }

/-- Canonical bijection between `rectSet n` and `rectIndex n`. -/
def rectSetEquiv {l : ℕ} (n : Fin l → ℕ) : rectSet n ≃ rectIndex n where
  toFun x s := ⟨(x.1 s).toNat, by
    have h0 := (x.2 s).1
    have h1 := (x.2 s).2
    omega⟩
  invFun i := ⟨fun s ↦ (i s : ℤ), fun s ↦ ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (i s).2⟩⟩
  left_inv x := Subtype.ext (funext fun s ↦ Int.toNat_of_nonneg (x.2 s).1)
  right_inv i := funext fun s ↦ Fin.ext (Int.toNat_natCast (i s))

/-- Dependent pair of square matrices of sizes `n₀` and `n₁` indexed by `Fin 2`. -/
def twoMat {n₀ n₁ : ℕ} {R : Type*}
    (A : Matrix (Fin n₀) (Fin n₀) R) (B : Matrix (Fin n₁) (Fin n₁) R) :
    ∀ s : Fin 2, Matrix (Fin (![n₀, n₁] s)) (Fin (![n₀, n₁] s)) R
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B

@[simp]
theorem twoMat_zero {n₀ n₁ : ℕ} {R : Type*}
    (A : Matrix (Fin n₀) (Fin n₀) R) (B : Matrix (Fin n₁) (Fin n₁) R) :
    twoMat A B 0 = A :=
  rfl

@[simp]
theorem twoMat_one {n₀ n₁ : ℕ} {R : Type*}
    (A : Matrix (Fin n₀) (Fin n₀) R) (B : Matrix (Fin n₁) (Fin n₁) R) :
    twoMat A B 1 = B :=
  rfl

/-- Dependent pair of indices `(i₀, i₁) : rectIndex ![n₀, n₁]`. -/
def twoIdx {n₀ n₁ : ℕ} (i₀ : Fin n₀) (i₁ : Fin n₁) : rectIndex ![n₀, n₁]
  | ⟨0, _⟩ => i₀
  | ⟨1, _⟩ => i₁

@[simp]
theorem twoIdx_zero {n₀ n₁ : ℕ} (i₀ : Fin n₀) (i₁ : Fin n₁) : twoIdx i₀ i₁ 0 = i₀ :=
  rfl

@[simp]
theorem twoIdx_one {n₀ n₁ : ℕ} (i₀ : Fin n₀) (i₁ : Fin n₁) : twoIdx i₀ i₁ 1 = i₁ :=
  rfl

/-- The canonical tensor-product stretching function `F_{TP} : \mathbb{A} \to \mathbb{Z}`
defined via reverse-colexicographic (`Matrix.colMajorEquiv`) indexing
`F_{TP}(i) = i_0 + n_0 i_1 + n_0 n_1 i_2 + ... + n_0 ... n_{l-2} i_{l-1}`. -/
def tpMap {l : ℕ} (n : Fin l → ℕ) (i : rectIndex n) : ℤ :=
  (Matrix.colMajorEquiv n i : ℤ)

/-- Explicit dot-product formula `F_{TP}(i) = \sum_k i_k \prod_{j < k} n_j`. -/
theorem tpMap_apply {l : ℕ} (n : Fin l → ℕ) (i : rectIndex n) :
    tpMap n i =
      ∑ k : Fin l, (i k : ℤ) * ∏ j : Fin k, (n (Fin.castLE k.is_lt.le j) : ℤ) := by
  simp [tpMap, Matrix.val_colMajorEquiv]

/-- The mixed-radix weight tuple `\overline{k} = (1, n_0, n_0 n_1, \dots, n_0 \dots n_{l-2})`
in `\mathbb{Z}^l` defining `F_{TP}(i) = \overline{k} \cdot i` (Example `ex:ex_1`). -/
def tpWeights {l : ℕ} (n : Fin l → ℕ) : Fin l → ℤ :=
  fun k ↦ ∏ j : Fin k, (n (Fin.castLE k.is_lt.le j) : ℤ)

/-- `tpMap n` coincides with the integer dot-product map `dotProductMap (tpWeights n)`
(Example `ex:ex_1`). -/
theorem tpMap_eq_dotProductMap {l : ℕ} (n : Fin l → ℕ) (i : rectIndex n) :
    tpMap n i = dotProductMap (tpWeights n) (fun s ↦ (i s : ℤ)) := by
  rw [tpMap_apply, dotProductMap_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tpWeights, mul_comm]

/-- `tpMap n` is injective on `rectIndex n` (Example `ex:ex_1`). -/
theorem tpMap_injective {l : ℕ} (n : Fin l → ℕ) : Function.Injective (tpMap n) :=
  fun _ _ h ↦ (Matrix.colMajorEquiv n).injective (Fin.ext (Nat.cast_injective h))

/-- The range of `tpMap n` is `{0, 1, ..., \prod_s n_s - 1}` (Example `ex:ex_1`). -/
theorem tpMap_mem_range_iff {l : ℕ} (n : Fin l → ℕ) (a : ℤ) :
    a ∈ Set.range (tpMap n) ↔ 0 ≤ a ∧ a < (∏ s, n s : ℕ) := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (Matrix.colMajorEquiv n i).2⟩
  · rintro ⟨ha0, halt⟩
    lift a to ℕ using ha0
    have ha' : a < ∏ s, n s := Nat.cast_lt.mp halt
    refine ⟨(Matrix.colMajorEquiv n).symm ⟨a, ha'⟩, ?_⟩
    simp [tpMap]

/-- Canonical bijection between `Set.range (tpMap n)` and `Fin (\prod_s n_s)`. -/
noncomputable def tpRangeEquiv {l : ℕ} (n : Fin l → ℕ) :
    ↥(Set.range (tpMap n)) ≃ Fin (∏ s, n s) :=
  (Equiv.ofInjective (tpMap n) (tpMap_injective n)).symm.trans (Matrix.colMajorEquiv n)

@[simp]
theorem tpRangeEquiv_apply {l : ℕ} (n : Fin l → ℕ) (i : rectIndex n) :
    tpRangeEquiv n ⟨tpMap n i, ⟨i, rfl⟩⟩ = Matrix.colMajorEquiv n i := by
  simp [tpRangeEquiv]

@[simp]
theorem tpRangeEquiv_symm_apply {l : ℕ} (n : Fin l → ℕ) (I : Fin (∏ s, n s)) :
    ((tpRangeEquiv n).symm I).1 = tpMap n ((Matrix.colMajorEquiv n).symm I) := by
  simp [tpRangeEquiv]

/-- Because `tpMap n` is injective, convolution multiplication `convMul (tpMap n)` coincides
with ordinary matrix multiplication on `Matrix (rectIndex n) (rectIndex n) R`. -/
theorem convMul_tpMap_eq_mul {l : ℕ} (n : Fin l → ℕ) {R : Type*} [NonUnitalSemiring R]
    (T₁ T₂ : Matrix (rectIndex n) (rectIndex n) R) :
    convMul (tpMap n) T₁ T₂ = T₁ * T₂ := by
  ext i j
  rw [convMul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single m]
  · simp
  · intro q _ hqm
    have hne : tpMap n m ≠ tpMap n q := fun h ↦ hqm ((tpMap_injective n) h).symm
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ m))

/-- Because `tpMap n` is injective, `convAction (tpMap n)` coincides with ordinary matrix-vector
multiplication `Matrix.mulVec`. -/
theorem convAction_tpMap_eq_mulVec {l : ℕ} (n : Fin l → ℕ) {R : Type*} [NonUnitalSemiring R]
    (T : Matrix (rectIndex n) (rectIndex n) R) (x : rectIndex n → R) :
    convAction (tpMap n) T x = T *ᵥ x := by
  ext i
  rw [convAction_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single m]
  · simp
  · intro q _ hqm
    have hne : tpMap n m ≠ tpMap n q := fun h ↦ hqm ((tpMap_injective n) h).symm
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ m))

/-- Under `tpMap n`, the identity matrix is a two-sided identity for `convMul (tpMap n)`
(Remark following Example `ex:ex_1`). -/
theorem convMul_tpMap_one {l : ℕ} (n : Fin l → ℕ) {R : Type*} [Semiring R]
    (T : Matrix (rectIndex n) (rectIndex n) R) :
    convMul (tpMap n) T 1 = T ∧ convMul (tpMap n) 1 T = T :=
  ⟨convMul_one_eq_of_injective (tpMap_injective n) T,
    one_convMul_eq_of_injective (tpMap_injective n) T⟩

end CanonicalTPMap

/-! ### 2. Tensor product maps `\rho_{n_1, ..., n_l}` and `\rho^0_{n_1, ..., n_l}` -/

section TensorProductMaps

/-- Uncurrying `R`-linear equivalence `Matrix (Fin m) (Fin m) R ≃ₗ[R] (Fin m × Fin m → R)`. -/
def matEntryEquiv (m : ℕ) (R : Type*) [CommSemiring R] :
    Matrix (Fin m) (Fin m) R ≃ₗ[R] (Fin m × Fin m → R) where
  toFun A p := A p.1 p.2
  invFun f i j := f (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Currying `R`-linear equivalence `((∀ s, Fin (n s) × Fin (n s)) → R) ≃ₗ[R]
Matrix (rectIndex n) (rectIndex n) R`. -/
def piPairToRectMatEquiv {l : ℕ} (n : Fin l → ℕ) (R : Type*) [CommSemiring R] :
    ((∀ s : Fin l, Fin (n s) × Fin (n s)) → R) ≃ₗ[R]
      Matrix (rectIndex n) (rectIndex n) R where
  toFun g i j := g (fun s ↦ (i s, j s))
  invFun T p := T (fun s ↦ (p s).1) (fun s ↦ (p s).2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical `R`-linear equivalence identifying `\bigotimes_{s=1}^l \mathrm{Mat}(n_s)` with
`\mathrm{Mat}(\mathbb{A})` (`Matrix (rectIndex n) (rectIndex n) R`), sending a pure tensor
`\bigotimes_s A_s` to `Matrix.modeKronOp A` (`T_{i,j} = \prod_s A_s(i_s, j_s)`). -/
noncomputable def tensorMatEquiv {l : ℕ} (n : Fin l → ℕ) (R : Type*) [CommSemiring R] :
    (⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) ≃ₗ[R]
      Matrix (rectIndex n) (rectIndex n) R :=
  ((PiTensorProduct.congr fun s ↦ matEntryEquiv (n s) R).trans
    (PiTensorProduct.piFunEquiv (R := R) (fun s : Fin l ↦ Fin (n s) × Fin (n s)))).trans
    (piPairToRectMatEquiv n R)

/-- On a pure tensor `\bigotimes_s A_s`, `tensorMatEquiv` produces `Matrix.modeKronOp A`. -/
@[simp]
theorem tensorMatEquiv_tprod {l : ℕ} (n : Fin l → ℕ) (R : Type*) [CommSemiring R]
    (A : ∀ s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    tensorMatEquiv n R (⨂ₜ[R] s, A s) = Matrix.modeKronOp A := by
  ext i j
  change (PiTensorProduct.piFunEquiv (R := R) (fun s : Fin l ↦ Fin (n s) × Fin (n s))
      (PiTensorProduct.congr (fun s ↦ matEntryEquiv (n s) R) (⨂ₜ[R] s, A s)))
      (fun s ↦ (i s, j s)) = Matrix.modeKronOp A i j
  rw [PiTensorProduct.congr_tprod, PiTensorProduct.piFunEquiv_tprod_apply]
  rfl

/-- Canonical `R`-linear equivalence identifying `\bigotimes_{s=1}^l R^{n_s}` with
`R^{\mathbb{A}}` (`rectIndex n → R`), sending `\bigotimes_s v_s` to
`i \mapsto \prod_s v_s(i_s)`. -/
noncomputable def tensorVecEquiv {l : ℕ} (n : Fin l → ℕ) (R : Type*) [CommSemiring R] :
    (⨂[R] s : Fin l, (Fin (n s) → R)) ≃ₗ[R] (rectIndex n → R) :=
  PiTensorProduct.piFunEquiv (R := R) (fun s : Fin l ↦ Fin (n s))

/-- On a pure tensor `\bigotimes_s v_s`, `tensorVecEquiv` evaluates pointwise as
`\prod_s v_s(i_s)`. -/
@[simp]
theorem tensorVecEquiv_tprod_apply {l : ℕ} (n : Fin l → ℕ) (R : Type*) [CommSemiring R]
    (v : ∀ s : Fin l, Fin (n s) → R) (i : rectIndex n) :
    tensorVecEquiv n R (⨂ₜ[R] s, v s) i = ∏ s, v s (i s) := by
  simp [tensorVecEquiv, PiTensorProduct.piFunEquiv_tprod_apply]

/-- Reindexing equivalence between `Matrix (rectIndex n) (rectIndex n) R` and
`Matrix (Fin (\prod_s n_s)) (Fin (\prod_s n_s)) R` along `Matrix.colMajorEquiv n`. -/
def rectMatReindexEquiv {l : ℕ} (n : Fin l → ℕ) (R : Type*) [CommSemiring R] :
    Matrix (rectIndex n) (rectIndex n) R ≃ₗ[R]
      Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R where
  toFun T := T.reindex (Matrix.colMajorEquiv n) (Matrix.colMajorEquiv n)
  invFun M := M.reindex (Matrix.colMajorEquiv n).symm (Matrix.colMajorEquiv n).symm
  left_inv T := by ext i j; simp
  right_inv M := by ext I J; simp
  map_add' _ _ := by ext I J; simp
  map_smul' _ _ := by ext I J; simp

/-- The tensor product map `\rho_{n_1, ..., n_l} : \bigotimes_{s=1}^l \mathrm{Mat}(n_s) \simeqₗ[R]
\mathrm{Mat}(n_1 n_2 ... n_l)` as an `R`-linear equivalence. -/
noncomputable def tensorProductMapEquiv {l : ℕ} (n : Fin l → ℕ) (R : Type*) [CommSemiring R] :
    (⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) ≃ₗ[R]
      Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R :=
  (tensorMatEquiv n R).trans (rectMatReindexEquiv n R)

/-- The tensor product map `\rho_{n_1, ..., n_l} : \bigotimes_{s=1}^l \mathrm{Mat}(n_s) \toₗ[R]
\mathrm{Mat}(n_1 n_2 ... n_l)`. -/
noncomputable def tensorProductMap {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R] :
    (⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) →ₗ[R]
      Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R :=
  (tensorProductMapEquiv n R).toLinearMap

/-- Entrywise evaluation of `tensorProductMap` at `(I, J)`. -/
theorem tensorProductMap_apply {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (T : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R)
    (I J : Fin (∏ s, n s)) :
    tensorProductMap n T I J =
      tensorMatEquiv n R T ((Matrix.colMajorEquiv n).symm I) ((Matrix.colMajorEquiv n).symm J) :=
  rfl

/-- Explicit pure-tensor formula for `\rho_{n_1, ..., n_l}(A_1 \otimes ... \otimes A_l)`:
its `(I, J)`-entry is `\prod_s A_s(i_s, j_s)` where `I = F_{TP}(i)` and `J = F_{TP}(j)`. -/
theorem tensorProductMap_tprod_apply {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (A : ∀ s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) (I J : Fin (∏ s, n s)) :
    tensorProductMap n (⨂ₜ[R] s, A s) I J =
      ∏ s, A s ((Matrix.colMajorEquiv n).symm I s) ((Matrix.colMajorEquiv n).symm J s) := by
  simp [tensorProductMap_apply]

/-- Expansion of `\rho_{n_1, ..., n_l}(T)` in the matrix-unit basis `Matrix.single`. -/
theorem tensorProductMap_eq_sum_single {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (T : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    tensorProductMap n T =
      ∑ i : rectIndex n, ∑ j : rectIndex n,
        tensorMatEquiv n R T i j •
          Matrix.single (Matrix.colMajorEquiv n i) (Matrix.colMajorEquiv n j) (1 : R) := by
  ext I J
  simp only [tensorProductMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  let i₀ := (Matrix.colMajorEquiv n).symm I
  let j₀ := (Matrix.colMajorEquiv n).symm J
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp [i₀, j₀]
    · intro j _ hj
      have hne : Matrix.colMajorEquiv n j ≠ J :=
        fun h ↦ hj ((Matrix.colMajorEquiv n).symm_apply_eq.mpr h.symm).symm
      simp [hne]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j₀))
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : Matrix.colMajorEquiv n i ≠ I :=
      fun h ↦ hi ((Matrix.colMajorEquiv n).symm_apply_eq.mpr h.symm).symm
    simp [hne]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i₀))

/-- Identification `\rho_{n_1, ..., n_l}(T) = \rho_{TP}^f(T)` between `tensorProductMap` and
`restrictedStretchingMap (tpMap n)` reindexed along `tpRangeEquiv n`. -/
theorem tensorProductMap_eq_restrictedStretchingMap {l : ℕ} (n : Fin l → ℕ)
    {R : Type*} [CommSemiring R]
    (T : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    tensorProductMap n T =
      (restrictedStretchingMap (tpMap n) (tensorMatEquiv n R T)).reindex
        (tpRangeEquiv n) (tpRangeEquiv n) := by
  ext I J
  simp only [tensorProductMap_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    restrictedStretchingMap_apply, stretchingMap_apply, tpRangeEquiv_symm_apply]
  rw [Finset.sum_eq_single ((Matrix.colMajorEquiv n).symm I)]
  · rw [Finset.sum_eq_single ((Matrix.colMajorEquiv n).symm J)]
    · simp
    · intro j _ hj
      have hne : tpMap n j ≠ tpMap n ((Matrix.colMajorEquiv n).symm J) :=
        fun h ↦ hj (tpMap_injective n h)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : tpMap n i ≠ tpMap n ((Matrix.colMajorEquiv n).symm I) :=
      fun h ↦ hi (tpMap_injective n h)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- For `l = 2`, `\rho_{n_0, n_1}(A \otimes B)` agrees with the Kronecker product `B \otimes_K A`
after reindexing `Fin (\prod_s n_s)` by `finProdFinEquiv` (reflecting the reverse-colexicographic
convention `I = i_0 + n_0 i_1`). -/
theorem tensorProductMap_two_eq_kronecker {n₀ n₁ : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n₀) (Fin n₀) R) (B : Matrix (Fin n₁) (Fin n₁) R) :
    (tensorProductMap ![n₀, n₁] (⨂ₜ[R] s : Fin 2, twoMat A B s)).reindex
      (finProdFinEquiv.trans (finCongr (by simp [Fin.prod_univ_two, mul_comm]))).symm
      (finProdFinEquiv.trans (finCongr (by simp [Fin.prod_univ_two, mul_comm]))).symm =
      B ⊗ₖ A := by
  ext ⟨i₁, i₀⟩ ⟨j₁, j₀⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    tensorProductMap_tprod_apply, Fin.prod_univ_two, twoMat_zero, twoMat_one]
  set e : Fin n₁ × Fin n₀ ≃ Fin (∏ s : Fin 2, ![n₀, n₁] s) :=
    finProdFinEquiv.trans (finCongr (by simp [Fin.prod_univ_two, mul_comm]))
  have hi : (Matrix.colMajorEquiv ![n₀, n₁]).symm (e (i₁, i₀)) = twoIdx i₀ i₁ := by
    apply (Matrix.colMajorEquiv ![n₀, n₁]).injective
    apply Fin.ext
    simp [Matrix.val_colMajorEquiv, Fin.sum_univ_two, e]
    ring
  have hj : (Matrix.colMajorEquiv ![n₀, n₁]).symm (e (j₁, j₀)) = twoIdx j₀ j₁ := by
    apply (Matrix.colMajorEquiv ![n₀, n₁]).injective
    apply Fin.ext
    simp [Matrix.val_colMajorEquiv, Fin.sum_univ_two, e]
    ring
  change A ((Matrix.colMajorEquiv ![n₀, n₁]).symm (e (i₁, i₀)) 0)
      ((Matrix.colMajorEquiv ![n₀, n₁]).symm (e (j₁, j₀)) 0) *
    B ((Matrix.colMajorEquiv ![n₀, n₁]).symm (e (i₁, i₀)) 1)
      ((Matrix.colMajorEquiv ![n₀, n₁]).symm (e (j₁, j₀)) 1) = B i₁ j₁ * A i₀ j₀
  rw [hi, hj]
  simp [mul_comm]

/-- The vector tensor product map `\rho^0_{n_1, ..., n_l} : \bigotimes_{s=1}^l R^{n_s} \toₗ[R]
R^{n_1 n_2 ... n_l}`. -/
noncomputable def vecTensorProductMap {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R] :
    (⨂[R] s : Fin l, (Fin (n s) → R)) →ₗ[R] (Fin (∏ s, n s) → R) :=
  (LinearEquiv.funCongrLeft R R (Matrix.colMajorEquiv n).symm).toLinearMap.comp
    (tensorVecEquiv n R).toLinearMap

/-- Explicit pure-tensor formula for `\rho^0_{n_1, ..., n_l}(v_1 \otimes ... \otimes v_l)`:
its `I`-th entry is `\prod_s v_s(i_s)` where `I = F_{TP}(i)`. -/
@[simp]
theorem vecTensorProductMap_tprod_apply {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (v : ∀ s : Fin l, Fin (n s) → R) (I : Fin (∏ s, n s)) :
    vecTensorProductMap n (⨂ₜ[R] s, v s) I =
      ∏ s, v s ((Matrix.colMajorEquiv n).symm I s) := by
  simp [vecTensorProductMap]

/-- Identification `\rho^0_{n_1, ..., n_l}(x) = \rho^0_{TP}(x)` between `vecTensorProductMap`
and `restrictedVecStretchingMap (tpMap n)`. -/
theorem vecTensorProductMap_eq_restrictedVecStretchingMap {l : ℕ} (n : Fin l → ℕ)
    {R : Type*} [CommSemiring R] (x : ⨂[R] s : Fin l, (Fin (n s) → R)) :
    vecTensorProductMap n x =
      (restrictedVecStretchingMap (tpMap n) (tensorVecEquiv n R x)) ∘ (tpRangeEquiv n).symm := by
  ext I
  simp only [vecTensorProductMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.funCongrLeft_apply, Function.comp_apply, restrictedVecStretchingMap_apply,
    vecStretchingMap_apply, tpRangeEquiv_symm_apply]
  rw [Finset.sum_eq_single ((Matrix.colMajorEquiv n).symm I)]
  · simp
  · intro i _ hi
    have hne : tpMap n i ≠ tpMap n ((Matrix.colMajorEquiv n).symm I) :=
      fun h ↦ hi (tpMap_injective n h)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

end TensorProductMaps

/-! ### 3. Convolution product, Corollaries `cor:ProductRule_1` and `cor:RhoProperties` -/

section TensorAlgebraIsomorphism

/-- Convolution product `(T^1 \ast T^2)` on `\bigotimes_{s=1}^l \mathrm{Mat}(n_s)` pulled back
from `convMul (tpMap n)` along `tensorMatEquiv`. -/
noncomputable def tensorConvMul {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (T₁ T₂ : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R :=
  (tensorMatEquiv n R).symm (convMul (tpMap n) (tensorMatEquiv n R T₁) (tensorMatEquiv n R T₂))

/-- Entrywise matrix-multiplication formula for `tensorMatEquiv n R (tensorConvMul n T₁ T₂)`. -/
@[simp]
theorem tensorMatEquiv_tensorConvMul_apply {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (T₁ T₂ : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) (i j : rectIndex n) :
    tensorMatEquiv n R (tensorConvMul n T₁ T₂) i j =
      ∑ m : rectIndex n, tensorMatEquiv n R T₁ i m * tensorMatEquiv n R T₂ m j := by
  simp [tensorConvMul, convMul_tpMap_eq_mul, Matrix.mul_apply]

/-- Convolution action `(T \ast x)` on `\bigotimes_{s=1}^l R^{n_s}` pulled back from
`convAction (tpMap n)`. -/
noncomputable def tensorConvAction {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (T : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R)
    (x : ⨂[R] s : Fin l, (Fin (n s) → R)) :
    ⨂[R] s : Fin l, (Fin (n s) → R) :=
  (tensorVecEquiv n R).symm (convAction (tpMap n) (tensorMatEquiv n R T) (tensorVecEquiv n R x))

/-- Determinant functional `\kappa(T) = \det \rho_{n_1, ..., n_l}(T)` on
`\bigotimes_{s=1}^l \mathrm{Mat}(n_s)`. -/
noncomputable def tensorHyperdet {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommRing R]
    (T : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) : R :=
  (tensorProductMap n T).det

/-- **Corollary `cor:ProductRule_1`(a)**: `\rho_{n_1, ..., n_l}(T^1 \ast T^2) =
\rho_{n_1, ..., n_l}(T^1) \rho_{n_1, ..., n_l}(T^2)`. -/
theorem tensorProductMap_convMul {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (T₁ T₂ : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    tensorProductMap n (tensorConvMul n T₁ T₂) =
      tensorProductMap n T₁ * tensorProductMap n T₂ := by
  ext I J
  simp only [tensorProductMap_apply, tensorConvMul, LinearEquiv.apply_symm_apply,
    convMul_tpMap_eq_mul, Matrix.mul_apply]
  rw [← (Matrix.colMajorEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp

/-- **Corollary `cor:ProductRule_1`(b)**: `\rho^0_{n_1, ..., n_l}(T \ast x) =
\rho_{n_1, ..., n_l}(T) \rho^0_{n_1, ..., n_l}(x)`. -/
theorem vecTensorProductMap_convAction {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (T : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R)
    (x : ⨂[R] s : Fin l, (Fin (n s) → R)) :
    vecTensorProductMap n (tensorConvAction n T x) =
      tensorProductMap n T *ᵥ vecTensorProductMap n x := by
  ext I
  simp only [vecTensorProductMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.funCongrLeft_apply, tensorConvAction, LinearEquiv.apply_symm_apply,
    convAction_tpMap_eq_mulVec, Matrix.mulVec, dotProduct, tensorProductMap_apply]
  rw [← (Matrix.colMajorEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp

/-- **Corollary `cor:ProductRule_1`(c)** (Equation `eqn:Hyperdet_2`):
`\kappa(T^1 \ast T^2) = \kappa(T^1) \kappa(T^2)`. -/
theorem tensorHyperdet_convMul {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommRing R]
    (T₁ T₂ : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    tensorHyperdet n (tensorConvMul n T₁ T₂) = tensorHyperdet n T₁ * tensorHyperdet n T₂ := by
  simp only [tensorHyperdet, tensorProductMap_convMul, Matrix.det_mul]

/-- Convolution multiplication on pure tensors equals the tensor product of matrix products:
`(A_1 \otimes ... \otimes A_l) \ast (B_1 \otimes ... \otimes B_l) =
(A_1 B_1 \otimes ... \otimes A_l B_l)`. -/
theorem tensorConvMul_tprod {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (A B : ∀ s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    tensorConvMul n (⨂ₜ[R] s, A s) (⨂ₜ[R] s, B s) = ⨂ₜ[R] s, (A s * B s) := by
  apply (tensorMatEquiv n R).injective
  unfold tensorConvMul
  rw [LinearEquiv.apply_symm_apply, tensorMatEquiv_tprod, tensorMatEquiv_tprod,
    tensorMatEquiv_tprod, convMul_tpMap_eq_mul, Matrix.modeKronOp_mul]

/-- **Corollary `cor:RhoProperties`(a)**:
`\rho_{n_1, ..., n_l}(A_1 B_1 \otimes ... \otimes A_l B_l) =
\rho_{n_1, ..., n_l}(A_1 \otimes ... \otimes A_l)
\rho_{n_1, ..., n_l}(B_1 \otimes ... \otimes B_l)`. -/
theorem tensorProductMap_tprod_mul {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (A B : ∀ s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    tensorProductMap n (⨂ₜ[R] s, A s * B s) =
      tensorProductMap n (⨂ₜ[R] s, A s) * tensorProductMap n (⨂ₜ[R] s, B s) := by
  rw [← tensorConvMul_tprod, tensorProductMap_convMul]

/-- **Corollary `cor:RhoProperties`(b)**:
`\rho_{n_1, ..., n_l}(I_{n_1} \otimes ... \otimes I_{n_l}) = I_{n_1 n_2 ... n_l}`. -/
theorem tensorProductMap_tprod_one {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R] :
    tensorProductMap n (⨂ₜ[R] s : Fin l, (1 : Matrix (Fin (n s)) (Fin (n s)) R)) = 1 := by
  ext I J
  rw [tensorProductMap_tprod_apply]
  by_cases hIJ : I = J
  · subst hIJ
    simp
  · rw [Matrix.one_apply_ne hIJ]
    have hneq : (Matrix.colMajorEquiv n).symm I ≠ (Matrix.colMajorEquiv n).symm J :=
      fun h ↦ hIJ ((Matrix.colMajorEquiv n).symm.injective h)
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hneq
    exact Finset.prod_eq_zero (Finset.mem_univ s) (Matrix.one_apply_ne hs)

/-- **Corollary `cor:RhoProperties`(c)**: `tensorProductMapEquiv` is an `R`-linear bijection
whose underlying map `tensorProductMap` preserves multiplication (`tensorProductMap_convMul`)
and identity (`tensorProductMap_tprod_one`), establishing an associative algebra isomorphism
with respect to `tensorConvMul` and `\bigotimes_s I_{n_s}`. -/
theorem tensorProductMap_bijective {l : ℕ} (n : Fin l → ℕ) (R : Type*) [CommSemiring R] :
    Function.Bijective (tensorProductMap n (R := R)) :=
  (tensorProductMapEquiv n R).bijective

/-- Associativity of the tensor convolution product `tensorConvMul n`
(Corollary `cor:RhoProperties`(c)). -/
theorem tensorConvMul_assoc {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (T₁ T₂ T₃ : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    tensorConvMul n (tensorConvMul n T₁ T₂) T₃ =
      tensorConvMul n T₁ (tensorConvMul n T₂ T₃) := by
  apply (tensorMatEquiv n R).injective
  simp only [tensorConvMul, LinearEquiv.apply_symm_apply, convMul_tpMap_eq_mul, mul_assoc]

/-- Left identity law for `tensorConvMul n`: `\bigotimes_s I_{n_s}` is a left unit
(Corollary `cor:RhoProperties`(c)). -/
theorem tensorConvMul_tprod_one_left {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (T : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    tensorConvMul n (⨂ₜ[R] s : Fin l, (1 : Matrix (Fin (n s)) (Fin (n s)) R)) T = T := by
  apply (tensorMatEquiv n R).injective
  simp only [tensorConvMul, LinearEquiv.apply_symm_apply, tensorMatEquiv_tprod,
    Matrix.modeKronOp_one, convMul_tpMap_eq_mul, one_mul]

/-- Right identity law for `tensorConvMul n`: `\bigotimes_s I_{n_s}` is a right unit
(Corollary `cor:RhoProperties`(c)). -/
theorem tensorConvMul_tprod_one_right {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (T : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    tensorConvMul n T (⨂ₜ[R] s : Fin l, (1 : Matrix (Fin (n s)) (Fin (n s)) R)) = T := by
  apply (tensorMatEquiv n R).injective
  simp only [tensorConvMul, LinearEquiv.apply_symm_apply, tensorMatEquiv_tprod,
    Matrix.modeKronOp_one, convMul_tpMap_eq_mul, mul_one]

/-- Left additivity of `tensorConvMul n` (Corollary `cor:RhoProperties`(c)). -/
theorem tensorConvMul_add_left {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (T₁ T₂ T₃ : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    tensorConvMul n (T₁ + T₂) T₃ = tensorConvMul n T₁ T₃ + tensorConvMul n T₂ T₃ := by
  apply (tensorMatEquiv n R).injective
  simp only [tensorConvMul, map_add, LinearEquiv.apply_symm_apply, convMul_tpMap_eq_mul, add_mul]

/-- Right additivity of `tensorConvMul n` (Corollary `cor:RhoProperties`(c)). -/
theorem tensorConvMul_add_right {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (T₁ T₂ T₃ : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    tensorConvMul n T₁ (T₂ + T₃) = tensorConvMul n T₁ T₂ + tensorConvMul n T₁ T₃ := by
  apply (tensorMatEquiv n R).injective
  simp only [tensorConvMul, map_add, LinearEquiv.apply_symm_apply, convMul_tpMap_eq_mul, mul_add]

/-- Left `R`-homogeneity of `tensorConvMul n` (Corollary `cor:RhoProperties`(c)). -/
theorem tensorConvMul_smul_left {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (c : R) (T₁ T₂ : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    tensorConvMul n (c • T₁) T₂ = c • tensorConvMul n T₁ T₂ := by
  apply (tensorMatEquiv n R).injective
  simp only [tensorConvMul, map_smul, LinearEquiv.apply_symm_apply, convMul_tpMap_eq_mul,
    Matrix.smul_mul]

/-- Right `R`-homogeneity of `tensorConvMul n` (Corollary `cor:RhoProperties`(c)). -/
theorem tensorConvMul_smul_right {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (c : R) (T₁ T₂ : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    tensorConvMul n T₁ (c • T₂) = c • tensorConvMul n T₁ T₂ := by
  apply (tensorMatEquiv n R).injective
  simp only [tensorConvMul, map_smul, LinearEquiv.apply_symm_apply, convMul_tpMap_eq_mul,
    Matrix.mul_smul]

/-- Scoped semiring structure on `\bigotimes_{s=1}^l \mathrm{Mat}(n_s)` given by
`tensorConvMul n` and `\bigotimes_s I_{n_s}`. -/
noncomputable scoped instance instSemiringTensorMat {l : ℕ}
    {n : Fin l → ℕ} {R : Type*} [CommSemiring R] :
    Semiring (⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :=
  let addMon : AddCommMonoid (⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :=
    inferInstance
  let npowFn : ℕ → (⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) →
      ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R :=
    Nat.rec (fun _ ↦ ⨂ₜ[R] _ : Fin l, 1) fun _ ih x ↦ tensorConvMul n (ih x) x
  let natCastFn : ℕ → ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R :=
    Nat.rec 0 fun _ ih ↦ ih + ⨂ₜ[R] _ : Fin l, 1
  let mon : Monoid (⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :=
    { mul := tensorConvMul n
      one := ⨂ₜ[R] _ : Fin l, 1
      npow := npowFn
      npow_zero := fun _ ↦ rfl
      npow_succ := fun _ _ ↦ rfl
      mul_assoc := tensorConvMul_assoc n
      one_mul := tensorConvMul_tprod_one_left n
      mul_one := tensorConvMul_tprod_one_right n }
  @Semiring.mk _ addMon mon
    (fun T ↦ by
      apply (tensorMatEquiv n R).injective
      change tensorMatEquiv n R (tensorConvMul n 0 T) = tensorMatEquiv n R 0
      simp [tensorConvMul])
    (fun T ↦ by
      apply (tensorMatEquiv n R).injective
      change tensorMatEquiv n R (tensorConvMul n T 0) = tensorMatEquiv n R 0
      simp [tensorConvMul])
    (tensorConvMul_add_right n) (tensorConvMul_add_left n)
    ⟨natCastFn⟩ rfl (fun _ ↦ rfl)

attribute [local instance] instSemiringTensorMat

/-- Scoped ring structure on `\bigotimes_{s=1}^l \mathrm{Mat}(n_s)` over a commutative ring `R`.
-/
noncomputable scoped instance instRingTensorMat {l : ℕ}
    {n : Fin l → ℕ} {R : Type*} [CommRing R] :
    Ring (⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :=
  let addGrp : AddCommGroup (⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :=
    inferInstance
  let natCastFn : ℕ → ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R :=
    Nat.rec 0 fun _ ih ↦ ih + ⨂ₜ[R] _ : Fin l, 1
  let intCastFn : ℤ → ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R
    | Int.ofNat k => natCastFn k
    | Int.negSucc k => -natCastFn (k + 1)
  @Ring.mk _ (@instSemiringTensorMat l n R _)
    addGrp.toNeg
    addGrp.toSub
    addGrp.toZSMul
    addGrp.sub_eq_add_neg
    addGrp.zsmul_zero'
    addGrp.zsmul_succ'
    addGrp.zsmul_neg'
    addGrp.neg_add_cancel
    ⟨intCastFn⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Scoped `R`-algebra structure on `\bigotimes_{s=1}^l \mathrm{Mat}(n_s)` with
`algebraMap r = r • \bigotimes_s I_{n_s}`. -/
noncomputable scoped instance instAlgebraTensorMat {l : ℕ}
    {n : Fin l → ℕ} {R : Type*} [CommSemiring R] :
    Algebra R (⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :=
  Algebra.ofModule (fun r x y ↦ tensorConvMul_smul_left n r x y)
    (fun r x y ↦ tensorConvMul_smul_right n r x y)

attribute [local instance] instAlgebraTensorMat

/-- **Corollary `cor:RhoProperties`(c)**: `tensorProductMap` as an `R`-algebra isomorphism
`\bigotimes_{s=1}^l \mathrm{Mat}(n_s) \simeqₐ[R] \mathrm{Mat}(n_1 n_2 ... n_l)` with respect
to the convolution product `tensorConvMul n` and `\bigotimes_s I_{n_s}`. -/
noncomputable def tensorProductAlgEquiv {l : ℕ} (n : Fin l → ℕ) (R : Type*) [CommSemiring R] :
    (⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) ≃ₐ[R]
      Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R where
  __ := tensorProductMapEquiv n R
  map_mul' T₁ T₂ := tensorProductMap_convMul n T₁ T₂
  commutes' r := by
    change tensorProductMap n (r • (⨂ₜ[R] s : Fin l, (1 : Matrix (Fin (n s)) (Fin (n s)) R))) =
      algebraMap R (Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R) r
    rw [map_smul, tensorProductMap_tprod_one, Algebra.algebraMap_eq_smul_one]

/-- Evaluation of `tensorProductAlgEquiv`. -/
@[simp]
theorem tensorProductAlgEquiv_apply {l : ℕ} (n : Fin l → ℕ) (R : Type*) [CommSemiring R]
    (T : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    tensorProductAlgEquiv n R T = tensorProductMap n T :=
  rfl

end TensorAlgebraIsomorphism

/-! ### 4. Adjoint `\star`, similarity invariance, stretching example, and `R_\sigma` -/

section AdjointSimilarityAndPerm

/-- The tensor transpose operator `\star : \bigotimes_{s=1}^l \mathrm{Mat}(n_s) \toₗ[R]
\bigotimes_{s=1}^l \mathrm{Mat}(n_s)` defined via `(\star T)_{i,j} = T_{j,i}`. -/
noncomputable def tensorAdjoint {l : ℕ} (n : Fin l → ℕ) (R : Type*) [CommSemiring R] :
    (⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) →ₗ[R]
      (⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :=
  PiTensorProduct.map fun s ↦ (Matrix.transposeLinearEquiv (Fin (n s)) (Fin (n s)) R R).toLinearMap

/-- On pure tensors, `tensorAdjoint` transposes each matrix factor:
`\star(A_1 \otimes ... \otimes A_l) = A_1^t \otimes ... \otimes A_l^t`. -/
@[simp]
theorem tensorAdjoint_tprod {l : ℕ} (n : Fin l → ℕ) (R : Type*) [CommSemiring R]
    (A : ∀ s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    tensorAdjoint n R (⨂ₜ[R] s, A s) = ⨂ₜ[R] s, (A s)ᵀ :=
  PiTensorProduct.map_tprod
    (fun s ↦ (Matrix.transposeLinearEquiv (Fin (n s)) (Fin (n s)) R R).toLinearMap) A

/-- `tensorMatEquiv` intertwines `tensorAdjoint` with matrix transposition `adjointTensor`. -/
theorem tensorMatEquiv_tensorAdjoint {l : ℕ} (n : Fin l → ℕ) (R : Type*) [CommSemiring R]
    (T : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    tensorMatEquiv n R (tensorAdjoint n R T) = adjointTensor (tensorMatEquiv n R T) := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r A =>
    simp only [map_smul, tensorAdjoint_tprod, tensorMatEquiv_tprod]
    ext i j
    simp [adjointTensor_apply, Matrix.modeKronOp_apply]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    ext i j
    simp [adjointTensor_apply]

/-- **Corollary `cor:RhoProperties-star`(a)** (corrected index order):
`(\rho_{n_1, ..., n_l}(T))^t = \rho_{n_1, ..., n_l}(\star T)`. -/
theorem transpose_tensorProductMap {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (T : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    (tensorProductMap n T)ᵀ = tensorProductMap n (tensorAdjoint n R T) := by
  ext I J
  simp [tensorProductMap_apply, tensorMatEquiv_tensorAdjoint, adjointTensor_apply]

/-- Counterexample to the reversed-dimension typo `(\rho_{2,3}(T))^t = \rho_{3,2}(\star_{rev} T)`
printed in Corollary `cor:RhoProperties-star`(a): for `T = E_{0,1}^2 \otimes E_{0,0}^3`,
`(\rho_{2,3}(T))^t = E_{1,0}^6` whereas `\rho_{3,2}(E_{0,0}^3 \otimes E_{1,0}^2) = E_{3,0}^6`,
so at entry `(3, 0)` we have `(\rho_{2,3}(T))^t_{3,0} = 0 \neq 1 =
\rho_{3,2}(E_{0,0}^3 \otimes E_{1,0}^2)_{3,0}`. -/
theorem erratum_transpose_tensorProductMap_reverse_false :
    let n : Fin 2 → ℕ := ![2, 3]
    let nRev : Fin 2 → ℕ := ![3, 2]
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 0 0 1
    (tensorProductMap n (⨂ₜ[ℂ] s : Fin 2, twoMat A B s))ᵀ ⟨3, by decide⟩ ⟨0, by decide⟩ ≠
      tensorProductMap nRev (⨂ₜ[ℂ] s : Fin 2, twoMat Bᵀ Aᵀ s) ⟨3, by decide⟩ ⟨0, by decide⟩ := by
  intro n nRev A B
  have h1 :
      (Matrix.colMajorEquiv n).symm ⟨0, by decide⟩ = twoIdx (0 : Fin 2) (0 : Fin 3) := by
    apply (Matrix.colMajorEquiv n).injective; apply Fin.ext
    simp [Matrix.val_colMajorEquiv, Fin.sum_univ_two, n]
  have h2 :
      (Matrix.colMajorEquiv n).symm ⟨3, by decide⟩ = twoIdx (1 : Fin 2) (1 : Fin 3) := by
    apply (Matrix.colMajorEquiv n).injective; apply Fin.ext
    simp [Matrix.val_colMajorEquiv, Fin.sum_univ_two, n]
  have h3 :
      (Matrix.colMajorEquiv nRev).symm ⟨3, by decide⟩ = twoIdx (0 : Fin 3) (1 : Fin 2) := by
    apply (Matrix.colMajorEquiv nRev).injective; apply Fin.ext
    simp [Matrix.val_colMajorEquiv, Fin.sum_univ_two, nRev]
  have h4 :
      (Matrix.colMajorEquiv nRev).symm ⟨0, by decide⟩ = twoIdx (0 : Fin 3) (0 : Fin 2) := by
    apply (Matrix.colMajorEquiv nRev).injective; apply Fin.ext
    simp [Matrix.val_colMajorEquiv, Fin.sum_univ_two, nRev]
  have hlhs :
      (tensorProductMap n (⨂ₜ[ℂ] s : Fin 2, twoMat A B s))ᵀ ⟨3, by decide⟩ ⟨0, by decide⟩ = 0 := by
    simp only [Matrix.transpose_apply, tensorProductMap_tprod_apply, Fin.prod_univ_two,
      twoMat_zero, twoMat_one]
    rw [h1, h2]
    simp [B]
  have hrhs :
      tensorProductMap nRev (⨂ₜ[ℂ] s : Fin 2, twoMat Bᵀ Aᵀ s) ⟨3, by decide⟩ ⟨0, by decide⟩ =
        1 := by
    simp only [tensorProductMap_tprod_apply, Fin.prod_univ_two, twoMat_zero, twoMat_one]
    rw [h3, h4]
    simp [A, B]
  rw [hlhs, hrhs]
  exact zero_ne_one

/-- **Corollary `cor:RhoProperties-star`(b)**: if `C_s` is similar to `D_s` (`Matrix.IsSimilar`)
for every `s = 1, ..., l`, then `\rho_{n_1, ..., n_l}(C_1 \otimes ... \otimes C_l)` is similar
to `\rho_{n_1, ..., n_l}(D_1 \otimes ... \otimes D_l)`. -/
theorem isSimilar_tensorProductMap_tprod {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommRing R]
    {C D : ∀ s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R}
    (hsim : ∀ s, Matrix.IsSimilar (C s) (D s)) :
    Matrix.IsSimilar (tensorProductMap n (⨂ₜ[R] s, C s))
      (tensorProductMap n (⨂ₜ[R] s, D s)) := by
  classical
  choose U hU using hsim
  let Pval : Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R :=
    tensorProductMap n (⨂ₜ[R] s, (U s).val)
  let Pinv : Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R :=
    tensorProductMap n (⨂ₜ[R] s, (U s).inv)
  have hvi : Pval * Pinv = 1 := by
    dsimp only [Pval, Pinv]
    rw [← tensorProductMap_tprod_mul]
    have hone : (fun s ↦ (U s).val * (U s).inv) = fun _ ↦ 1 := funext fun s ↦ (U s).val_inv
    rw [hone, tensorProductMap_tprod_one]
  have hiv : Pinv * Pval = 1 := by
    dsimp only [Pval, Pinv]
    rw [← tensorProductMap_tprod_mul]
    have hone : (fun s ↦ (U s).inv * (U s).val) = fun _ ↦ 1 := funext fun s ↦ (U s).inv_val
    rw [hone, tensorProductMap_tprod_one]
  refine ⟨⟨Pval, Pinv, hvi, hiv⟩, ?_⟩
  dsimp only [Pval, Pinv]
  rw [← tensorProductMap_tprod_mul, ← tensorProductMap_tprod_mul]
  congr 1
  refine congrArg (PiTensorProduct.tprod R) (funext fun s ↦ hU s)

/-- **Section 4 Stretching Example (`I_k \otimes A`)**: `\rho_{k, m}(I_k \otimes A)` places `k`
diagonal blocks of `A` along the main diagonal of `\mathrm{Mat}(km)`. -/
theorem tensorProductMap_one_tmul {k m : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin m) R) (I J : Fin (∏ s : Fin 2, ![k, m] s)) :
    tensorProductMap ![k, m]
        (⨂ₜ[R] s : Fin 2, twoMat (1 : Matrix (Fin k) (Fin k) R) A s) I J =
      if (Matrix.colMajorEquiv ![k, m]).symm I 0 =
          (Matrix.colMajorEquiv ![k, m]).symm J 0 then
        A ((Matrix.colMajorEquiv ![k, m]).symm I 1)
          ((Matrix.colMajorEquiv ![k, m]).symm J 1)
      else 0 := by
  rw [tensorProductMap_tprod_apply, Fin.prod_univ_two]
  simp only [twoMat_zero, twoMat_one]
  set i0 : Fin k := (Matrix.colMajorEquiv ![k, m]).symm I 0
  set j0 : Fin k := (Matrix.colMajorEquiv ![k, m]).symm J 0
  change (1 : Matrix (Fin k) (Fin k) R) i0 j0 *
    A ((Matrix.colMajorEquiv ![k, m]).symm I 1) ((Matrix.colMajorEquiv ![k, m]).symm J 1) =
    if i0 = j0 then
      A ((Matrix.colMajorEquiv ![k, m]).symm I 1) ((Matrix.colMajorEquiv ![k, m]).symm J 1)
    else 0
  simp [Matrix.one_apply]

/-- Block-diagonal form of `\rho_{k, m}(I_k \otimes A)`: under the column-major product
reindexing `Fin m \times Fin k \simeq Fin (km)`, `\rho_{k, m}(I_k \otimes A)` equals
`Matrix.blockDiagonal (fun _ : Fin k ↦ A)`. -/
theorem tensorProductMap_one_tmul_block {k m : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin m) R) :
    (tensorProductMap ![k, m]
        (⨂ₜ[R] s : Fin 2, twoMat (1 : Matrix (Fin k) (Fin k) R) A s)).reindex
      (finProdFinEquiv.trans (finCongr (by simp [Fin.prod_univ_two, mul_comm]))).symm
      (finProdFinEquiv.trans (finCongr (by simp [Fin.prod_univ_two, mul_comm]))).symm =
      Matrix.blockDiagonal (fun _ : Fin k ↦ A) := by
  rw [tensorProductMap_two_eq_kronecker]
  ext ⟨i₁, i₀⟩ ⟨j₁, j₀⟩
  simp [Matrix.kroneckerMap_apply, Matrix.blockDiagonal_apply, Matrix.one_apply]

/-- **Section 4 Stretching Example (`I_k \otimes A`)**: the assignment
`A \mapsto \rho_{k, m}(I_k \otimes A)` as an `R`-algebra homomorphism
`\mathrm{Mat}(m) \toₐ[R] \mathrm{Mat}(km)`. -/
noncomputable def tensorProductMap_one_tmul_algHom (k m : ℕ) (R : Type*) [CommSemiring R] :
    Matrix (Fin m) (Fin m) R →ₐ[R]
      Matrix (Fin (∏ s : Fin 2, ![k, m] s)) (Fin (∏ s : Fin 2, ![k, m] s)) R where
  toFun A :=
    tensorProductMap ![k, m] (⨂ₜ[R] s : Fin 2, twoMat (1 : Matrix (Fin k) (Fin k) R) A s)
  map_one' := by
    have hone :
        twoMat (1 : Matrix (Fin k) (Fin k) R) (1 : Matrix (Fin m) (Fin m) R) =
          fun s : Fin 2 ↦ (1 : Matrix (Fin (![k, m] s)) (Fin (![k, m] s)) R) := by
      funext s
      fin_cases s
      · rfl
      · rfl
    rw [hone, tensorProductMap_tprod_one]
  map_mul' A B := by
    have hmul :
        twoMat (1 : Matrix (Fin k) (Fin k) R) (A * B) =
          fun s : Fin 2 ↦
            twoMat (1 : Matrix (Fin k) (Fin k) R) A s *
              twoMat (1 : Matrix (Fin k) (Fin k) R) B s := by
      funext s
      fin_cases s
      · exact (mul_one (1 : Matrix (Fin k) (Fin k) R)).symm
      · rfl
    rw [hmul, tensorProductMap_tprod_mul]
  map_zero' := by
    ext I J
    rw [tensorProductMap_one_tmul]
    split_ifs <;> rfl
  map_add' A B := by
    ext I J
    simp only [Matrix.add_apply, tensorProductMap_one_tmul]
    split_ifs
    · rfl
    · simp
  commutes' r := by
    ext I J
    rw [tensorProductMap_one_tmul]
    simp only [Algebra.algebraMap_eq_smul_one]
    set i0 : Fin k := (Matrix.colMajorEquiv ![k, m]).symm I 0
    set j0 : Fin k := (Matrix.colMajorEquiv ![k, m]).symm J 0
    set i1 : Fin m := (Matrix.colMajorEquiv ![k, m]).symm I 1
    set j1 : Fin m := (Matrix.colMajorEquiv ![k, m]).symm J 1
    change (if i0 = j0 then (r • (1 : Matrix (Fin m) (Fin m) R)) i1 j1 else 0) =
      (r • (1 : Matrix (Fin (∏ s : Fin 2, ![k, m] s))
        (Fin (∏ s : Fin 2, ![k, m] s)) R)) I J
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hIJ : I = J
    · subst hIJ
      split_ifs <;> first | rfl | exact absurd rfl ‹_›
    · have hneq : (Matrix.colMajorEquiv ![k, m]).symm I ≠ (Matrix.colMajorEquiv ![k, m]).symm J :=
        fun h ↦ hIJ ((Matrix.colMajorEquiv ![k, m]).symm.injective h)
      have h01 : i0 ≠ j0 ∨ i1 ≠ j1 := by
        by_contra hcon
        push Not at hcon
        apply hneq
        funext s
        fin_cases s
        · exact hcon.1
        · exact hcon.2
      rcases h01 with h0 | h1
      · simp [hIJ, h0]
      · simp [hIJ, h1]

/-- Evaluation of `tensorProductMap_one_tmul_algHom`. -/
@[simp]
theorem tensorProductMap_one_tmul_algHom_apply (k m : ℕ) (R : Type*) [CommSemiring R]
    (A : Matrix (Fin m) (Fin m) R) :
    tensorProductMap_one_tmul_algHom k m R A =
      tensorProductMap ![k, m]
        (⨂ₜ[R] s : Fin 2, twoMat (1 : Matrix (Fin k) (Fin k) R) A s) :=
  rfl

/-- Reindexing equivalence on `Fin (\prod_s n_s)` induced by a mode permutation
`\sigma : Perm (Fin l)` via `Equiv.piCongrLeft`, implementing `(i_s) \mapsto (i_{\sigma(s)})`. -/
def modePermFinEquiv {l : ℕ} (n : Fin l → ℕ) (σ : Equiv.Perm (Fin l)) :
    Fin (∏ s, n s) ≃ Fin (∏ s, n (σ s)) :=
  ((Matrix.colMajorEquiv n).symm.trans (Equiv.piCongrLeft (fun s ↦ Fin (n s)) σ).symm).trans
    (Matrix.colMajorEquiv (fun s ↦ n (σ s)))

/-- The permutation operator `R_\sigma : \mathrm{Mat}(\prod_s n_s) \to \mathrm{Mat}(\prod_s
n_{\sigma(s)})` permuting matrix units along `modePermFinEquiv n \sigma`. -/
def permTensorProductMap {l : ℕ} (n : Fin l → ℕ) (σ : Equiv.Perm (Fin l))
    {R : Type*} (M : Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R) :
    Matrix (Fin (∏ s, n (σ s))) (Fin (∏ s, n (σ s))) R :=
  M.reindex (modePermFinEquiv n σ) (modePermFinEquiv n σ)

/-- **Proposition (a) (uniform-dimension form)**: `R_\sigma(\rho_{n_1, ..., n_l}(B_1 \otimes ...
\otimes B_l)) = \rho_{n_{\sigma(1)}, ..., n_{\sigma(l)}}(B_{\sigma(1)} \otimes ... \otimes
B_{\sigma(l)})`. -/
theorem permTensorProductMap_tprod {l : ℕ} (n : Fin l → ℕ) (σ : Equiv.Perm (Fin l))
    {R : Type*} [CommSemiring R] (B : ∀ s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    permTensorProductMap n σ (tensorProductMap n (⨂ₜ[R] s, B s)) =
      tensorProductMap (fun s ↦ n (σ s)) (⨂ₜ[R] s, B (σ s)) := by
  ext I J
  simp only [permTensorProductMap, Matrix.reindex_apply, Matrix.submatrix_apply,
    tensorProductMap_tprod_apply, modePermFinEquiv, Equiv.symm_trans_apply, Equiv.symm_symm]
  rw [← Fintype.prod_equiv σ _ _ fun _ ↦ rfl]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hcoord : ∀ K : Fin (∏ t, n (σ t)),
      (Matrix.colMajorEquiv n).symm
        ((Matrix.colMajorEquiv n)
          ((Equiv.piCongrLeft (fun t ↦ Fin (n t)) σ)
            ((Matrix.colMajorEquiv (fun t ↦ n (σ t))).symm K)))
        (σ s) =
        (Matrix.colMajorEquiv (fun t ↦ n (σ t))).symm K s := fun K ↦ by
    rw [Equiv.symm_apply_apply (Matrix.colMajorEquiv n)]
    exact Equiv.piCongrLeft_apply_apply (fun t ↦ Fin (n t)) σ
      ((Matrix.colMajorEquiv (fun t ↦ n (σ t))).symm K) s
  rw [hcoord I, hcoord J]

/-- **Proposition 4.5(a) (reversal case)**:
`R_r(\rho_{n_1, ..., n_l}(B_1 \otimes ... \otimes B_l)) =
\rho_{n_l, ..., n_1}(B_l \otimes ... \otimes B_1)`. -/
theorem permTensorProductMap_rev_tprod {l : ℕ} (n : Fin l → ℕ) {R : Type*} [CommSemiring R]
    (B : ∀ s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R) :
    permTensorProductMap n Fin.revPerm (tensorProductMap n (⨂ₜ[R] s, B s)) =
      tensorProductMap (fun s ↦ n (Fin.rev s)) (⨂ₜ[R] s, B (Fin.rev s)) :=
  permTensorProductMap_tprod n Fin.revPerm B

/-- When the dimension profile `n` is invariant under `\sigma` (`n (\sigma(s)) = n s`),
`permTensorProductMap` maps `\mathrm{Mat}(\prod_s n_s)` into itself and is similar to the
input matrix. -/
theorem isSimilar_permTensorProductMap_of_dim_eq {l : ℕ} (n : Fin l → ℕ)
    (σ : Equiv.Perm (Fin l)) (hn : (fun s ↦ n (σ s)) = n)
    {R : Type*} [CommRing R] (M : Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R) :
    Matrix.IsSimilar M
      ((permTensorProductMap n σ M).reindex (finCongr (by rw [hn])) (finCongr (by rw [hn]))) := by
  let e : Fin (∏ s, n s) ≃ Fin (∏ s, n s) :=
    (modePermFinEquiv n σ).trans (finCongr (by rw [hn]))
  simpa [permTensorProductMap, e] using Matrix.IsSimilar.reindex e M

private theorem modePermFinEquiv_symm_comp {l : ℕ} (n : Fin l → ℕ)
    (σ₁ σ₂ : Equiv.Perm (Fin l)) (I : Fin (∏ s, n ((σ₂ * σ₁) s))) :
    (modePermFinEquiv n σ₂).symm
        ((modePermFinEquiv (fun s ↦ n (σ₂ s)) σ₁).symm I) =
      (modePermFinEquiv n (σ₂ * σ₁)).symm I := by
  refine congrArg (Matrix.colMajorEquiv n) ?_
  have hid :
      (Matrix.colMajorEquiv (fun s ↦ n (σ₂ s))).symm
          ((Matrix.colMajorEquiv (fun s ↦ n (σ₂ s)))
            ((Equiv.piCongrLeft (fun t ↦ Fin (n (σ₂ t))) σ₁)
              ((Matrix.colMajorEquiv (fun t ↦ n ((σ₂ * σ₁) t))).symm I))) =
        (Equiv.piCongrLeft (fun t ↦ Fin (n (σ₂ t))) σ₁)
          ((Matrix.colMajorEquiv (fun t ↦ n ((σ₂ * σ₁) t))).symm I) :=
    Equiv.symm_apply_apply _ _
  refine (congrArg (Equiv.piCongrLeft (fun t ↦ Fin (n t)) σ₂) hid).trans ?_
  set i := (Matrix.colMajorEquiv (fun t ↦ n ((σ₂ * σ₁) t))).symm I
  have hcomp_pt : ∀ s : Fin l,
      (Equiv.piCongrLeft (fun t ↦ Fin (n t)) σ₂
        (Equiv.piCongrLeft (fun t ↦ Fin (n (σ₂ t))) σ₁ i)) ((σ₂ * σ₁) s) =
      (Equiv.piCongrLeft (fun t ↦ Fin (n t)) (σ₂ * σ₁) i) ((σ₂ * σ₁) s) := by
    intro s
    rw [Equiv.piCongrLeft_apply_apply (fun t ↦ Fin (n t)) (σ₂ * σ₁) i s]
    change (Equiv.piCongrLeft (fun t ↦ Fin (n t)) σ₂
      (Equiv.piCongrLeft (fun t ↦ Fin (n (σ₂ t))) σ₁ i)) (σ₂ (σ₁ s)) = i s
    rw [Equiv.piCongrLeft_apply_apply (fun t ↦ Fin (n t)) σ₂ _ (σ₁ s),
      Equiv.piCongrLeft_apply_apply (fun t ↦ Fin (n (σ₂ t))) σ₁ i s]
  funext u
  have hu := hcomp_pt ((σ₂ * σ₁).symm u)
  rw [Equiv.apply_symm_apply] at hu
  exact hu

/-- Composition law for `permTensorProductMap`: applying `R_{\sigma_2}` followed by `R_{\sigma_1}`
equals `R_{\sigma_2 * \sigma_1}` (Proposition 4.5(b)). -/
theorem permTensorProductMap_comp {l : ℕ} (n : Fin l → ℕ) (σ₁ σ₂ : Equiv.Perm (Fin l))
    {R : Type*} (M : Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R) :
    permTensorProductMap (fun s ↦ n (σ₂ s)) σ₁ (permTensorProductMap n σ₂ M) =
      permTensorProductMap n (σ₂ * σ₁) M := by
  ext I J
  exact congrArg₂ M (modePermFinEquiv_symm_comp n σ₁ σ₂ I) (modePermFinEquiv_symm_comp n σ₁ σ₂ J)

/-- Composition law for `permTensorProductMap` in the uniform-dimension case `n = fun _ ↦ d`
(Proposition 4.5(b)). -/
theorem permTensorProductMap_const_comp {l d : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin l))
    {R : Type*} (M : Matrix (Fin (∏ _s : Fin l, d)) (Fin (∏ _s : Fin l, d)) R) :
    permTensorProductMap (fun _ : Fin l ↦ d) σ₁
        (permTensorProductMap (fun _ : Fin l ↦ d) σ₂ M) =
      permTensorProductMap (fun _ : Fin l ↦ d) (σ₂ * σ₁) M :=
  permTensorProductMap_comp (fun _ : Fin l ↦ d) σ₁ σ₂ M

/-- Left inverse law `R_{\sigma^{-1}}(R_\sigma(M)) = M` for `permTensorProductMap`. -/
theorem permTensorProductMap_inv {l : ℕ} (n : Fin l → ℕ) (σ : Equiv.Perm (Fin l))
    {R : Type*} (M : Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R) :
    (permTensorProductMap (fun s ↦ n (σ s)) σ⁻¹
        (permTensorProductMap n σ M)).reindex (finCongr (by simp)) (finCongr (by simp)) = M := by
  ext I J
  have hcomp := congrFun (congrFun (permTensorProductMap_comp n σ⁻¹ σ M)
    ((finCongr (by simp)).symm I)) ((finCongr (by simp)).symm J)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hcomp]
  have haux : ∀ (τ : Equiv.Perm (Fin l)) (hτ : τ = 1)
      (I' J' : Fin (∏ s, n (τ s))) (hI : (I' : ℕ) = I) (hJ : (J' : ℕ) = J),
      permTensorProductMap n τ M I' J' = M I J := by
    rintro τ rfl I' J' hI hJ
    obtain rfl : I' = I := Fin.ext hI
    obtain rfl : J' = J := Fin.ext hJ
    have h1 : ∀ x : (s : Fin l) → Fin (n s),
        Equiv.piCongrLeft (fun s ↦ Fin (n s)) (1 : Equiv.Perm (Fin l)) x = x := by
      intro x
      funext s
      exact Equiv.piCongrLeft_apply_apply (fun s ↦ Fin (n s)) (1 : Equiv.Perm (Fin l)) x s
    change M ((Matrix.colMajorEquiv n) ((Equiv.piCongrLeft (fun s ↦ Fin (n s))
      (1 : Equiv.Perm (Fin l))) ((Matrix.colMajorEquiv n).symm I')))
      ((Matrix.colMajorEquiv n) ((Equiv.piCongrLeft (fun s ↦ Fin (n s))
      (1 : Equiv.Perm (Fin l))) ((Matrix.colMajorEquiv n).symm J'))) = M I' J'
    rw [h1, h1]
    exact congrArg₂ M (Equiv.apply_symm_apply (Matrix.colMajorEquiv n) I')
      (Equiv.apply_symm_apply (Matrix.colMajorEquiv n) J')
  exact haux (σ * σ⁻¹) (mul_inv_cancel σ) _ _ (by simp) (by simp)

private theorem colMajorEquiv_symm_modePerm_apply_perm {l : ℕ} (n : Fin l → ℕ)
    (σ : Equiv.Perm (Fin l)) (hn : (fun s ↦ n (σ s)) = n)
    (I : Fin (∏ s, n s)) (s : Fin l) :
    ((Matrix.colMajorEquiv n).symm
        ((modePermFinEquiv n σ).symm ((finCongr (by rw [hn])).symm I)) (σ s) : ℕ) =
      ((Matrix.colMajorEquiv n).symm I s : ℕ) := by
  set i := (Matrix.colMajorEquiv n).symm I
  let k : rectIndex (fun t ↦ n (σ t)) :=
    fun t ↦ ⟨(i t : ℕ), by dsimp only; rw [congrFun hn t]; exact (i t).2⟩
  have hk : (Matrix.colMajorEquiv (fun t ↦ n (σ t))).symm
      ((finCongr (by rw [hn])).symm I) = k := by
    apply (Matrix.colMajorEquiv (fun t ↦ n (σ t))).injective
    apply Fin.ext
    rw [Equiv.apply_symm_apply, finCongr_symm, finCongr_apply, Fin.val_cast,
      Matrix.val_colMajorEquiv, show (I : ℕ) = (Matrix.colMajorEquiv n i : ℕ) by simp [i],
      Matrix.val_colMajorEquiv]
    exact Finset.sum_congr rfl fun t _ ↦ congrArg _
      (Finset.prod_congr rfl fun u _ ↦ (congrFun hn _).symm)
  simp only [modePermFinEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply, hk]
  rw [Equiv.piCongrLeft_apply_apply (fun t ↦ Fin (n t)) σ k s]

/-- When `n` is invariant under `\sigma` (`(fun s ↦ n (\sigma s)) = n`),
`permTensorProductMap n \sigma (tensorProductMap n T)` (reindexed along `hn`) agrees entrywise
with `permOp` (`Defs.lean`) for `\sigma` on `rectSet n` under
`F x = tpMap n (rectSetEquiv n x)`. -/
theorem permTensorProductMap_eq_permOp_of_dim_eq {l : ℕ} (n : Fin l → ℕ)
    (σ : Equiv.Perm (Fin l)) (hn : (fun s ↦ n (σ s)) = n)
    [Fintype (rectSet n)]
    (hσ : ∀ x : rectSet n, tuplePerm σ x.1 ∈ rectSet n)
    {R : Type*} [CommRing R]
    (T : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R)
    (I J : Fin (∏ s, n s)) :
    let F : rectSet n → ℤ := fun x ↦ tpMap n (rectSetEquiv n x)
    let TGrid : Matrix (rectSet n) (rectSet n) R :=
      (tensorMatEquiv n R T).submatrix (rectSetEquiv n) (rectSetEquiv n)
    ((permTensorProductMap n σ (tensorProductMap n T)).reindex
        (finCongr (by rw [hn])) (finCongr (by rw [hn]))) I J =
      permOp F σ hσ ⟨stretchingMap F TGrid, ⟨TGrid, rfl⟩⟩
        (tpMap n ((Matrix.colMajorEquiv n).symm I))
        (tpMap n ((Matrix.colMajorEquiv n).symm J)) := by
  intro F TGrid
  have hcompat : IsSubPermCompatible F σ hσ :=
    isSubPermCompatible_of_injective ((tpMap_injective n).comp (rectSetEquiv n).injective) σ hσ
  rw [permOp_stretchingMap F σ hσ hcompat TGrid, stretchingMap_apply]
  have hσinv : ∀ x : rectSet n, tuplePerm σ⁻¹ x.1 ∈ rectSet n := fun x s ↦ by
    refine ⟨(x.2 (σ⁻¹ s)).1, ?_⟩
    have hns : n (σ (σ⁻¹ s)) = n (σ⁻¹ s) := congrFun hn (σ⁻¹ s)
    have hinv : σ (σ⁻¹ s) = s := σ.apply_symm_apply s
    rw [hinv] at hns
    rw [hns]
    exact (x.2 (σ⁻¹ s)).2
  let τ : rectSet n ≃ rectSet n :=
    { toFun := fun x ↦ ⟨tuplePerm σ x.1, hσ x⟩
      invFun := fun x ↦ ⟨tuplePerm σ⁻¹ x.1, hσinv x⟩
      left_inv := fun x ↦ Subtype.ext (funext fun s ↦ by simp)
      right_inv := fun x ↦ Subtype.ext (funext fun s ↦ by simp) }
  let x₀ := (rectSetEquiv n).symm ((Matrix.colMajorEquiv n).symm I)
  let y₀ := (rectSetEquiv n).symm ((Matrix.colMajorEquiv n).symm J)
  have hsum :
      (∑ x : rectSet n, ∑ y : rectSet n,
          if F (τ x) = tpMap n ((Matrix.colMajorEquiv n).symm I) ∧
              F (τ y) = tpMap n ((Matrix.colMajorEquiv n).symm J) then TGrid x y else 0) =
        TGrid (τ.symm x₀) (τ.symm y₀) := by
    rw [← τ.symm.sum_comp]
    have hinner : ∀ x : rectSet n,
        (∑ y : rectSet n, if F (τ (τ.symm x)) = tpMap n ((Matrix.colMajorEquiv n).symm I) ∧
            F (τ y) = tpMap n ((Matrix.colMajorEquiv n).symm J) then
          TGrid (τ.symm x) y else 0) =
        ∑ y : rectSet n, if F x = tpMap n ((Matrix.colMajorEquiv n).symm I) ∧
            F y = tpMap n ((Matrix.colMajorEquiv n).symm J) then
          TGrid (τ.symm x) (τ.symm y) else 0 := by
      intro x
      rw [τ.apply_symm_apply, ← τ.symm.sum_comp]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [τ.apply_symm_apply]
    simp_rw [hinner]
    rw [Finset.sum_eq_single x₀, Finset.sum_eq_single y₀]
    · have hxF : F x₀ = tpMap n ((Matrix.colMajorEquiv n).symm I) :=
        congrArg (tpMap n) ((rectSetEquiv n).apply_symm_apply _)
      have hyF : F y₀ = tpMap n ((Matrix.colMajorEquiv n).symm J) :=
        congrArg (tpMap n) ((rectSetEquiv n).apply_symm_apply _)
      split_ifs with h
      · rfl
      · exact absurd ⟨hxF, hyF⟩ h
    · intro y _ hy
      exact ite_eq_right_iff.mpr fun h ↦
        absurd ((rectSetEquiv n).symm_apply_eq.mpr (tpMap_injective n h.2).symm) hy.symm
    · intro hy
      exact False.elim (hy (Finset.mem_univ y₀))
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦
        absurd ((rectSetEquiv n).symm_apply_eq.mpr (tpMap_injective n h.1).symm) hx.symm
    · intro hx
      exact False.elim (hx (Finset.mem_univ x₀))
  have hcoord : ∀ K : Fin (∏ s, n s),
      (Matrix.colMajorEquiv n).symm
          ((modePermFinEquiv n σ).symm ((finCongr (by rw [hn])).symm K)) =
        rectSetEquiv n (τ.symm ((rectSetEquiv n).symm ((Matrix.colMajorEquiv n).symm K))) := by
    intro K
    set z₀ := (rectSetEquiv n).symm ((Matrix.colMajorEquiv n).symm K)
    have hperm : ∀ s : Fin l,
        ((Matrix.colMajorEquiv n).symm
            ((modePermFinEquiv n σ).symm ((finCongr (by rw [hn])).symm K)) (σ s) : ℕ) =
          (rectSetEquiv n (τ.symm z₀) (σ s) : ℕ) := fun s ↦ by
      have hz₀ : (z₀.1 s).toNat = ((Matrix.colMajorEquiv n).symm K s : ℕ) := Int.toNat_natCast _
      rw [colMajorEquiv_symm_modePerm_apply_perm n σ hn K s, ← hz₀]
      exact congrArg Int.toNat (congrArg z₀.1 (σ.symm_apply_apply s)).symm
    funext u
    have hu := hperm (σ.symm u)
    rw [σ.apply_symm_apply u] at hu
    exact Fin.ext hu
  exact (congrArg₂ (tensorMatEquiv n R T) (hcoord I) (hcoord J)).trans hsum.symm

/-- Converse identification expressing `permOp` on `Set.range (stretchingMap F)` for
`F x = tpMap n (rectSetEquiv n x)` in terms of `permTensorProductMap n \sigma` when `n` is
`\sigma`-invariant. -/
theorem permOp_eq_permTensorProductMap_of_dim_eq {l : ℕ} (n : Fin l → ℕ)
    (σ : Equiv.Perm (Fin l)) (hn : (fun s ↦ n (σ s)) = n)
    [Fintype (rectSet n)]
    (hσ : ∀ x : rectSet n, tuplePerm σ x.1 ∈ rectSet n)
    {R : Type*} [CommRing R]
    (M : Set.range (stretchingMap (fun x : rectSet n ↦ tpMap n (rectSetEquiv n x)) (R := R)))
    (I J : Fin (∏ s, n s)) :
    let F : rectSet n → ℤ := fun x ↦ tpMap n (rectSetEquiv n x)
    let T : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R :=
      (tensorMatEquiv n R).symm
        ((Classical.choose M.2).reindex (rectSetEquiv n) (rectSetEquiv n))
    permOp F σ hσ M
        (tpMap n ((Matrix.colMajorEquiv n).symm I))
        (tpMap n ((Matrix.colMajorEquiv n).symm J)) =
      ((permTensorProductMap n σ (tensorProductMap n T)).reindex
        (finCongr (by rw [hn])) (finCongr (by rw [hn]))) I J := by
  intro F T
  have hsub :
      (tensorMatEquiv n R T).submatrix (rectSetEquiv n) (rectSetEquiv n) =
        Classical.choose M.2 := by
    ext x y
    dsimp only [T]
    rw [Matrix.submatrix_apply, LinearEquiv.apply_symm_apply]
    simp
  have hM :
      M = ⟨stretchingMap F (Classical.choose M.2), ⟨Classical.choose M.2, rfl⟩⟩ :=
    Subtype.ext (Classical.choose_spec M.2).symm
  rw [permTensorProductMap_eq_permOp_of_dim_eq n σ hn hσ T I J, hsub, ← hM]

/-- Counterexample showing that in the Proposition on `R_\sigma`, when `n_1 \neq n_2`,
`R_{\mathrm{swap}}(\rho_{2,3}(E_{1,0}^2 \otimes E_{0,0}^3)) = E_{2,0}^6 \neq E_{3,0}^6 =
\rho_{3,2}(E_{0,0}^3 \otimes E_{1,0}^2)` if `R_{\mathrm{swap}}` acts via `(i_0, i_1) \mapsto
i_1 + 2 i_0` rather than permuting `F_{TP}` coordinates. -/
theorem erratum_permTensorProductMap_unequalDims_false :
    let n : Fin 2 → ℕ := ![2, 3]
    let nRev : Fin 2 → ℕ := ![3, 2]
    let B₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
    let B₂ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 0 0 1
    let FSwap : rectIndex n → ℤ := fun i ↦ (i 1 : ℤ) + 2 * (i 0 : ℤ)
    stretchingMap FSwap (tensorMatEquiv n ℂ (⨂ₜ[ℂ] s : Fin 2, twoMat B₁ B₂ s)) 2 0 ≠
      tensorProductMap nRev (⨂ₜ[ℂ] s : Fin 2, twoMat B₂ B₁ s)
        ⟨2, by decide⟩ ⟨0, by decide⟩ := by
  intro n nRev B₁ B₂ FSwap h
  simp only [stretchingMap_apply, tensorMatEquiv_tprod, Matrix.modeKronOp_apply,
    tensorProductMap_tprod_apply, Fin.prod_univ_two, twoMat_zero, twoMat_one] at h
  have hrhs :
      (Matrix.colMajorEquiv nRev).symm ⟨2, by decide⟩ = twoIdx (2 : Fin 3) (0 : Fin 2) := by
    apply (Matrix.colMajorEquiv nRev).injective; apply Fin.ext
    simp [Matrix.val_colMajorEquiv, Fin.sum_univ_two, nRev]
  have hrhs0 :
      (Matrix.colMajorEquiv nRev).symm ⟨0, by decide⟩ = twoIdx (0 : Fin 3) (0 : Fin 2) := by
    apply (Matrix.colMajorEquiv nRev).injective; apply Fin.ext
    simp [Matrix.val_colMajorEquiv, Fin.sum_univ_two, nRev]
  rw [hrhs, hrhs0] at h
  have hlhs :
      (∑ i : rectIndex n, ∑ j : rectIndex n,
        if FSwap i = 2 ∧ FSwap j = 0 then B₁ (i 0) (j 0) * B₂ (i 1) (j 1) else 0) = 1 := by
    rw [Finset.sum_eq_single (twoIdx (1 : Fin 2) (0 : Fin 3))]
    · rw [Finset.sum_eq_single (twoIdx (0 : Fin 2) (0 : Fin 3))]
      · have hfs1 : FSwap (twoIdx (1 : Fin 2) (0 : Fin 3)) = 2 := by simp [FSwap]
        have hfs0 : FSwap (twoIdx (0 : Fin 2) (0 : Fin 3)) = 0 := by simp [FSwap]
        simp [hfs1, hfs0, B₁, B₂]
      · intro j _ hj
        have hne : B₁ 1 (j 0) * B₂ 0 (j 1) = 0 := by
          set hj0 : Fin 2 := j 0
          set hj1 : Fin 3 := j 1
          have hpair : hj0 ≠ 0 ∨ hj1 ≠ 0 := by
            by_contra hcon
            push Not at hcon
            apply hj; ext s; fin_cases s <;> simp [hj0, hj1, hcon]
          rcases hpair with h0 | h1
          · exact mul_eq_zero_of_left (by simp [B₁, h0.symm]) _
          · exact mul_eq_zero_of_right _ (by simp [B₂, h1.symm])
        simp [hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : B₁ (i 0) (j 0) * B₂ (i 1) (j 1) = 0 := by
        set hi0 : Fin 2 := i 0
        set hi1 : Fin 3 := i 1
        set hj0' : Fin 2 := j 0
        set hj1' : Fin 3 := j 1
        have hpair : hi0 ≠ 1 ∨ hi1 ≠ 0 := by
          by_contra hcon
          push Not at hcon
          apply hi; ext s; fin_cases s <;> simp [hi0, hi1, hcon]
        rcases hpair with h0 | h1
        · exact mul_eq_zero_of_left (by simp [B₁, h0.symm]) _
        · exact mul_eq_zero_of_right _ (by simp [B₂, h1.symm])
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hlhs] at h
  simp [B₁, B₂] at h

/-- **Proposition 4.5(b) (bijectivity)**: `permTensorProductMap n \sigma` is a bijection from
`\mathrm{Mat}(\prod_s n_s)` onto `\mathrm{Mat}(\prod_s n_{\sigma(s)})`. -/
theorem permTensorProductMap_bijective {l : ℕ} (n : Fin l → ℕ) (σ : Equiv.Perm (Fin l))
    (R : Type*) :
    Function.Bijective (permTensorProductMap n σ (R := R)) := by
  let e := modePermFinEquiv n σ
  refine ⟨fun M₁ M₂ h ↦ ?_, fun N ↦ ⟨N.reindex e.symm e.symm, ?_⟩⟩
  · ext I J
    have hIJ := congrFun (congrFun h (e I)) (e J)
    simpa [permTensorProductMap, e] using hIJ
  · ext I J
    simp [permTensorProductMap, e]

/-- **Proposition (b)**: `permTensorProductMap n \sigma` sends matrix units `Matrix.single I J c`
to matrix units `Matrix.single (modePermFinEquiv n \sigma I) (modePermFinEquiv n \sigma J) c`. -/
theorem permTensorProductMap_single {l : ℕ} (n : Fin l → ℕ) (σ : Equiv.Perm (Fin l))
    {R : Type*} [CommSemiring R] (I J : Fin (∏ s, n s)) (c : R) :
    permTensorProductMap n σ (Matrix.single I J c) =
      Matrix.single (modePermFinEquiv n σ I) (modePermFinEquiv n σ J) c := by
  ext I' J'
  simp only [permTensorProductMap, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.single_apply, Equiv.eq_symm_apply, eq_comm]

/-- **Proposition (b) (isometry)**: `permTensorProductMap n \sigma` preserves the Frobenius inner
product `\sum_{I,J} star (M I J) * N I J`. -/
theorem permTensorProductMap_isometry {l : ℕ} (n : Fin l → ℕ) (σ : Equiv.Perm (Fin l))
    {R : Type*} [CommSemiring R] [Star R]
    (M N : Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R) :
    (∑ I', ∑ J', star (permTensorProductMap n σ M I' J') * permTensorProductMap n σ N I' J') =
      ∑ I, ∑ J, star (M I J) * N I J := by
  simp only [permTensorProductMap, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← (modePermFinEquiv n σ).symm.sum_comp]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← (modePermFinEquiv n σ).symm.sum_comp]

/-- Non-degenerate witness for `isSimilar_tensorProductMap_tprod` (Corollary
`cor:RhoProperties-star`(b)) on `n = ![2, 3]` over `ℂ` with distinct non-diagonal factor
matrices `C_0 \neq D_0` and `C_1 \neq D_1`. -/
theorem isSimilar_tensorProductMap_tprod_witness :
    let U₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let U₀inv : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; 0, 1]
    let U₁ : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 1; 0, 1, 0; 0, 0, 1]
    let U₁inv : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, -1; 0, 1, 0; 0, 0, 1]
    let C₀ : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 3]
    let C₁ : Matrix (Fin 3) (Fin 3) ℂ := !![5, 0, 0; 0, 7, 0; 0, 0, 11]
    let C := twoMat C₀ C₁
    let D := twoMat (U₀ * C₀ * U₀inv) (U₁ * C₁ * U₁inv)
    C 0 ≠ D 0 ∧ C 1 ≠ D 1 ∧
      Matrix.IsSimilar (tensorProductMap ![2, 3] (⨂ₜ[ℂ] s : Fin 2, C s))
        (tensorProductMap ![2, 3] (⨂ₜ[ℂ] s : Fin 2, D s)) := by
  intro U₀ U₀inv U₁ U₁inv C₀ C₁ C D
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h (0 : Fin 2)) (1 : Fin 2)
    simp [C, D, C₀, U₀, U₀inv] at h01
    norm_num at h01
  · intro h
    have h02 := congrFun (congrFun h (0 : Fin 3)) (2 : Fin 3)
    simp [C, D, C₁, U₁, U₁inv] at h02
    norm_num at h02
  · have hU₀ : U₀ * U₀inv = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp [Fin.isValue, U₀, U₀inv]
    have hU₀' : U₀inv * U₀ = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp [Fin.isValue, U₀, U₀inv]
    have hU₁ : U₁ * U₁inv = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp [Fin.isValue, U₁, U₁inv]
    have hU₁' : U₁inv * U₁ = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp [Fin.isValue, U₁, U₁inv]
    refine isSimilar_tensorProductMap_tprod ![2, 3] fun s ↦ ?_
    fin_cases s <;> dsimp only
    · exact ⟨⟨U₀, U₀inv, hU₀, hU₀'⟩, rfl⟩
    · exact ⟨⟨U₁, U₁inv, hU₁, hU₁'⟩, rfl⟩

/-- Non-degenerate witness for `permTensorProductMap` on `Fin 3` with the 3-cycle
`\sigma = (0\;1\;2)` (so `\sigma \neq \sigma^{-1}`), verifying both the unequal-dimension
action on `n = ![2, 3, 5]` and similarity on uniform dimensions `n' = fun _ : Fin 3 ↦ 2`. -/
theorem permTensorProductMap_witness :
    let σ : Equiv.Perm (Fin 3) :=
      ⟨![1, 2, 0], ![2, 0, 1], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
    let n : Fin 3 → ℕ := ![2, 3, 5]
    let B : ∀ s : Fin 3, Matrix (Fin (n s)) (Fin (n s)) ℂ := fun s ↦
      match s with
      | ⟨0, _⟩ => Matrix.single (1 : Fin 2) (0 : Fin 2) 1
      | ⟨1, _⟩ => Matrix.single (2 : Fin 3) (1 : Fin 3) 1
      | ⟨2, _⟩ => Matrix.single (0 : Fin 5) (4 : Fin 5) 1
    let n' : Fin 3 → ℕ := fun _ ↦ 2
    let B' : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![Matrix.single 0 1 1, Matrix.single 1 0 1, Matrix.single 0 0 1]
    σ ≠ σ⁻¹ ∧
      (fun s ↦ n (σ s)) = ![3, 5, 2] ∧
      permTensorProductMap n σ (tensorProductMap n (⨂ₜ[ℂ] s, B s)) =
        tensorProductMap (fun s ↦ n (σ s)) (⨂ₜ[ℂ] s, B (σ s)) ∧
      Matrix.IsSimilar (tensorProductMap n' (⨂ₜ[ℂ] s, B' s))
        ((permTensorProductMap n' σ (tensorProductMap n' (⨂ₜ[ℂ] s, B' s))).reindex
          (finCongr rfl) (finCongr rfl)) := by
  intro σ n B n' B'
  refine ⟨?_, ?_, permTensorProductMap_tprod n σ B,
    isSimilar_permTensorProductMap_of_dim_eq n' σ rfl _⟩
  · intro h
    have h0 := congrFun (congrArg DFunLike.coe h) 0
    simp [σ] at h0
  · ext s
    fin_cases s <;> rfl

end AdjointSimilarityAndPerm

end Papers.arxiv_2302_03160
