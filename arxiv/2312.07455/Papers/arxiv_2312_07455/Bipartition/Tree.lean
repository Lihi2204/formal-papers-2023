module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, "Solving
   high-dimensional Fokker-Planck equation with functional hierarchical tensor",
   arXiv:2312.07455, https://arxiv.org/abs/2312.07455. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.RealTensor
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Dyadic Hierarchical Bipartition, Forward Map, and Unfolding Matrices

Formalization of index subvector restrictions (Section 1.2), the functional tensor forward map
and multidimensional `L^2` Parseval identity (Section 2.1), the recursive dyadic bipartition
tree, and bipartition unfolding matrices (Section 2.2) from Xun Tang and Lexing Ying,
*Solving high-dimensional Fokker-Planck equation with functional hierarchical tensor*.

## Main declarations

* `Papers.arxiv_2312_07455.subvec`, `Papers.arxiv_2312_07455.glueSubvec`,
  `Papers.arxiv_2312_07455.splitSubvecEquiv`: subvector restriction and complement gluing.
* `Papers.arxiv_2312_07455.basisEvalVec`, `Papers.arxiv_2312_07455.tensorBasisProd`,
  `Papers.arxiv_2312_07455.functionalTensorEval`,
  `Papers.arxiv_2312_07455.functionalTensorEval_eq_inner`,
  `Papers.arxiv_2312_07455.integral_tensorBasisProd_mul`,
  `Papers.arxiv_2312_07455.integral_functionalTensorEval_mul`: functional tensor forward map
  and multidimensional `L^2` inner-product identity under univariate orthonormality.
* `Papers.arxiv_2312_07455.dyadicBlock`, `Papers.arxiv_2312_07455.leftChild`,
  `Papers.arxiv_2312_07455.rightChild`, `Papers.arxiv_2312_07455.dyadicBlock_eq_union_children`:
  dyadic hierarchical bipartition and recursive refinement.
* `Papers.arxiv_2312_07455.leftBranch`, `Papers.arxiv_2312_07455.rightBranch`,
  `Papers.arxiv_2312_07455.restBranch`, `Papers.arxiv_2312_07455.bipartitionUnfold`,
  `Papers.arxiv_2312_07455.rank_bipartitionUnfold_le_iff_exists_sum`:
  branch index sets and bipartition unfolding rank equivalence.

## Source correspondence

* Section 1.2: `subvec`, `glueSubvec`, `splitSubvecEquiv`.
* Section 2.1: `basisEvalVec`, `tensorBasisProd`, `functionalTensorEval`,
  `functionalTensorEval_eq_inner`, `integral_functionalTensorEval_mul`, `dyadicBlock`,
  `dyadicBlock_card`, `disjoint_dyadicBlock`, `biUnion_dyadicBlock`,
  `dyadicBlock_eq_union_children`.
* Section 2.2: `leftBranch`, `rightBranch`, `restBranch`, `bipartitionUnfold`,
  `rank_bipartitionUnfold_le_iff`, `rank_bipartitionUnfold_le_iff_exists_sum`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix
open MeasureTheory PaperLib

namespace Papers.arxiv_2312_07455

/-! ### 1. Section 1.2: Subvectors and complements -/

section Subvectors

/-- Restriction of a `d`-dimensional vector `x : Fin d → α` to an index subset `S`. -/
def subvec {d : ℕ} {α : Type*} (S : Finset (Fin d)) (x : Fin d → α) : S → α :=
  fun j ↦ x j.1

/-- Definitional formula for `subvec`. -/
theorem subvec_def {d : ℕ} {α : Type*} (S : Finset (Fin d)) (x : Fin d → α) :
    subvec S x = fun j ↦ x j.1 := rfl

/-- Entrywise evaluation of `subvec`. -/
@[simp, grind =]
theorem subvec_apply {d : ℕ} {α : Type*} (S : Finset (Fin d)) (x : Fin d → α) (j : S) :
    subvec S x j = x j.1 := rfl

/-- Gluing a subvector `u : S → α` on `S` and `v : Sᶜ → α` on `Sᶜ` into `Fin d → α`. -/
def glueSubvec {d : ℕ} {α : Type*} (S : Finset (Fin d))
    (u : S → α) (v : (Sᶜ : Finset (Fin d)) → α) (j : Fin d) : α :=
  if hj : j ∈ S then u ⟨j, hj⟩ else v ⟨j, Finset.mem_compl.mpr hj⟩

/-- Definitional formula for `glueSubvec`. -/
theorem glueSubvec_def {d : ℕ} {α : Type*} (S : Finset (Fin d))
    (u : S → α) (v : (Sᶜ : Finset (Fin d)) → α) (j : Fin d) :
    glueSubvec S u v j =
      if hj : j ∈ S then u ⟨j, hj⟩ else v ⟨j, Finset.mem_compl.mpr hj⟩ := rfl

/-- Evaluating `glueSubvec` at an index `j ∈ S`. -/
@[simp, grind =]
theorem glueSubvec_of_mem {d : ℕ} {α : Type*} (S : Finset (Fin d))
    (u : S → α) (v : (Sᶜ : Finset (Fin d)) → α) {j : Fin d} (hj : j ∈ S) :
    glueSubvec S u v j = u ⟨j, hj⟩ := dite_eq_left hj

/-- Evaluating `glueSubvec` at an index `j ∉ S`. -/
@[simp, grind =]
theorem glueSubvec_of_not_mem {d : ℕ} {α : Type*} (S : Finset (Fin d))
    (u : S → α) (v : (Sᶜ : Finset (Fin d)) → α) {j : Fin d} (hj : j ∉ S) :
    glueSubvec S u v j = v ⟨j, Finset.mem_compl.mpr hj⟩ := dite_eq_right hj

/-- Gluing `subvec S x` and `subvec Sᶜ x` recovers `x`. -/
@[simp]
theorem glueSubvec_subvec {d : ℕ} {α : Type*} (S : Finset (Fin d)) (x : Fin d → α) :
    glueSubvec S (subvec S x) (subvec Sᶜ x) = x := by
  ext j; by_cases hj : j ∈ S <;> simp [hj]

/-- Restricting `glueSubvec S u v` to `S` recovers `u`. -/
@[simp]
theorem subvec_glueSubvec {d : ℕ} {α : Type*} (S : Finset (Fin d))
    (u : S → α) (v : (Sᶜ : Finset (Fin d)) → α) :
    subvec S (glueSubvec S u v) = u := by
  ext ⟨j, hj⟩; simp [hj]

/-- Restricting `glueSubvec S u v` to `Sᶜ` recovers `v`. -/
@[simp]
theorem subvec_compl_glueSubvec {d : ℕ} {α : Type*} (S : Finset (Fin d))
    (u : S → α) (v : (Sᶜ : Finset (Fin d)) → α) :
    subvec Sᶜ (glueSubvec S u v) = v := by
  ext ⟨j, hj⟩; simp [Finset.mem_compl.mp hj]

/-- Canonical bijection splitting `Fin d → α` into `(S → α) × (Sᶜ → α)`. -/
def splitSubvecEquiv (d : ℕ) (α : Type*) (S : Finset (Fin d)) :
    (Fin d → α) ≃ (S → α) × ((Sᶜ : Finset (Fin d)) → α) where
  toFun x := (subvec S x, subvec Sᶜ x)
  invFun p := glueSubvec S p.1 p.2
  left_inv x := glueSubvec_subvec S x
  right_inv p := Prod.ext (subvec_glueSubvec S p.1 p.2) (subvec_compl_glueSubvec S p.1 p.2)

/-- Forward evaluation of `splitSubvecEquiv`. -/
@[simp, grind =]
theorem splitSubvecEquiv_apply (d : ℕ) (α : Type*) (S : Finset (Fin d)) (x : Fin d → α) :
    splitSubvecEquiv d α S x = (subvec S x, subvec Sᶜ x) := rfl

/-- Inverse evaluation of `splitSubvecEquiv`. -/
@[simp, grind =]
theorem splitSubvecEquiv_symm_apply (d : ℕ) (α : Type*) (S : Finset (Fin d))
    (p : (S → α) × ((Sᶜ : Finset (Fin d)) → α)) :
    (splitSubvecEquiv d α S).symm p = glueSubvec S p.1 p.2 := rfl

end Subvectors

/-! ### 2. Section 2.1: Functional tensor network forward map and L² Parseval identity -/

section ForwardMap

/-- Univariate basis evaluation vector `\vec{\Psi}(t) = [\psi_0(t), \ldots, \psi_{n-1}(t)]`. -/
def basisEvalVec {n : ℕ} (ψ : Fin n → ℝ → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i ↦ ψ i t

/-- Definitional formula for `basisEvalVec`. -/
theorem basisEvalVec_def {n : ℕ} (ψ : Fin n → ℝ → ℝ) (t : ℝ) :
    basisEvalVec ψ t = fun i ↦ ψ i t := rfl

/-- Coordinate evaluation of `basisEvalVec`. -/
@[simp, grind =]
theorem basisEvalVec_apply {n : ℕ} (ψ : Fin n → ℝ → ℝ) (t : ℝ) (i : Fin n) :
    basisEvalVec ψ t i = ψ i t := rfl

/-- Tensor-product basis function `∏ j, ψ (I j) (x j)`. -/
def tensorBasisProd {d n : ℕ} (ψ : Fin n → ℝ → ℝ) (I : Fin d → Fin n) (x : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, ψ (I j) (x j)

/-- Definitional formula for `tensorBasisProd`. -/
theorem tensorBasisProd_def {d n : ℕ} (ψ : Fin n → ℝ → ℝ) (I : Fin d → Fin n)
    (x : Fin d → ℝ) :
    tensorBasisProd ψ I x = ∏ j : Fin d, ψ (I j) (x j) := rfl

/-- Evaluation formula for `tensorBasisProd`. -/
@[simp, grind =]
theorem tensorBasisProd_apply {d n : ℕ} (ψ : Fin n → ℝ → ℝ) (I : Fin d → Fin n)
    (x : Fin d → ℝ) :
    tensorBasisProd ψ I x = ∏ j : Fin d, ψ (I j) (x j) := rfl

/-- Functional tensor network forward map `p(x) = ∑ I, C I * ∏ j, ψ (I j) (x j)`. -/
def functionalTensorEval {d n : ℕ} (ψ : Fin n → ℝ → ℝ) (C : (Fin d → Fin n) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ I : Fin d → Fin n, C I * tensorBasisProd ψ I x

/-- Definitional formula for `functionalTensorEval`. -/
theorem functionalTensorEval_def {d n : ℕ} (ψ : Fin n → ℝ → ℝ) (C : (Fin d → Fin n) → ℝ)
    (x : Fin d → ℝ) :
    functionalTensorEval ψ C x = ∑ I : Fin d → Fin n, C I * tensorBasisProd ψ I x := rfl

/-- Evaluating the zero coefficient tensor yields `0`. -/
@[simp]
theorem functionalTensorEval_zero {d n : ℕ} (ψ : Fin n → ℝ → ℝ) (x : Fin d → ℝ) :
    functionalTensorEval ψ (0 : (Fin d → Fin n) → ℝ) x = 0 := by
  simp [functionalTensorEval_def]

/-- Additivity of `functionalTensorEval` in the coefficient tensor. -/
theorem functionalTensorEval_add {d n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (C₁ C₂ : (Fin d → Fin n) → ℝ) (x : Fin d → ℝ) :
    functionalTensorEval ψ (C₁ + C₂) x =
      functionalTensorEval ψ C₁ x + functionalTensorEval ψ C₂ x := by
  simp only [functionalTensorEval_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `functionalTensorEval` in the coefficient tensor. -/
theorem functionalTensorEval_smul {d n : ℕ} (ψ : Fin n → ℝ → ℝ) (a : ℝ)
    (C : (Fin d → Fin n) → ℝ) (x : Fin d → ℝ) :
    functionalTensorEval ψ (a • C) x = a * functionalTensorEval ψ C x := by
  simp only [functionalTensorEval_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Subtraction linearity of `functionalTensorEval` in the coefficient tensor. -/
theorem functionalTensorEval_sub {d n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (C₁ C₂ : (Fin d → Fin n) → ℝ) (x : Fin d → ℝ) :
    functionalTensorEval ψ (C₁ - C₂) x =
      functionalTensorEval ψ C₁ x - functionalTensorEval ψ C₂ x := by
  simp only [functionalTensorEval_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- `functionalTensorEval` agrees with `RealTensor.eval` on `WithLp.toLp 2 C` and the
coordinate basis vectors `basisEvalVec ψ (x j)`. -/
theorem functionalTensorEval_eq_realTensor_eval {d n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (C : (Fin d → Fin n) → ℝ) (x : Fin d → ℝ) :
    functionalTensorEval ψ C x =
      RealTensor.eval (WithLp.toLp 2 C : RealTensor d (fun _ ↦ n))
        (fun j ↦ WithLp.toLp 2 (basisEvalVec ψ (x j))) := by
  rw [RealTensor.eval_eq_sum]
  rfl

/-- Inner-product representation of the functional tensor forward map:
`functionalTensorEval ψ C x = ⟪C, ⨂_{j} \vec{\Psi}(x_j)⟫_ℝ`. -/
theorem functionalTensorEval_eq_inner {d n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (C : (Fin d → Fin n) → ℝ) (x : Fin d → ℝ) :
    functionalTensorEval ψ C x =
      ⟪(WithLp.toLp 2 C : RealTensor d (fun _ ↦ n)),
        RealTensor.outerProd (fun j ↦ WithLp.toLp 2 (basisEvalVec ψ (x j)))⟫_ℝ :=
  (functionalTensorEval_eq_realTensor_eval ψ C x).trans (RealTensor.eval_def _ _)

/-- Evaluating `functionalTensorEval` on a rank-1 separable tensor `∏ j, v j (I j)` yields
the factored product `∏ j, ∑ i, v j i * ψ i (x j)`. -/
theorem functionalTensorEval_separable {d n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (v : Fin d → Fin n → ℝ) (x : Fin d → ℝ) :
    functionalTensorEval ψ (fun I ↦ ∏ j : Fin d, v j (I j)) x =
      ∏ j : Fin d, ∑ i : Fin n, v j i * ψ i (x j) := by
  rw [functionalTensorEval_def]
  simp_rw [tensorBasisProd_def, ← Finset.prod_mul_distrib]
  simpa [Fintype.piFinset_univ] using
    (Fintype.prod_sum (fun (j : Fin d) (i : Fin n) ↦ v j i * ψ i (x j))).symm

/-- Pairwise products of tensor-product basis functions are integrable on the product measure
`Measure.pi (fun _ ↦ μ)` whenever each univariate basis function lies in `L^2(μ)`. -/
theorem integrable_tensorBasisProd_mul {d n : ℕ} {μ : Measure ℝ} [SigmaFinite μ]
    {ψ : Fin n → ℝ → ℝ} (hψ_mem : ∀ i, MemLp (ψ i) 2 μ) (I J : Fin d → Fin n) :
    Integrable (fun x : Fin d → ℝ ↦ tensorBasisProd ψ I x * tensorBasisProd ψ J x)
      (Measure.pi fun _ : Fin d ↦ μ) := by
  have hprod : (fun x : Fin d → ℝ ↦ tensorBasisProd ψ I x * tensorBasisProd ψ J x) =
      fun x ↦ ∏ j : Fin d, (ψ (I j) * ψ (J j)) (x j) := by
    ext x
    simp [← Finset.prod_mul_distrib]
  rw [hprod]
  exact Integrable.fintype_prod fun j ↦ (hψ_mem (I j)).integrable_mul (hψ_mem (J j))

/-- Multidimensional `L^2` orthonormality of the tensor-product basis `tensorBasisProd` under
univariate `L^2(μ)` orthonormality. -/
theorem integral_tensorBasisProd_mul {d n : ℕ} {μ : Measure ℝ} [SigmaFinite μ]
    {ψ : Fin n → ℝ → ℝ} (hψ_orth : ∀ i i', ∫ t, ψ i t * ψ i' t ∂μ = if i = i' then 1 else 0)
    (I J : Fin d → Fin n) :
    ∫ x : Fin d → ℝ, tensorBasisProd ψ I x * tensorBasisProd ψ J x
      ∂(Measure.pi fun _ : Fin d ↦ μ) = if I = J then 1 else 0 := by
  have hprod : (fun x : Fin d → ℝ ↦ tensorBasisProd ψ I x * tensorBasisProd ψ J x) =
      fun x ↦ ∏ j : Fin d, ψ (I j) (x j) * ψ (J j) (x j) := by
    ext x
    simp [← Finset.prod_mul_distrib]
  rw [hprod, integral_fintype_prod_eq_prod (fun j t ↦ ψ (I j) t * ψ (J j) t)]
  simp_rw [hψ_orth]
  by_cases hIJ : I = J
  · subst hIJ
    simp
  · rw [ite_eq_right hIJ]
    have hne : ∃ j : Fin d, I j ≠ J j := by
      by_contra hall
      push Not at hall
      exact hIJ (funext hall)
    obtain ⟨j₀, hj₀⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)

/-- Product of two functional tensor evaluations is integrable on `Measure.pi (fun _ ↦ μ)` when
each univariate basis function lies in `L^2(μ)`. -/
theorem integrable_functionalTensorEval_mul {d n : ℕ} {μ : Measure ℝ} [SigmaFinite μ]
    {ψ : Fin n → ℝ → ℝ} (hψ_mem : ∀ i, MemLp (ψ i) 2 μ)
    (C₁ C₂ : (Fin d → Fin n) → ℝ) :
    Integrable (fun x : Fin d → ℝ ↦ functionalTensorEval ψ C₁ x * functionalTensorEval ψ C₂ x)
      (Measure.pi fun _ : Fin d ↦ μ) := by
  have hexp :
      (fun x : Fin d → ℝ ↦ functionalTensorEval ψ C₁ x * functionalTensorEval ψ C₂ x) =
        fun x ↦ ∑ I : Fin d → Fin n, ∑ J : Fin d → Fin n,
          (C₁ I * C₂ J) * (tensorBasisProd ψ I x * tensorBasisProd ψ J x) := by
    ext x
    rw [functionalTensorEval_def, functionalTensorEval_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ by ring
  rw [hexp]
  refine integrable_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦ ?_
  exact (integrable_tensorBasisProd_mul hψ_mem I J).const_mul (C₁ I * C₂ J)

/-- Multidimensional Parseval / inner-product identity: for `L^2(μ)`-orthonormal univariate basis
functions `ψ`, the `L^2(μ^{\otimes d})` inner product of two functional tensors equals the
Euclidean inner product of their coefficient tensors. -/
theorem integral_functionalTensorEval_mul {d n : ℕ} {μ : Measure ℝ} [SigmaFinite μ]
    {ψ : Fin n → ℝ → ℝ} (hψ_mem : ∀ i, MemLp (ψ i) 2 μ)
    (hψ_orth : ∀ i i', ∫ t, ψ i t * ψ i' t ∂μ = if i = i' then 1 else 0)
    (C₁ C₂ : (Fin d → Fin n) → ℝ) :
    ∫ x : Fin d → ℝ, functionalTensorEval ψ C₁ x * functionalTensorEval ψ C₂ x
      ∂(Measure.pi fun _ : Fin d ↦ μ) = ∑ I : Fin d → Fin n, C₁ I * C₂ I := by
  have hexp :
      (fun x : Fin d → ℝ ↦ functionalTensorEval ψ C₁ x * functionalTensorEval ψ C₂ x) =
        fun x ↦ ∑ I : Fin d → Fin n, ∑ J : Fin d → Fin n,
          (C₁ I * C₂ J) * (tensorBasisProd ψ I x * tensorBasisProd ψ J x) := by
    ext x
    rw [functionalTensorEval_def, functionalTensorEval_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦
    (integrable_tensorBasisProd_mul hψ_mem I J).const_mul (C₁ I * C₂ J)]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [integral_finsetSum _ fun J _ ↦
    (integrable_tensorBasisProd_mul hψ_mem I J).const_mul (C₁ I * C₂ J)]
  have hterm (J : Fin d → Fin n) :
      ∫ x : Fin d → ℝ, (C₁ I * C₂ J) * (tensorBasisProd ψ I x * tensorBasisProd ψ J x)
        ∂(Measure.pi fun _ : Fin d ↦ μ) =
        if J = I then C₁ I * C₂ I else 0 := by
    rw [integral_const_mul, integral_tensorBasisProd_mul hψ_orth I J]
    by_cases hJI : J = I
    · subst hJI; simp
    · have hIJ : I ≠ J := Ne.symm hJI
      simp [hJI, hIJ]
  simp_rw [hterm]
  simp

/-- Squared `L^2(μ^{\otimes d})` norm identity for a functional tensor under univariate
orthonormality. -/
theorem integral_functionalTensorEval_sq {d n : ℕ} {μ : Measure ℝ} [SigmaFinite μ]
    {ψ : Fin n → ℝ → ℝ} (hψ_mem : ∀ i, MemLp (ψ i) 2 μ)
    (hψ_orth : ∀ i i', ∫ t, ψ i t * ψ i' t ∂μ = if i = i' then 1 else 0)
    (C : (Fin d → Fin n) → ℝ) :
    ∫ x : Fin d → ℝ, (functionalTensorEval ψ C x) ^ 2 ∂(Measure.pi fun _ : Fin d ↦ μ) =
      ∑ I : Fin d → Fin n, (C I) ^ 2 := by
  simpa only [sq] using integral_functionalTensorEval_mul hψ_mem hψ_orth C C

end ForwardMap

/-! ### 3. Section 2.1: Dyadic hierarchical bipartition -/

section DyadicBipartition

/-- Dyadic block `I_k^{(l)}` (0-indexed) at level `l ≤ L` and block index `k : Fin (2 ^ l)`,
consisting of coordinates `j : Fin (2 ^ L)` with
`2 ^ (L - l) * k.1 ≤ j.1 < 2 ^ (L - l) * (k.1 + 1)`. -/
def dyadicBlock (L l : ℕ) (_hl : l ≤ L) (k : Fin (2 ^ l)) : Finset (Fin (2 ^ L)) :=
  Finset.univ.filter fun j ↦ 2 ^ (L - l) * k.1 ≤ j.1 ∧ j.1 < 2 ^ (L - l) * (k.1 + 1)

/-- Definitional formula for `dyadicBlock`. -/
theorem dyadicBlock_def (L l : ℕ) (hl : l ≤ L) (k : Fin (2 ^ l)) :
    dyadicBlock L l hl k =
      Finset.univ.filter fun j ↦ 2 ^ (L - l) * k.1 ≤ j.1 ∧ j.1 < 2 ^ (L - l) * (k.1 + 1) := rfl

/-- Membership characterization for `dyadicBlock`. -/
@[simp, grind =]
theorem mem_dyadicBlock {L l : ℕ} (hl : l ≤ L) (k : Fin (2 ^ l)) (j : Fin (2 ^ L)) :
    j ∈ dyadicBlock L l hl k ↔ 2 ^ (L - l) * k.1 ≤ j.1 ∧ j.1 < 2 ^ (L - l) * (k.1 + 1) := by
  simp [dyadicBlock_def]

/-- Equivalent quotient condition for membership in `dyadicBlock`. -/
theorem mem_dyadicBlock_iff_div {L l : ℕ} (hl : l ≤ L) (k : Fin (2 ^ l)) (j : Fin (2 ^ L)) :
    j ∈ dyadicBlock L l hl k ↔ j.1 / 2 ^ (L - l) = k.1 := by
  have hpos : 0 < 2 ^ (L - l) := by positivity
  rw [mem_dyadicBlock]
  constructor
  · rintro ⟨h1, h2⟩
    have hq1 : k.1 ≤ j.1 / 2 ^ (L - l) :=
      (Nat.le_div_iff_mul_le hpos).mpr (by simpa [mul_comm] using h1)
    have hq2 : j.1 / 2 ^ (L - l) < k.1 + 1 :=
      (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [mul_comm] using h2)
    omega
  · intro hdiv
    refine ⟨?_, ?_⟩
    · rw [← hdiv]; exact Nat.mul_div_le j.1 (2 ^ (L - l))
    · rw [← hdiv]; exact Nat.lt_mul_div_succ j.1 hpos

/-- Explicit bijection between `dyadicBlock L l hl k` and `Fin (2 ^ (L - l))`. -/
def dyadicBlockEquiv (L l : ℕ) (hl : l ≤ L) (k : Fin (2 ^ l)) :
    dyadicBlock L l hl k ≃ Fin (2 ^ (L - l)) where
  toFun j := ⟨j.1.1 - 2 ^ (L - l) * k.1, by
    have hm := (mem_dyadicBlock hl k j.1).mp j.2
    have hmul : 2 ^ (L - l) * (k.1 + 1) = 2 ^ (L - l) * k.1 + 2 ^ (L - l) := by ring
    omega⟩
  invFun t := ⟨⟨2 ^ (L - l) * k.1 + t.1, by
    have hpow : 2 ^ L = 2 ^ (L - l) * 2 ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hl]
    have hlt : 2 ^ (L - l) * k.1 + t.1 < 2 ^ (L - l) * (k.1 + 1) := by
      have := t.2; nlinarith
    have hk : 2 ^ (L - l) * (k.1 + 1) ≤ 2 ^ (L - l) * 2 ^ l :=
      Nat.mul_le_mul_left _ k.2
    omega⟩, by
    rw [mem_dyadicBlock]
    refine ⟨Nat.le_add_right _ _, ?_⟩
    have := t.2
    nlinarith⟩
  left_inv j := by
    ext
    have hm := (mem_dyadicBlock hl k j.1).mp j.2
    dsimp
    omega
  right_inv t := by
    ext
    dsimp
    omega

/-- Cardinality of `dyadicBlock L l hl k` is `2 ^ (L - l)`. -/
@[simp]
theorem dyadicBlock_card (L l : ℕ) (hl : l ≤ L) (k : Fin (2 ^ l)) :
    (dyadicBlock L l hl k).card = 2 ^ (L - l) := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_congr (dyadicBlockEquiv L l hl k)

/-- Every dyadic block is nonempty. -/
theorem dyadicBlock_nonempty (L l : ℕ) (hl : l ≤ L) (k : Fin (2 ^ l)) :
    (dyadicBlock L l hl k).Nonempty := by
  rw [← Finset.card_pos, dyadicBlock_card]
  positivity

/-- The root block (`l = 0`) equals `Finset.univ`. -/
@[simp]
theorem dyadicBlock_zero (L : ℕ) :
    dyadicBlock L 0 (Nat.zero_le L) 0 = Finset.univ := by
  ext j
  simp only [mem_dyadicBlock, Nat.sub_zero, Fin.val_zero, mul_zero, zero_le, zero_add, mul_one,
    Finset.mem_univ, iff_true, true_and]
  exact j.2

/-- Leaf blocks (`l = L`) are singletons `{k}`. -/
@[simp]
theorem dyadicBlock_self (L : ℕ) (k : Fin (2 ^ L)) :
    dyadicBlock L L le_rfl k = {k} := by
  ext j
  simp only [mem_dyadicBlock, Nat.sub_self, pow_zero, one_mul, Finset.mem_singleton, Fin.ext_iff]
  omega

/-- Distinct blocks at the same level `l` are pairwise disjoint. -/
theorem disjoint_dyadicBlock {L l : ℕ} (hl : l ≤ L) {k₁ k₂ : Fin (2 ^ l)} (hk : k₁ ≠ k₂) :
    Disjoint (dyadicBlock L l hl k₁) (dyadicBlock L l hl k₂) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [mem_dyadicBlock_iff_div] at hj₁ hj₂
  exact hk (Fin.ext (hj₁.symm.trans hj₂))

/-- Level-`l` dyadic blocks partition `Finset.univ` (`\eqref{eqn: bipartition}`). -/
@[simp]
theorem biUnion_dyadicBlock (L l : ℕ) (hl : l ≤ L) :
    Finset.univ.biUnion (dyadicBlock L l hl) = Finset.univ := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  have hpow : 2 ^ L = 2 ^ l * 2 ^ (L - l) := by
    rw [← pow_add, Nat.add_sub_cancel' hl]
  have hdiv_lt : j.1 / 2 ^ (L - l) < 2 ^ l := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow]
    exact j.2
  refine ⟨⟨j.1 / 2 ^ (L - l), hdiv_lt⟩, ?_⟩
  rw [mem_dyadicBlock_iff_div]

/-- Left child index `2k` (0-indexed) at level `l + 1` of block `k` at level `l`. -/
def leftChild {l : ℕ} (k : Fin (2 ^ l)) : Fin (2 ^ (l + 1)) :=
  ⟨2 * k.1, by rw [pow_succ']; omega⟩

/-- Right child index `2k + 1` (0-indexed) at level `l + 1` of block `k` at level `l`. -/
def rightChild {l : ℕ} (k : Fin (2 ^ l)) : Fin (2 ^ (l + 1)) :=
  ⟨2 * k.1 + 1, by rw [pow_succ']; omega⟩

/-- Definitional formula for `leftChild`. -/
theorem leftChild_def {l : ℕ} (k : Fin (2 ^ l)) :
    (leftChild k).1 = 2 * k.1 := rfl

/-- Definitional formula for `rightChild`. -/
theorem rightChild_def {l : ℕ} (k : Fin (2 ^ l)) :
    (rightChild k).1 = 2 * k.1 + 1 := rfl

/-- Value of `leftChild k`. -/
@[simp, grind =]
theorem leftChild_val {l : ℕ} (k : Fin (2 ^ l)) : (leftChild k).1 = 2 * k.1 := rfl

/-- Value of `rightChild k`. -/
@[simp, grind =]
theorem rightChild_val {l : ℕ} (k : Fin (2 ^ l)) : (rightChild k).1 = 2 * k.1 + 1 := rfl

/-- The left and right children of any block are distinct. -/
theorem leftChild_ne_rightChild {l : ℕ} (k : Fin (2 ^ l)) : leftChild k ≠ rightChild k := by
  intro h
  have hv := congrArg Fin.val h
  simp only [leftChild_val, rightChild_val] at hv
  omega

/-- Left and right child dyadic blocks are disjoint. -/
theorem disjoint_dyadicBlock_children {L l : ℕ} (hl : l + 1 ≤ L) (k : Fin (2 ^ l)) :
    Disjoint (dyadicBlock L (l + 1) hl (leftChild k))
      (dyadicBlock L (l + 1) hl (rightChild k)) :=
  disjoint_dyadicBlock hl (leftChild_ne_rightChild k)

/-- Recursive dyadic refinement: `I_k^{(l)} = I_{2k}^{(l+1)} ∪ I_{2k+1}^{(l+1)}`. -/
theorem dyadicBlock_eq_union_children {L l : ℕ} (hl : l + 1 ≤ L) (k : Fin (2 ^ l)) :
    dyadicBlock L l (Nat.le_of_succ_le hl) k =
      dyadicBlock L (l + 1) hl (leftChild k) ∪ dyadicBlock L (l + 1) hl (rightChild k) := by
  ext j
  have hpow : 2 ^ (L - l) = 2 ^ (L - (l + 1)) * 2 := by
    rw [show L - l = (L - (l + 1)) + 1 by omega, pow_succ]
  have h1 : 2 ^ (L - l) * k.1 = 2 ^ (L - (l + 1)) * (2 * k.1) := by rw [hpow]; ring
  have h2 : 2 ^ (L - l) * (k.1 + 1) = 2 ^ (L - (l + 1)) * (2 * k.1) + 2 * 2 ^ (L - (l + 1)) := by
    rw [hpow]; ring
  have h3 : 2 ^ (L - (l + 1)) * (2 * k.1 + 1) =
      2 ^ (L - (l + 1)) * (2 * k.1) + 2 ^ (L - (l + 1)) := by ring
  have h4 : 2 ^ (L - (l + 1)) * (2 * k.1 + 1 + 1) =
      2 ^ (L - (l + 1)) * (2 * k.1) + 2 * 2 ^ (L - (l + 1)) := by ring
  simp only [mem_dyadicBlock, Finset.mem_union, leftChild_val, rightChild_val, h1, h2, h3, h4]
  omega

end DyadicBipartition

/-! ### 4. Section 2.2: Node branches, bipartition unfoldings, and FHT structure -/

section NodeBranches

/-- Left branch `a(q) = I_{2k}^{(l+1)}` (0-indexed) of node `q = (l, k)`. -/
def leftBranch (L l : ℕ) (hl : l + 1 ≤ L) (k : Fin (2 ^ l)) : Finset (Fin (2 ^ L)) :=
  dyadicBlock L (l + 1) hl (leftChild k)

/-- Right branch `b(q) = I_{2k+1}^{(l+1)}` (0-indexed) of node `q = (l, k)`. -/
def rightBranch (L l : ℕ) (hl : l + 1 ≤ L) (k : Fin (2 ^ l)) : Finset (Fin (2 ^ L)) :=
  dyadicBlock L (l + 1) hl (rightChild k)

/-- Complementary branch `f(q) = [d] \ (a(q) ∪ b(q))` of node `q = (l, k)`. -/
def restBranch (L l : ℕ) (hl : l + 1 ≤ L) (k : Fin (2 ^ l)) : Finset (Fin (2 ^ L)) :=
  (leftBranch L l hl k ∪ rightBranch L l hl k)ᶜ

/-- Definitional formula for `leftBranch`. -/
theorem leftBranch_def (L l : ℕ) (hl : l + 1 ≤ L) (k : Fin (2 ^ l)) :
    leftBranch L l hl k = dyadicBlock L (l + 1) hl (leftChild k) := rfl

/-- Definitional formula for `rightBranch`. -/
theorem rightBranch_def (L l : ℕ) (hl : l + 1 ≤ L) (k : Fin (2 ^ l)) :
    rightBranch L l hl k = dyadicBlock L (l + 1) hl (rightChild k) := rfl

/-- Definitional formula for `restBranch`. -/
theorem restBranch_def (L l : ℕ) (hl : l + 1 ≤ L) (k : Fin (2 ^ l)) :
    restBranch L l hl k = (leftBranch L l hl k ∪ rightBranch L l hl k)ᶜ := rfl

/-- The union of `leftBranch` and `rightBranch` equals the parent dyadic block. -/
@[simp]
theorem leftBranch_union_rightBranch (L l : ℕ) (hl : l + 1 ≤ L) (k : Fin (2 ^ l)) :
    leftBranch L l hl k ∪ rightBranch L l hl k =
      dyadicBlock L l (Nat.le_of_succ_le hl) k :=
  (dyadicBlock_eq_union_children hl k).symm

/-- `restBranch` equals the complement of the parent dyadic block. -/
theorem restBranch_eq_compl (L l : ℕ) (hl : l + 1 ≤ L) (k : Fin (2 ^ l)) :
    restBranch L l hl k = (dyadicBlock L l (Nat.le_of_succ_le hl) k)ᶜ := by
  rw [restBranch_def, leftBranch_union_rightBranch]

/-- `leftBranch` and `rightBranch` are disjoint. -/
theorem disjoint_leftBranch_rightBranch (L l : ℕ) (hl : l + 1 ≤ L) (k : Fin (2 ^ l)) :
    Disjoint (leftBranch L l hl k) (rightBranch L l hl k) :=
  disjoint_dyadicBlock_children hl k

/-- `leftBranch` and `restBranch` are disjoint. -/
theorem disjoint_leftBranch_restBranch (L l : ℕ) (hl : l + 1 ≤ L) (k : Fin (2 ^ l)) :
    Disjoint (leftBranch L l hl k) (restBranch L l hl k) :=
  (disjoint_compl_right : Disjoint (leftBranch L l hl k ∪ rightBranch L l hl k) _).mono_left
    Finset.subset_union_left

/-- `rightBranch` and `restBranch` are disjoint. -/
theorem disjoint_rightBranch_restBranch (L l : ℕ) (hl : l + 1 ≤ L) (k : Fin (2 ^ l)) :
    Disjoint (rightBranch L l hl k) (restBranch L l hl k) :=
  (disjoint_compl_right : Disjoint (leftBranch L l hl k ∪ rightBranch L l hl k) _).mono_left
    Finset.subset_union_right

/-- `(leftBranch, rightBranch, restBranch)` covers `Finset.univ`. -/
theorem leftBranch_union_rightBranch_union_restBranch (L l : ℕ) (hl : l + 1 ≤ L)
    (k : Fin (2 ^ l)) :
    leftBranch L l hl k ∪ rightBranch L l hl k ∪ restBranch L l hl k = Finset.univ := by
  rw [restBranch_def, Finset.union_compl]

/-- At the root (`l = 0`), `restBranch` is empty (`f(root) = ∅`). -/
@[simp]
theorem restBranch_zero (L : ℕ) (hl : 1 ≤ L) :
    restBranch L 0 hl 0 = ∅ := by
  rw [restBranch_eq_compl, dyadicBlock_zero, Finset.compl_univ]

end NodeBranches

section BipartitionUnfolding

/-- Subset-bipartition unfolding matrix `C(i_S; i_{Sᶜ})` of shape
`(S → Fin n) × (Sᶜ → Fin n)` for `C : (Fin d → Fin n) → ℝ`. -/
def bipartitionUnfold {d n : ℕ} (S : Finset (Fin d)) (C : (Fin d → Fin n) → ℝ) :
    Matrix (S → Fin n) ((Sᶜ : Finset (Fin d)) → Fin n) ℝ :=
  Matrix.of fun iS iSc ↦ C (glueSubvec S iS iSc)

/-- Definitional formula for `bipartitionUnfold`. -/
theorem bipartitionUnfold_def {d n : ℕ} (S : Finset (Fin d)) (C : (Fin d → Fin n) → ℝ) :
    bipartitionUnfold S C = Matrix.of fun iS iSc ↦ C (glueSubvec S iS iSc) := rfl

/-- Entrywise evaluation of `bipartitionUnfold`. -/
@[simp, grind =]
theorem bipartitionUnfold_apply {d n : ℕ} (S : Finset (Fin d)) (C : (Fin d → Fin n) → ℝ)
    (iS : S → Fin n) (iSc : (Sᶜ : Finset (Fin d)) → Fin n) :
    bipartitionUnfold S C iS iSc = C (glueSubvec S iS iSc) := rfl

/-- The bipartition unfolding of the zero tensor is the zero matrix. -/
@[simp]
theorem bipartitionUnfold_zero {d n : ℕ} (S : Finset (Fin d)) :
    bipartitionUnfold S (0 : (Fin d → Fin n) → ℝ) = 0 := by
  ext iS iSc; rfl

/-- Additivity of `bipartitionUnfold`. -/
theorem bipartitionUnfold_add {d n : ℕ} (S : Finset (Fin d))
    (C₁ C₂ : (Fin d → Fin n) → ℝ) :
    bipartitionUnfold S (C₁ + C₂) = bipartitionUnfold S C₁ + bipartitionUnfold S C₂ := by
  ext iS iSc; rfl

/-- Scalar homogeneity of `bipartitionUnfold`. -/
theorem bipartitionUnfold_smul {d n : ℕ} (S : Finset (Fin d)) (a : ℝ)
    (C : (Fin d → Fin n) → ℝ) :
    bipartitionUnfold S (a • C) = a • bipartitionUnfold S C := by
  ext iS iSc; rfl

/-- Matrix factorization characterization of `(bipartitionUnfold S C).rank ≤ r`. -/
theorem rank_bipartitionUnfold_le_iff {d n : ℕ} (S : Finset (Fin d))
    (C : (Fin d → Fin n) → ℝ) (r : ℕ) :
    (bipartitionUnfold S C).rank ≤ r ↔
      ∃ (C_bar : Matrix (S → Fin n) (Fin r) ℝ)
        (C_rest : Matrix (Fin r) ((Sᶜ : Finset (Fin d)) → Fin n) ℝ),
        bipartitionUnfold S C = C_bar * C_rest :=
  Matrix.rank_le_iff_exists_eq_mul (bipartitionUnfold S C) r

/-- Pointwise low-rank decomposition (`\eqref{eqn: unfolding matrix of C}`):
`(bipartitionUnfold S C).rank ≤ r` iff
`C i = ∑ θ, C_bar (subvec S i) θ * C_rest θ (subvec Sᶜ i)`. -/
theorem rank_bipartitionUnfold_le_iff_exists_sum {d n : ℕ} (S : Finset (Fin d))
    (C : (Fin d → Fin n) → ℝ) (r : ℕ) :
    (bipartitionUnfold S C).rank ≤ r ↔
      ∃ (C_bar : (S → Fin n) → Fin r → ℝ)
        (C_rest : Fin r → ((Sᶜ : Finset (Fin d)) → Fin n) → ℝ),
        ∀ i : Fin d → Fin n,
          C i = ∑ θ : Fin r, C_bar (subvec S i) θ * C_rest θ (subvec Sᶜ i) := by
  rw [rank_bipartitionUnfold_le_iff]
  constructor
  · rintro ⟨C_bar, C_rest, hfac⟩
    refine ⟨fun u θ ↦ C_bar u θ, fun θ v ↦ C_rest θ v, fun i ↦ ?_⟩
    have h1 := congr_fun (congr_fun hfac (subvec S i)) (subvec Sᶜ i)
    simpa [bipartitionUnfold_apply, Matrix.mul_apply, glueSubvec_subvec] using h1
  · rintro ⟨C_bar, C_rest, hsum⟩
    refine ⟨Matrix.of C_bar, Matrix.of C_rest, ?_⟩
    ext u v
    simpa [bipartitionUnfold_apply, Matrix.mul_apply] using hsum (glueSubvec S u v)

end BipartitionUnfolding

end Papers.arxiv_2312_07455
