module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Wang, "Locally Optimal Eigenvectors of
   Regular Simplex Tensors", arXiv:2303.00274, https://arxiv.org/abs/2303.00274v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.StructuredTensor.RobustEigenvector
public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Preliminaries, Tensor Eigenpairs, and Regular Simplex Frames & Tensors

This module formalizes the background preliminaries, tensor eigenpair theory, and regular simplex
frame and tensor constructions of Lei Wang, *"Locally Optimal Eigenvectors of Regular Simplex
Tensors"* (`arXiv:2303.00274v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_00274.matrixDirectSum`: matrix direct sum $\mathbf{A} \oplus \mathbf{B}$ on
  `Fin (n₁ + n₂)`.
- `Papers.arxiv_2303_00274.IsComplexEEigenpair`,
  `Papers.arxiv_2303_00274.isComplexEEigenpair_ofReal_iff_isZEigenpair`: complex E-eigenpairs
  and equivalence of real E-eigenpairs with `CubicTensor.IsZEigenpair`.
- `Papers.arxiv_2303_00274.IsRegularSimplexFrame`,
  `Papers.arxiv_2303_00274.exists_isRegularSimplexFrame`,
  `Papers.arxiv_2303_00274.gram_eq_regularSimplexFrame`,
  `Papers.arxiv_2303_00274.mulVec_eq_zero_iff_mem_span_onesVec`: regular simplex frames, general
  existence, Gram formula, and nullspace characterization.
- `Papers.arxiv_2303_00274.regularSimplexTensor`,
  `Papers.arxiv_2303_00274.matContract_regularSimplexTensor_two`,
  `Papers.arxiv_2303_00274.homogForm_regularSimplexTensor_three_four`: regular simplex tensor
  and its order-`2` and `(n, m) = (3, 4)` specializations.

## Source correspondence

Compiled source in `arXiv:2303.00274v1`:
- `local.tex:431-433`: `allOnesMatrix_eq_vecMulVec_onesVec`
- `local.tex:469-504`: `CubicTensor.rankOnePow`,
  `rankOnePow_eq_outerProd_const`
- `local.tex:506-516`: `matrixDirectSum`
- `HOS_tri.tex:127-194`: `IsComplexEEigenpair`,
  `isComplexEEigenpair_ofReal_iff_isZEigenpair`, `sphereLagrangian`, `sphereHessian`,
  `orthProjComplVec`, `projectedSphereHessian`
- `HOS_tri.tex:261-317`:
  `IsRegularSimplexFrame`, `exists_isRegularSimplexFrame`, `gram_eq_regularSimplexFrame`,
  `mulVec_onesVec_eq_zero`, `transpose_mul_mulVec_onesVec_eq_zero`,
  `transpose_mul_mulVec_eq_zero_iff_mem_span_onesVec`, `mulVec_eq_zero_iff_mem_span_onesVec`,
  `regularSimplexTensor`
- `HOS_tri.tex:402-427`: `matContract_regularSimplexTensor_two`,
  `homogForm_regularSimplexTensor_three_four`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_00274

open Filter Topology
open scoped Matrix InnerProductSpace

/-! ### Outer product, matrix direct sum, and local extrema predicates -/

/-- The symmetric rank-one outer power `CubicTensor.rankOnePow m a` coincides with the `m`-fold
outer product `Matrix.outerProd` of the constant factor `a`. -/
theorem rankOnePow_eq_outerProd_const {R : Type*} [CommSemiring R] (m : ℕ) {n : ℕ}
    (a : Fin n → R) :
    CubicTensor.rankOnePow m a = Matrix.outerProd (fun _ : Fin m ↦ a) := by
  ext idx
  simp [Matrix.outerProd_apply]

/-- The direct sum $\mathbf{A} \oplus \mathbf{B}$ of an `n₁ × n₁` matrix `A` and an `n₂ × n₂`
matrix `B`, indexed by `Fin (n₁ + n₂)` via `finSumFinEquiv`. -/
def matrixDirectSum {R : Type*} [Zero R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

theorem matrixDirectSum_def {R : Type*} [Zero R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    matrixDirectSum A B =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B) := by rfl

@[simp]
theorem submatrix_finSumFinEquiv_matrixDirectSum {R : Type*} [Zero R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    (matrixDirectSum A B).submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks A 0 0 B := by
  ext i j
  simp [matrixDirectSum_def]

theorem reindex_symm_matrixDirectSum {R : Type*} [Zero R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (matrixDirectSum A B) =
      Matrix.fromBlocks A 0 0 B := by
  simp

@[simp]
theorem matrixDirectSum_castAdd_castAdd {R : Type*} [Zero R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) (i j : Fin n₁) :
    matrixDirectSum A B (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) = A i j := by
  simp [matrixDirectSum_def, finSumFinEquiv_symm_apply_castAdd]

@[simp]
theorem matrixDirectSum_castAdd_natAdd {R : Type*} [Zero R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R)
    (i : Fin n₁) (j : Fin n₂) :
    matrixDirectSum A B (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) = 0 := by
  simp [matrixDirectSum_def, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

@[simp]
theorem matrixDirectSum_natAdd_castAdd {R : Type*} [Zero R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R)
    (i : Fin n₂) (j : Fin n₁) :
    matrixDirectSum A B (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) = 0 := by
  simp [matrixDirectSum_def, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

@[simp]
theorem matrixDirectSum_natAdd_natAdd {R : Type*} [Zero R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) (i j : Fin n₂) :
    matrixDirectSum A B (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) = B i j := by
  simp [matrixDirectSum_def, finSumFinEquiv_symm_apply_natAdd]

theorem isSymm_matrixDirectSum {R : Type*} [Zero R] {n₁ n₂ : ℕ}
    {A : Matrix (Fin n₁) (Fin n₁) R} {B : Matrix (Fin n₂) (Fin n₂) R}
    (hA : A.IsSymm) (hB : B.IsSymm) : (matrixDirectSum A B).IsSymm := by
  ext i j
  simp only [matrixDirectSum_def, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  obtain ⟨i', hi⟩ := finSumFinEquiv.surjective i
  obtain ⟨j', hj⟩ := finSumFinEquiv.surjective j
  subst hi hj
  simp only [Equiv.symm_apply_apply]
  rcases i' with i₁ | i₂ <;> rcases j' with j₁ | j₂
  · simpa using hA.apply i₁ j₁
  · simp
  · simp
  · simpa using hB.apply i₂ j₂

/-- Strict local maximizer of `f` on `S`: `x ∈ S` and `f y < f x` for all `y ∈ S \ {x}` near `x`. -/
def IsStrictLocalMaxOn {E : Type*} [TopologicalSpace E] (f : E → ℝ) (S : Set E) (x : E) : Prop :=
  x ∈ S ∧ ∀ᶠ y in 𝓝 x, y ∈ S → y ≠ x → f y < f x

theorem isStrictLocalMaxOn_def {E : Type*} [TopologicalSpace E] (f : E → ℝ) (S : Set E) (x : E) :
    IsStrictLocalMaxOn f S x = (x ∈ S ∧ ∀ᶠ y in 𝓝 x, y ∈ S → y ≠ x → f y < f x) := by rfl

@[simp]
theorem isStrictLocalMaxOn_iff {E : Type*} [TopologicalSpace E] (f : E → ℝ) (S : Set E) (x : E) :
    IsStrictLocalMaxOn f S x ↔ x ∈ S ∧ ∀ᶠ y in 𝓝 x, y ∈ S → y ≠ x → f y < f x := by rfl

theorem isStrictLocalMaxOn_iff_isStrictLocalMinOn_neg {E : Type*} [TopologicalSpace E]
    (f : E → ℝ) (S : Set E) (x : E) :
    IsStrictLocalMaxOn f S x ↔ Optimization.IsStrictLocalMinOn (fun y ↦ -f y) S x := by
  simp [neg_lt_neg_iff]

theorem IsStrictLocalMaxOn.isLocalMaxOn {E : Type*} [TopologicalSpace E] {f : E → ℝ} {S : Set E}
    {x : E} (h : IsStrictLocalMaxOn f S x) : IsLocalMaxOn f S x := by
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
  filter_upwards [h.2] with y hy hyS
  by_cases hyx : y = x
  · simp [hyx]
  · exact (hy hyS hyx).le

/-- Constrained saddle point of `f` on `S`: a feasible point `x ∈ S` that is neither a local
maximizer nor a local minimizer of `f` on `S`. -/
def IsSaddlePointOn {E : Type*} [TopologicalSpace E] (f : E → ℝ) (S : Set E) (x : E) : Prop :=
  x ∈ S ∧ ¬ IsLocalMaxOn f S x ∧ ¬ IsLocalMinOn f S x

theorem isSaddlePointOn_def {E : Type*} [TopologicalSpace E] (f : E → ℝ) (S : Set E) (x : E) :
    IsSaddlePointOn f S x = (x ∈ S ∧ ¬ IsLocalMaxOn f S x ∧ ¬ IsLocalMinOn f S x) := by rfl

@[simp]
theorem isSaddlePointOn_iff {E : Type*} [TopologicalSpace E] (f : E → ℝ) (S : Set E) (x : E) :
    IsSaddlePointOn f S x ↔ x ∈ S ∧ ¬ IsLocalMaxOn f S x ∧ ¬ IsLocalMinOn f S x := by rfl

theorem isSaddlePointOn_iff_forall_nhds {E : Type*} [TopologicalSpace E] (f : E → ℝ) (S : Set E)
    (x : E) :
    IsSaddlePointOn f S x ↔
      x ∈ S ∧ ∀ U ∈ 𝓝 x, (∃ y ∈ U ∩ S, f x < f y) ∧ (∃ z ∈ U ∩ S, f z < f x) := by
  rw [isSaddlePointOn_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [IsLocalMaxOn, IsLocalMinOn, IsMaxFilter, IsMinFilter, eventually_nhdsWithin_iff,
    eventually_nhdsWithin_iff]
  constructor
  · rintro ⟨hmax, hmin⟩ U hU
    constructor
    · by_contra! hall
      exact hmax (Filter.mem_of_superset hU fun y hyU hyS ↦ hall y ⟨hyU, hyS⟩)
    · by_contra! hall
      exact hmin (Filter.mem_of_superset hU fun z hzU hzS ↦ hall z ⟨hzU, hzS⟩)
  · intro h
    refine ⟨fun hmax ↦ ?_, fun hmin ↦ ?_⟩
    · obtain ⟨⟨y, ⟨hyU, hyS⟩, hy⟩, _⟩ := h _ hmax
      exact not_le_of_gt hy (hyU hyS)
    · obtain ⟨_, ⟨z, ⟨hzU, hzS⟩, hz⟩⟩ := h _ hmin
      exact not_le_of_gt hz (hzU hzS)

/-! ### Complex and real E-eigenpairs, sphere Lagrangian, and projected Hessian -/

/-- Scalar extension of a real `CubicTensor m d ℝ` to `CubicTensor m d ℂ`. -/
def complexifyTensor {m d : ℕ} (S : CubicTensor m d ℝ) : CubicTensor m d ℂ :=
  fun idx ↦ (S idx : ℂ)

theorem complexifyTensor_def {m d : ℕ} (S : CubicTensor m d ℝ) :
    complexifyTensor S = fun idx ↦ (S idx : ℂ) := by rfl

@[simp]
theorem complexifyTensor_apply {m d : ℕ} (S : CubicTensor m d ℝ) (idx : Fin m → Fin d) :
    complexifyTensor S idx = (S idx : ℂ) := by rfl

/-- Complex E-eigenpair predicate: `(lam, v) ∈ ℂ × ℂ^d` is an E-eigenpair of `S ∈ T^m(ℝ^d)` if
`v ⬝ᵥ v = 1` and `(complexifyTensor S).vecContract v = lam • v`. -/
def IsComplexEEigenpair {m d : ℕ} (S : CubicTensor m d ℝ) (lam : ℂ) (v : Fin d → ℂ) : Prop :=
  v ⬝ᵥ v = 1 ∧ (complexifyTensor S).vecContract v = lam • v

theorem isComplexEEigenpair_def {m d : ℕ} (S : CubicTensor m d ℝ) (lam : ℂ) (v : Fin d → ℂ) :
    IsComplexEEigenpair S lam v = (v ⬝ᵥ v = 1 ∧ (complexifyTensor S).vecContract v = lam • v) := by
  rfl

@[simp]
theorem isComplexEEigenpair_iff {m d : ℕ} (S : CubicTensor m d ℝ) (lam : ℂ) (v : Fin d → ℂ) :
    IsComplexEEigenpair S lam v ↔ v ⬝ᵥ v = 1 ∧ (complexifyTensor S).vecContract v = lam • v := by
  rfl

/-- Real E-eigenpairs of `IsComplexEEigenpair` coincide with `CubicTensor.IsZEigenpair`. -/
theorem isComplexEEigenpair_ofReal_iff_isZEigenpair {m d : ℕ} (S : CubicTensor m d ℝ)
    (lam : ℝ) (v : Fin d → ℝ) :
    IsComplexEEigenpair S (lam : ℂ) (fun i ↦ (v i : ℂ)) ↔ S.IsZEigenpair lam v := by
  rw [isComplexEEigenpair_iff, CubicTensor.isZEigenpair_iff]
  have hdot : (fun i ↦ (v i : ℂ)) ⬝ᵥ (fun i ↦ (v i : ℂ)) = ((v ⬝ᵥ v : ℝ) : ℂ) := by
    simp [dotProduct]
  have hvec : (complexifyTensor S).vecContract (fun i ↦ (v i : ℂ)) =
      fun i ↦ ((S.vecContract v i : ℝ) : ℂ) := by
    ext i
    rw [CubicTensor.vecContract_apply, CubicTensor.vecContract_apply]
    by_cases hm : 0 < m
    · simp only [hm, ↓reduceDIte, complexifyTensor_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      split_ifs <;> simp
    · simp [hm]
  refine and_congr ?_ ?_
  · rw [hdot, ← Complex.ofReal_one, Complex.ofReal_inj]
  · rw [hvec]
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      simp only [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul] at hi
      exact Complex.ofReal_injective hi
    · intro h
      ext i
      rw [h]
      simp

/-- Sphere-constrained Lagrangian `L(v, λ) = (1 / m) * S.homogForm v + (λ / 2) * (1 - v ⬝ᵥ v)`. -/
noncomputable def sphereLagrangian {m d : ℕ} (S : CubicTensor m d ℝ) (v : Fin d → ℝ)
    (lam : ℝ) : ℝ :=
  (1 / (m : ℝ)) * S.homogForm v + (lam / 2) * (1 - v ⬝ᵥ v)

theorem sphereLagrangian_def {m d : ℕ} (S : CubicTensor m d ℝ) (v : Fin d → ℝ) (lam : ℝ) :
    sphereLagrangian S v lam = (1 / (m : ℝ)) * S.homogForm v + (lam / 2) * (1 - v ⬝ᵥ v) := by rfl

@[simp]
theorem sphereLagrangian_apply {m d : ℕ} (S : CubicTensor m d ℝ) (v : Fin d → ℝ) (lam : ℝ) :
    sphereLagrangian S v lam = (1 / (m : ℝ)) * S.homogForm v + (lam / 2) * (1 - v ⬝ᵥ v) := by rfl

/-- Hessian matrix of `sphereLagrangian` with respect to `v`:
`H(v) = (m - 1) • S.matContract v - λ • 1`. -/
def sphereHessian {m d : ℕ} (S : CubicTensor m d ℝ) (lam : ℝ) (v : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((m : ℝ) - 1) • S.matContract v - lam • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem sphereHessian_def {m d : ℕ} (S : CubicTensor m d ℝ) (lam : ℝ) (v : Fin d → ℝ) :
    sphereHessian S lam v =
      ((m : ℝ) - 1) • S.matContract v - lam • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

@[simp]
theorem sphereHessian_apply {m d : ℕ} (S : CubicTensor m d ℝ) (lam : ℝ) (v : Fin d → ℝ)
    (i j : Fin d) :
    sphereHessian S lam v i j =
      ((m : ℝ) - 1) * S.matContract v i j - lam * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  simp [sphereHessian_def]

/-- Orthogonal complement projector `P_v^⊥ = I_d - v vᵀ` onto `{w | v ⬝ᵥ w = 0}` for unit `v`. -/
def orthProjComplVec {d : ℕ} (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - Matrix.vecMulVec v v

theorem orthProjComplVec_def {d : ℕ} (v : Fin d → ℝ) :
    orthProjComplVec v = 1 - Matrix.vecMulVec v v := by rfl

@[simp]
theorem orthProjComplVec_apply {d : ℕ} (v : Fin d → ℝ) (i j : Fin d) :
    orthProjComplVec v i j = (1 : Matrix (Fin d) (Fin d) ℝ) i j - v i * v j := by
  simp [orthProjComplVec_def, Matrix.vecMulVec_apply]

theorem isSymm_orthProjComplVec {d : ℕ} (v : Fin d → ℝ) : (orthProjComplVec v).IsSymm := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.transpose_apply, hij, eq_comm, mul_comm]

theorem orthProjComplVec_mul_self {d : ℕ} {v : Fin d → ℝ} (hv : v ∈ CubicTensor.l2UnitSphere d) :
    orthProjComplVec v * orthProjComplVec v = orthProjComplVec v := by
  have hv1 : ∑ k : Fin d, v k * v k = 1 := by
    simpa [dotProduct] using CubicTensor.mem_l2UnitSphere_iff.mp hv
  ext i j
  simp only [Matrix.mul_apply, orthProjComplVec_apply]
  have h1 : ∑ k : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) i k - v i * v k) *
      ((1 : Matrix (Fin d) (Fin d) ℝ) k j - v k * v j) =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j - 2 * (v i * v j) +
        (v i * v j) * ∑ k : Fin d, v k * v k := by
    calc ∑ k : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) i k - v i * v k) *
          ((1 : Matrix (Fin d) (Fin d) ℝ) k j - v k * v j)
      _ = ∑ k : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) k j -
            (1 : Matrix (Fin d) (Fin d) ℝ) i k * (v k * v j) -
            (v i * v k) * (1 : Matrix (Fin d) (Fin d) ℝ) k j +
            (v i * v j) * (v k * v k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (1 : Matrix (Fin d) (Fin d) ℝ) i j - 2 * (v i * v j) +
            (v i * v j) * ∑ k : Fin d, v k * v k := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have ha : ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i k *
              (1 : Matrix (Fin d) (Fin d) ℝ) k j = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
            change (1 * 1 : Matrix (Fin d) (Fin d) ℝ) i j = _
            simp
          have hb : ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i k * (v k * v j) =
              v i * v j := by
            simp [Matrix.one_apply]
          have hc : ∑ k : Fin d, (v i * v k) * (1 : Matrix (Fin d) (Fin d) ℝ) k j =
              v i * v j := by
            simp [Matrix.one_apply]
          rw [ha, hb, hc]
          ring
  rw [h1, hv1]
  ring

/-- Projected sphere Hessian `K = P_v^⊥ H(v) P_v^⊥`. -/
def projectedSphereHessian {m d : ℕ} (S : CubicTensor m d ℝ) (lam : ℝ) (v : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  orthProjComplVec v * sphereHessian S lam v * orthProjComplVec v

theorem projectedSphereHessian_def {m d : ℕ} (S : CubicTensor m d ℝ) (lam : ℝ) (v : Fin d → ℝ) :
    projectedSphereHessian S lam v =
      orthProjComplVec v * sphereHessian S lam v * orthProjComplVec v := by rfl

/-! ### Regular simplex frame and regular simplex tensor -/

/-- The all-ones vector $\mathbf{1}_n \in \mathbb{R}^n$. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

theorem onesVec_def (n : ℕ) : onesVec n = fun _ ↦ 1 := by rfl

@[simp]
theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := by rfl

@[simp]
theorem dotProduct_onesVec_self (n : ℕ) : onesVec n ⬝ᵥ onesVec n = (n : ℝ) := by
  simp [dotProduct]

/-- The `m × p` all-ones matrix `Matrix.allOnesMatrix (Fin m) (Fin p)` equals the rank-one outer
product `Matrix.vecMulVec (onesVec m) (onesVec p)`. -/
theorem allOnesMatrix_eq_vecMulVec_onesVec (m p : ℕ) :
    (Matrix.allOnesMatrix (Fin m) (Fin p) : Matrix (Fin m) (Fin p) ℝ) =
      Matrix.vecMulVec (onesVec m) (onesVec p) := by
  ext i j
  simp [Matrix.allOnesMatrix_apply, Matrix.vecMulVec_apply]

/-- A matrix `W : Matrix (Fin (n - 1)) (Fin n) ℝ` is a regular simplex frame if it is a
`(n / (n - 1), 1, 1 / (n - 1))` regular simplex equiangular tight frame. -/
def IsRegularSimplexFrame (n : ℕ) (W : Matrix (Fin (n - 1)) (Fin n) ℝ) : Prop :=
  W.IsRegularSimplexETF (n / (n - 1 : ℝ)) 1 (1 / (n - 1 : ℝ))

theorem isRegularSimplexFrame_def (n : ℕ) (W : Matrix (Fin (n - 1)) (Fin n) ℝ) :
    IsRegularSimplexFrame n W =
      W.IsRegularSimplexETF (n / (n - 1 : ℝ)) 1 (1 / (n - 1 : ℝ)) := by rfl

@[simp]
theorem isRegularSimplexFrame_iff (n : ℕ) (W : Matrix (Fin (n - 1)) (Fin n) ℝ) :
    IsRegularSimplexFrame n W ↔
      W.IsRegularSimplexETF (n / (n - 1 : ℝ)) 1 (1 / (n - 1 : ℝ)) := by rfl

/-- For every `n ≥ 2`, there exists a regular simplex frame `W : Matrix (Fin (n - 1)) (Fin n) ℝ`. -/
theorem exists_isRegularSimplexFrame {n : ℕ} (hn : 2 ≤ n) :
    ∃ W : Matrix (Fin (n - 1)) (Fin n) ℝ, IsRegularSimplexFrame n W := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hdiv_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos hn_pos hn1_pos
  let oneLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (onesVec n)
  have hone_ne : oneLp ≠ 0 := by
    intro h0
    have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, by omega⟩) h0
    simp [oneLp] at this
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ℝ ∙ oneLp
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Kᗮ
  have hfinK : Module.finrank ℝ K = 1 := finrank_span_singleton hone_ne
  have hfinE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hfinH : Module.finrank ℝ H = n - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    rw [hfinK, hfinE] at hsum
    change 1 + Module.finrank ℝ H = n at hsum
    omega
  let b : OrthonormalBasis (Fin (n - 1)) ℝ H := (stdOrthonormalBasis ℝ H).reindex (finCongr hfinH)
  let c : ℝ := Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))
  have hc_sq : c ^ 2 = (n : ℝ) / ((n : ℝ) - 1) := Real.sq_sqrt hdiv_pos.le
  let W : Matrix (Fin (n - 1)) (Fin n) ℝ :=
    Matrix.of fun i j ↦ c * (b i : EuclideanSpace ℝ (Fin n)) j
  refine ⟨W, ?_⟩
  rw [isRegularSimplexFrame_iff, Matrix.isRegularSimplexETF_iff, Matrix.isSimplexETF_iff,
    Matrix.isETF_iff, Matrix.isTightFrameMatrix_iff, Matrix.isEquiangular_iff]
  let ej : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ WithLp.toLp 2 (fun x : Fin n ↦ if x = j then (1 : ℝ) else 0)
  have hp_mem : ∀ j : Fin n, ej j - ((1 / (n : ℝ)) • oneLp) ∈ H := fun j ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ej, oneLp,
      Finset.sum_sub_distrib, hn_pos.ne']
  let p : Fin n → H := fun j ↦ ⟨ej j - ((1 / (n : ℝ)) • oneLp), hp_mem j⟩
  have hbi_orth : ∀ i : Fin (n - 1), ∑ j : Fin n, (b i : EuclideanSpace ℝ (Fin n)) j = 0 :=
    fun i ↦ by
      have hmem : (b i : EuclideanSpace ℝ (Fin n)) ∈ Kᗮ := (b i).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
      simpa [EuclideanSpace.inner_eq_star_dotProduct, oneLp, dotProduct] using hmem
  have hinner_bi_p : ∀ (i : Fin (n - 1)) (j : Fin n),
      ⟪b i, p j⟫_ℝ = (b i : EuclideanSpace ℝ (Fin n)) j := fun i j ↦ by
    change ⟪(b i : EuclideanSpace ℝ (Fin n)), ej j - ((1 / (n : ℝ)) • oneLp)⟫_ℝ = _
    rw [inner_sub_right, inner_smul_right]
    have h1 : ⟪(b i : EuclideanSpace ℝ (Fin n)), ej j⟫_ℝ =
        (b i : EuclideanSpace ℝ (Fin n)) j := by
      simp [ej, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have h2 : ⟪(b i : EuclideanSpace ℝ (Fin n)), oneLp⟫_ℝ = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, oneLp, dotProduct] using hbi_orth i
    rw [h1, h2, mul_zero, sub_zero]
  have hcol_inner : ∀ j k : Fin n,
      ⟪W.frameCol j, W.frameCol k⟫_ℝ =
        ((n : ℝ) / ((n : ℝ) - 1)) * ((if j = k then (1 : ℝ) else 0) - 1 / (n : ℝ)) := by
    intro j k
    have hlhs : ⟪W.frameCol j, W.frameCol k⟫_ℝ =
        c ^ 2 * ∑ i : Fin (n - 1), ⟪p j, b i⟫_ℝ * ⟪b i, p k⟫_ℝ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.frameCol_apply, W,
        Matrix.of_apply, star_trivial, real_inner_comm (b _) (p j), hinner_bi_p]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlhs, hc_sq, b.sum_inner_mul_inner (p j) (p k)]
    congr 1
    have hinner_pk : ⟪p j, p k⟫_ℝ = ∑ x : Fin n,
        ((if x = k then (1 : ℝ) else 0) - 1 / (n : ℝ) * 1) *
        ((if x = j then (1 : ℝ) else 0) - 1 / (n : ℝ) * 1) := by
      change ⟪ej j - ((1 / (n : ℝ)) • oneLp), ej k - ((1 / (n : ℝ)) • oneLp)⟫_ℝ = _
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ej, oneLp]
    rw [hinner_pk]
    have hsum_single : ∀ r : Fin n, ∑ x : Fin n, (if x = r then (1 : ℝ) else 0) = 1 := fun r ↦ by
      simp
    have hsum_jk : ∑ x : Fin n, (if x = k then (1 : ℝ) else 0) * (if x = j then 1 else 0) =
        if j = k then 1 else 0 := by
      rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hxj])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      by_cases hjk : j = k <;> simp [hjk]
    calc ∑ x : Fin n, ((if x = k then (1 : ℝ) else 0) - 1 / (n : ℝ) * 1) *
          ((if x = j then (1 : ℝ) else 0) - 1 / (n : ℝ) * 1)
      _ = (∑ x : Fin n, (if x = k then (1 : ℝ) else 0) * (if x = j then 1 else 0)) -
          (1 / (n : ℝ)) * (∑ x : Fin n, (if x = k then (1 : ℝ) else 0)) -
          (1 / (n : ℝ)) * (∑ x : Fin n, (if x = j then (1 : ℝ) else 0)) +
          ∑ _x : Fin n, (1 / (n : ℝ)) ^ 2 := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (if j = k then (1 : ℝ) else 0) - 1 / (n : ℝ) := by
        rw [hsum_jk, hsum_single k, hsum_single j]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
        ring
  refine ⟨⟨⟨⟨hdiv_pos, ?_⟩, zero_lt_one, by positivity, ?_, ?_⟩, ?_⟩, ?_⟩
  · ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, W, Matrix.of_apply,
      Matrix.smul_apply, RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul]
    have hrow : ∑ j : Fin n, (c * (b i₁ : EuclideanSpace ℝ (Fin n)) j) *
        (c * (b i₂ : EuclideanSpace ℝ (Fin n)) j) = c ^ 2 * ⟪b i₁, b i₂⟫_ℝ := by
      change _ = c ^ 2 * ⟪(b i₁ : EuclideanSpace ℝ (Fin n)), (b i₂ : EuclideanSpace ℝ (Fin n))⟫_ℝ
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrow, hc_sq, orthonormal_iff_ite.mp b.orthonormal]
    by_cases h12 : i₁ = i₂ <;> simp [h12, Matrix.one_apply]
  · intro j
    rw [← real_inner_self_eq_norm_sq, hcol_inner j j]
    simp only [↓reduceIte]
    field_simp [hn_pos.ne', hn1_pos.ne']
  · intro j k hjk
    rw [hcol_inner j k]
    simp only [hjk, ↓reduceIte, zero_sub, Real.norm_eq_abs]
    have hval : (n : ℝ) / ((n : ℝ) - 1) * -(1 / (n : ℝ)) = -(1 / ((n : ℝ) - 1)) := by
      field_simp [hn_pos.ne', hn1_pos.ne']
    rw [hval, abs_neg, abs_of_pos (div_pos zero_lt_one hn1_pos)]
  · simp [Fintype.card_fin]; omega
  · intro j k hjk
    rw [hcol_inner j k]
    simp only [hjk, ↓reduceIte, zero_sub, RCLike.ofReal_real_eq_id, id_eq]
    field_simp [hn_pos.ne', hn1_pos.ne']

/-- Tightness equation `W * Wᵀ = (n / (n - 1)) • I_{n-1}` for a regular simplex frame. -/
theorem mul_transpose_regularSimplexFrame {n : ℕ} {W : Matrix (Fin (n - 1)) (Fin n) ℝ}
    (hW : IsRegularSimplexFrame n W) :
    W * Wᵀ = ((n : ℝ) / ((n : ℝ) - 1)) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) := by
  have ht := hW.isSimplexETF.isETF.isTightFrameMatrix.2
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using ht

/-- Gram matrix identity for a regular simplex frame:
`Wᵀ * W = (n / (n - 1)) • (I_n - (1 / n) • J_n)`. -/
theorem gram_eq_regularSimplexFrame {n : ℕ} (hn : 2 ≤ n) {W : Matrix (Fin (n - 1)) (Fin n) ℝ}
    (hW : IsRegularSimplexFrame n W) :
    Wᵀ * W = ((n : ℝ) / ((n : ℝ) - 1)) •
      ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / (n : ℝ)) • Matrix.allOnesMatrix (Fin n) (Fin n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  ext j k
  have hgram : (Wᵀ * W) j k = ⟪W.frameCol j, W.frameCol k⟫_ℝ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.inner_frameCol_eq_conjTranspose_mul W j k).symm
  rw [hgram]
  by_cases hjk : j = k
  · subst hjk
    rw [real_inner_self_eq_norm_sq, hW.isSimplexETF.isETF.isEquiangular.norm_frameCol_sq]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one]
    field_simp [hn_pos.ne', hn1_pos.ne']
  · rw [hW.inner_frameCol_of_ne hjk]
    simp only [RCLike.ofReal_real_eq_id, id_eq, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply_ne hjk, Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one, zero_sub]
    field_simp [hn_pos.ne', hn1_pos.ne']

/-- The columns of a regular simplex frame sum to zero: `W *ᵥ onesVec n = 0`. -/
theorem mulVec_onesVec_eq_zero {n : ℕ} (hn : 2 ≤ n) {W : Matrix (Fin (n - 1)) (Fin n) ℝ}
    (hW : IsRegularSimplexFrame n W) : W *ᵥ onesVec n = 0 := by
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  have hsum := hW.sum_frameCol_eq_zero
  ext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin (n - 1)) ↦ x i) hsum
  simpa [Matrix.mulVec, dotProduct, Matrix.frameCol_apply] using hi

/-- The Gram matrix of a regular simplex frame annihilates `onesVec n`:
`(Wᵀ * W) *ᵥ onesVec n = 0`. -/
theorem transpose_mul_mulVec_onesVec_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W) :
    (Wᵀ * W) *ᵥ onesVec n = 0 := by
  rw [← Matrix.mulVec_mulVec, mulVec_onesVec_eq_zero hn hW, Matrix.mulVec_zero]

/-- For a regular simplex frame `W` (`n ≥ 2`), the nullspace of `Wᵀ * W` is spanned by
`onesVec n`. -/
theorem transpose_mul_mulVec_eq_zero_iff_mem_span_onesVec {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W) (u : Fin n → ℝ) :
    (Wᵀ * W) *ᵥ u = 0 ↔ u ∈ Submodule.span ℝ {onesVec n} := by
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hu
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hcoef_ne : (n : ℝ) / ((n : ℝ) - 1) ≠ 0 := (div_pos hn_pos hn1_pos).ne'
    rw [gram_eq_regularSimplexFrame hn hW, Matrix.smul_mulVec] at hu
    have hsub : ((1 : Matrix (Fin n) (Fin n) ℝ) -
        (1 / (n : ℝ)) • Matrix.allOnesMatrix (Fin n) (Fin n)) *ᵥ u = 0 :=
      (smul_eq_zero.mp hu).resolve_left hcoef_ne
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hsub
    refine ⟨(1 / (n : ℝ)) * (onesVec n ⬝ᵥ u), ?_⟩
    ext i
    have hi := congrFun hsub i
    have hall : (Matrix.allOnesMatrix (Fin n) (Fin n) *ᵥ u) i = onesVec n ⬝ᵥ u := by
      simp [Matrix.mulVec, dotProduct]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hall] at hi
    simp only [Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
    linarith
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, transpose_mul_mulVec_onesVec_eq_zero hn hW, smul_zero]

/-- For a regular simplex frame `W` (`n ≥ 2`), the nullspace of `W` is spanned by `onesVec n` and
coincides with the nullspace of `Wᵀ * W`. -/
theorem mulVec_eq_zero_iff_mem_span_onesVec {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W) (u : Fin n → ℝ) :
    W *ᵥ u = 0 ↔ u ∈ Submodule.span ℝ {onesVec n} := by
  rw [← transpose_mul_mulVec_eq_zero_iff_mem_span_onesVec hn hW]
  constructor
  · intro h
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  · intro h
    have hdot : (W *ᵥ u) ⬝ᵥ (W *ᵥ u) = 0 := by
      have hvt : (W *ᵥ u) ᵥ* W = Wᵀ *ᵥ (W *ᵥ u) := by
        ext j
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      calc (W *ᵥ u) ⬝ᵥ (W *ᵥ u)
        _ = ((W *ᵥ u) ᵥ* W) ⬝ᵥ u := Matrix.dotProduct_mulVec (W *ᵥ u) W u
        _ = (Wᵀ *ᵥ (W *ᵥ u)) ⬝ᵥ u := by rw [hvt]
        _ = ((Wᵀ * W) *ᵥ u) ⬝ᵥ u := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h, zero_dotProduct]
    ext i
    have hsq : ∑ k : Fin (n - 1), (W *ᵥ u) k ^ 2 = 0 := by simpa [dotProduct, sq] using hdot
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg ((W *ᵥ u) k))).mp hsq i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi0

/-- The order-`m` symmetric tensor `S = ∑_{j=1}^n w_j^{\circ m} ∈ T^m(ℝ^{n-1})` generated by the
columns of a frame matrix `W`. -/
def regularSimplexTensor (m : ℕ) {n : ℕ} (W : Matrix (Fin (n - 1)) (Fin n) ℝ) :
    CubicTensor m (n - 1) ℝ :=
  CubicTensor.frameTensor m W

theorem regularSimplexTensor_def (m : ℕ) {n : ℕ} (W : Matrix (Fin (n - 1)) (Fin n) ℝ) :
    regularSimplexTensor m W = CubicTensor.frameTensor m W := by rfl

theorem isSymmetric_regularSimplexTensor (m : ℕ) {n : ℕ} (W : Matrix (Fin (n - 1)) (Fin n) ℝ) :
    (regularSimplexTensor m W).IsSymmetric :=
  CubicTensor.isSymmetric_frameTensor m W

@[simp]
theorem homogForm_regularSimplexTensor (m : ℕ) {n : ℕ} (W : Matrix (Fin (n - 1)) (Fin n) ℝ)
    (v : Fin (n - 1) → ℝ) :
    (regularSimplexTensor m W).homogForm v = ∑ j : Fin n, ((Wᵀ *ᵥ v) j) ^ m := by
  rw [regularSimplexTensor_def, CubicTensor.homogForm_frameTensor]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.mulVec, dotProduct]

@[simp]
theorem vecContract_regularSimplexTensor {m n : ℕ} (hm : 0 < m)
    (W : Matrix (Fin (n - 1)) (Fin n) ℝ) (v : Fin (n - 1) → ℝ) :
    (regularSimplexTensor m W).vecContract v = W *ᵥ (fun j ↦ ((Wᵀ *ᵥ v) j) ^ (m - 1)) := by
  ext i
  rw [regularSimplexTensor_def, CubicTensor.vecContract_frameTensor hm]
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

@[simp]
theorem matContract_regularSimplexTensor {m n : ℕ} (hm : 2 ≤ m)
    (W : Matrix (Fin (n - 1)) (Fin n) ℝ) (v : Fin (n - 1) → ℝ) :
    (regularSimplexTensor m W).matContract v =
      ∑ j : Fin n, ((Wᵀ *ᵥ v) j) ^ (m - 2) •
        Matrix.vecMulVec (fun i ↦ W i j) (fun i ↦ W i j) := by
  rw [regularSimplexTensor_def, CubicTensor.matContract_frameTensor hm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.mulVec, dotProduct]

/-- For `m = 2`, the matrix contraction of `regularSimplexTensor 2 W` equals
`(n / (n - 1)) • I_{n-1}`. -/
theorem matContract_regularSimplexTensor_two {n : ℕ} {W : Matrix (Fin (n - 1)) (Fin n) ℝ}
    (hW : IsRegularSimplexFrame n W) (v : Fin (n - 1) → ℝ) :
    (regularSimplexTensor 2 W).matContract v =
      ((n : ℝ) / ((n : ℝ) - 1)) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) := by
  ext i k
  rw [matContract_regularSimplexTensor (le_refl 2), ← mul_transpose_regularSimplexFrame hW]
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]

/-- For `(n, m) = (3, 4)`, the homogeneous form `(regularSimplexTensor 4 W).homogForm v` equals
`(9 / 8) * (v ⬝ᵥ v) ^ 2`, and is therefore constant `9 / 8` on `CubicTensor.l2UnitSphere 2`. -/
theorem homogForm_regularSimplexTensor_three_four {W : Matrix (Fin 2) (Fin 3) ℝ}
    (hW : IsRegularSimplexFrame 3 W) (v : Fin 2 → ℝ) :
    (regularSimplexTensor 4 (n := 3) W).homogForm v = (9 / 8 : ℝ) * (v ⬝ᵥ v) ^ 2 := by
  have hW' : W.IsRegularSimplexETF (3 / 2) 1 (1 / 2) := by
    convert (isRegularSimplexFrame_iff 3 W).mp hW using 1 <;> norm_num
  exact CubicTensor.homogForm_frameTensor_three_four hW' v

end Papers.arxiv_2303_00274
