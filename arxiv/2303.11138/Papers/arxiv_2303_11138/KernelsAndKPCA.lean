module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Morrison, Benjamin P. Russo,
   Yingzhao Lian, Rushikesh Kamalapurkar, "Fault Detection via Occupation Kernel Principal
   Component Analysis", arXiv:2303.11138 (v2), https://arxiv.org/abs/2303.11138, DOI:
   https://doi.org/10.1109/LCSYS.2023.3287568. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.OccupationKernel.CovariancePCA
public import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Kernel Functions, Reproducing Kernel Hilbert Spaces, and Kernel PCA Background

This module formalizes Section 2 (Background) of Morrison, Russo, Lian, and Kamalapurkar,
*Fault Detection via Occupation Kernel Principal Component Analysis* (`arXiv:2303.11138v2`),
together with the positive-semidefiniteness and reproducing-kernel Hilbert space constructions
for the Gaussian radial basis function, exponential dot-product, and linear kernels used in
the paper's experiments and companion implementation.

## Main declarations

* `Papers.arxiv_2303_11138.IsKernelFunction`: feature-map characterization of a scalar kernel
  $k : X \times X \to \mathbb{R}$, proved equivalent to `Matrix.PosSemidef k` via Kolmogorov
  realization (`isKernelFunction_iff_posSemidef`) and satisfied by inner-product feature maps
  (`isKernelFunction_of_inner_eq`).
* `Papers.arxiv_2303_11138.rkhsReproducingProperty`,
  `Papers.arxiv_2303_11138.rkhsKernel_eq_inner`,
  `Papers.arxiv_2303_11138.rkhsKerFun_apply_eq_kernel`: reproducing property, canonical
  feature-map pairing, and pointwise reproducing-kernel evaluation in a scalar RKHS.
* `Papers.arxiv_2303_11138.pointwiseCovOp`,
  `Papers.arxiv_2303_11138.pointwiseCovMatrix_spectral_theorem`,
  `Papers.arxiv_2303_11138.finrank_range_pointwiseCovOp_eq_of_linearIndependent`,
  `Papers.arxiv_2303_11138.kpcaCovOp`,
  `Papers.arxiv_2303_11138.inner_feature_kpcaCovOp_eq`,
  `Papers.arxiv_2303_11138.kpca_matrixFormCoefficients`,
  `Papers.arxiv_2303_11138.kpca_eigenvector_of_gram_eigenvector`,
  `Papers.arxiv_2303_11138.kpca_eigenfunctions_of_gram_eigenvectors`,
  `Papers.arxiv_2303_11138.kpcaCovOp_spectral_eigenbasis`,
  `Papers.arxiv_2303_11138.nonlinearPrincipalComponent`,
  `Papers.arxiv_2303_11138.kpcaCenteredGram`,
  `Papers.arxiv_2303_11138.kpca_centered_eigenfunctions_of_centeredGram_eigenvectors`:
  covariance operators, spectral diagonalization, rank characterization under linear independence,
  matrix eigenvalue reduction $M \lambda K \alpha = K^2 \alpha$, orthonormal eigenfunction
  reconstruction, finite-rank spectral decomposition, nonlinear principal components, and centered
  Gram KPCA reconstruction.
* `Papers.arxiv_2303_11138.gaussianKernel`, `Papers.arxiv_2303_11138.posSemidef_gaussianKernel`,
  `Papers.arxiv_2303_11138.GaussianRKHS`,
  `Papers.arxiv_2303_11138.continuous_of_mem_gaussianRKHS`,
  `Papers.arxiv_2303_11138.exponentialKernel`,
  `Papers.arxiv_2303_11138.posSemidef_exponentialKernel`,
  `Papers.arxiv_2303_11138.ExponentialRKHS`,
  `Papers.arxiv_2303_11138.continuous_of_mem_exponentialRKHS`,
  `Papers.arxiv_2303_11138.linearKernel`, `Papers.arxiv_2303_11138.posSemidef_linearKernel`,
  `Papers.arxiv_2303_11138.LinearRKHS`,
  `Papers.arxiv_2303_11138.continuous_of_mem_linearRKHS`: positive semidefiniteness, continuity,
  and canonical RKHSs for Gaussian RBF, exponential, and linear kernels.

## Source correspondence

From `main.tex` and companion code
`code/OKPCA/lib/KernelRKHS.m`:

* Section 2.1 (`main.tex:82-83`): `pointwiseCovOp`, `isHermitian_pointwiseCovMatrix`,
  `eigenvalues_pointwiseCovMatrix_nonneg`, `pointwiseCovMatrix_spectral_theorem`,
  `finrank_range_pointwiseCovOp_le`, `finrank_range_pointwiseCovOp_le_sub_one`,
  `finrank_range_pointwiseCovOp_eq_of_linearIndependent`, `mem_span_of_pointwiseCovOp_apply_eq`.
* Section 2.2, Definition 1 (`main.tex:86-88`): `IsKernelFunction`,
  `isKernelFunction_iff_posSemidef`, `isKernelFunction_of_inner_eq`, `isKernelFunction_of_rkhs`.
* Section 2.2, Definition 2 (`main.tex:90-92`): `rkhsEvalFunctional`, `rkhsReproducingProperty`,
  `rkhsKernel_eq_inner`, `rkhsKerFun_apply_eq_kernel`.
* Section 2.2, Eqs. (1) and (2) (`main.tex:95-112`): `kpcaCovOp`, `kpcaCovOp_spectral_eigenbasis`,
  `inner_feature_kpcaCovOp_eq`, `kpca_matrixFormCoefficients`,
  `kpca_eigenvector_of_gram_eigenvector`, `kpca_eigenfunctions_of_gram_eigenvectors`,
  `exists_kpca_gram_eigenvector_decomp`.
* Section 2.2, Definition 3 (`main.tex:113-115`) and Remark 1 (`main.tex:116-118`):
  `nonlinearPrincipalComponent`, `kpcaCenteredGram`, `posSemidef_kpcaCenteredGram`,
  `kpcaCenteredGram_eq_gram_centered`,
  `kpca_centered_eigenfunctions_of_centeredGram_eigenvectors`.
* Section 4 (`main.tex:244, 341`) and `KernelRKHS.m`: `gaussianKernel`, `posSemidef_gaussianKernel`,
  `GaussianRKHS`, `continuous_kernel_gaussianRKHS`, `continuous_of_mem_gaussianRKHS`,
  `exponentialKernel`, `posSemidef_exponentialKernel`, `ExponentialRKHS`,
  `continuous_kernel_exponentialRKHS`, `continuous_of_mem_exponentialRKHS`, `linearKernel`,
  `posSemidef_linearKernel`, `LinearRKHS`, `continuous_kernel_linearRKHS`,
  `continuous_of_mem_linearRKHS`.

## Formalization notes

* Section 2.1 (`main.tex:83`) and Section 2.2 (`main.tex:98`) observe that eigenvectors of the
  covariance matrix/operator lie in the span of the data; this holds for every eigenvector with
  nonzero eigenvalue (`mem_span_of_pointwiseCovOp_apply_eq`, `mem_span_of_kpcaCovOp_apply_eq`),
  whereas eigenvectors with eigenvalue zero may lie in the orthogonal complement.
* Section 2.2 (`main.tex:107-112`) writes $K \alpha = \lambda M \alpha$ alongside the normalization
  $\lambda_k \langle \alpha^{(k)}, \alpha^{(k)} \rangle = 1$ (indexed over $\mathbb{R}^n$ rather
  than $\mathbb{R}^M$); here $\lambda_k$ denotes the Gram eigenvalue
  $K \alpha^{(k)} = \lambda_k \alpha^{(k)}$ (with covariance eigenvalue $\lambda_k / M$) so that the
  reconstructed eigenfunction $v^{(k)}$ has unit norm in $H$. See `Papers.arxiv_2303_11138.Errata`
  for compiling counterexamples and sharp repairs.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_11138

open PaperLib
open scoped Real InnerProductSpace ComplexOrder Matrix

/-! ### Definition 1 & Definition 2: Kernel Functions and Scalar RKHSs -/

section KernelAndRKHS

universe u v

/-- A function `k : X → X → ℝ` is a *kernel function* if there exist a real Hilbert space `H`
and a feature map `Φ : X → H` such that `k x x' = ⟪Φ x', Φ x⟫_ℝ` for all `x, x' : X`. -/
def IsKernelFunction {X : Type u} (k : X → X → ℝ) : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (Φ : X → H), ∀ x x' : X, k x x' = ⟪Φ x', Φ x⟫_ℝ

/-- Unfolding lemma for `IsKernelFunction`. -/
theorem isKernelFunction_def {X : Type u} (k : X → X → ℝ) :
    IsKernelFunction k ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (Φ : X → H), ∀ x x' : X, k x x' = ⟪Φ x', Φ x⟫_ℝ :=
  Iff.rfl

/-- A function `k : X → X → ℝ` is a kernel function if and only if it is positive semidefinite. -/
theorem isKernelFunction_iff_posSemidef {X : Type u} (k : X → X → ℝ) :
    IsKernelFunction k ↔ Matrix.PosSemidef k := by
  constructor
  · rintro ⟨H, _, _, _, Φ, hk⟩
    have hinner : ∀ x x' : X, ⟪Φ x, Φ x'⟫_ℝ = k x x' := fun x x' ↦ by
      rw [real_inner_comm, hk x x']
    exact TauCeti.posSemidef_of_inner_eq hinner
  · intro hk
    refine ⟨Matrix.PosSemidef.KolmogorovSpace hk, inferInstance, inferInstance, inferInstance,
      Matrix.PosSemidef.kolmogorovFeature hk, fun x x' ↦ ?_⟩
    rw [Matrix.PosSemidef.inner_kolmogorovFeature hk x' x]
    simpa using hk.isHermitian.apply x' x

/-- Any function `k : X → X → ℝ` realized as inner products `k x x' = ⟪Φ x', Φ x⟫_ℝ` in any real
inner product space `H` (in an arbitrary universe `v` and without assuming completeness) is a
kernel function. -/
theorem isKernelFunction_of_inner_eq {X : Type u} {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : X → H) {k : X → X → ℝ}
    (hk : ∀ x x' : X, k x x' = ⟪Φ x', Φ x⟫_ℝ) : IsKernelFunction k :=
  (isKernelFunction_iff_posSemidef k).mpr
    (TauCeti.posSemidef_of_inner_eq (Φ₀ := Φ) fun x x' ↦ by rw [real_inner_comm, hk x x'])

/-- Any kernel function is symmetric in its two arguments. -/
theorem IsKernelFunction.symm {X : Type u} {k : X → X → ℝ}
    (hk : IsKernelFunction k) (x x' : X) : k x x' = k x' x := by
  rcases hk with ⟨H, _, _, _, Φ, hΦ⟩
  rw [hΦ x x', hΦ x' x, real_inner_comm]

/-- The point-evaluation continuous linear functional `E_x(g) = g x` on a scalar RKHS `H` over
`X`. -/
def rkhsEvalFunctional {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (x : X) : H →L[ℝ] ℝ :=
  RKHS.eval H x

/-- Pointwise evaluation of `rkhsEvalFunctional`. -/
@[simp, grind =]
theorem rkhsEvalFunctional_apply {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] (x : X) (g : H) :
    rkhsEvalFunctional H x g = g x := by
  rw [rkhsEvalFunctional, RKHS.eval_apply]

/-- The reproducing property `⟪g, k_x⟫_ℝ = g x` for the reproducing kernel element
`k_x = RKHS.kerFun H x 1` in a complete scalar RKHS `H` over `X`. -/
theorem rkhsReproducingProperty {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (g : H) (x : X) :
    ⟪g, RKHS.kerFun H x 1⟫_ℝ = g x := by
  simp

/-- In a complete scalar RKHS `H` over `X`, the scalar reproducing kernel
`k(x, y) = RKHS.kernel H x y 1` equals `⟪RKHS.kerFun H y 1, RKHS.kerFun H x 1⟫_ℝ`. -/
theorem rkhsKernel_eq_inner {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (x y : X) :
    RKHS.kernel H x y 1 = ⟪RKHS.kerFun H y 1, RKHS.kerFun H x 1⟫_ℝ := by
  simp

/-- Pointwise evaluation `(RKHS.kerFun H x 1) y = RKHS.kernel H y x 1` of the reproducing kernel
element in a complete scalar RKHS `H` over `X`. -/
theorem rkhsKerFun_apply_eq_kernel {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (x y : X) :
    (RKHS.kerFun H x 1) y = RKHS.kernel H y x 1 := by
  rw [RKHS.kerFun_apply]

/-- The scalar reproducing kernel of any complete scalar RKHS on `X` is a kernel function realized
by the canonical feature map `x ↦ RKHS.kerFun H x 1`. -/
theorem isKernelFunction_of_rkhs {X : Type u} (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] :
    IsKernelFunction (fun x y : X ↦ RKHS.kernel H x y 1) :=
  ⟨H, inferInstance, inferInstance, inferInstance, fun x ↦ RKHS.kerFun H x 1,
    rkhsKernel_eq_inner⟩

/-- Uniqueness of the reproducing kernel element `k_x = RKHS.kerFun H x 1` in a complete scalar RKHS
`H` over `X` (by Riesz representation). -/
theorem rkhsReproducingKernel_unique {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (x : X) {u : H} (hu : ∀ g : H, ⟪g, u⟫_ℝ = g x) :
    u = RKHS.kerFun H x 1 := by
  apply ext_inner_left ℝ
  intro g
  rw [hu g, rkhsReproducingProperty]

/-- **Moore–Aronszajn existence**: every positive-semidefinite kernel `k : X → X → ℝ` admits a
reproducing kernel Hilbert space `H` over `X` whose scalar kernel is `k` and whose canonical
feature map `Φ x = RKHS.kerFun H x 1` satisfies `k x y = ⟪Φ y, Φ x⟫_ℝ`. -/
theorem mooreAronszajn_rkhs_realization {X : Type u} {k : X → X → ℝ} (hk : Matrix.PosSemidef k) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H X ℝ),
      (∀ x y : X, RKHS.kernel H x y 1 = k x y) ∧
      (∀ x y : X, k x y = ⟪RKHS.kerFun H y 1, RKHS.kerFun H x 1⟫_ℝ) := by
  have : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk⟩
  refine ⟨RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator k),
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro x y
    rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]
  · intro x y
    rw [← rkhsKernel_eq_inner, RKHS.OfKernel.kernel_ofKernel,
      TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

/-- **Moore–Aronszajn uniqueness**: any two complete scalar RKHSs `H₁` and `H₂` over `X` with the
same scalar kernel `k` are linearly isometric via a map preserving pointwise function values. -/
theorem mooreAronszajn_rkhs_unique {X : Type*} {k : X → X → ℝ}
    (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [RKHS ℝ H₁ X ℝ] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [RKHS ℝ H₂ X ℝ]
    (hk₁ : ∀ x y : X, RKHS.kernel H₁ x y 1 = k x y)
    (hk₂ : ∀ x y : X, RKHS.kernel H₂ x y 1 = k x y) :
    ∃ U : H₁ ≃ₗᵢ[ℝ] H₂, ∀ (f : H₁) (x : X), U f x = f x := by
  refine (RKHS.exists_linearIsometryEquiv_coe_eq_iff_kernel_eq
    (𝕜 := ℝ) (X := X) (V := ℝ) (H₁ := H₁) (H₂ := H₂)).mpr ?_
  funext x y
  refine ContinuousLinearMap.ext fun (z : ℝ) ↦ ?_
  have h1 : RKHS.kernel H₁ x y z = z * k x y := by
    calc
      RKHS.kernel H₁ x y z = RKHS.kernel H₁ x y (z • (1 : ℝ)) := by simp
      _ = z * k x y := by rw [map_smul, hk₁ x y, smul_eq_mul]
  have h2 : RKHS.kernel H₂ x y z = z * k x y := by
    calc
      RKHS.kernel H₂ x y z = RKHS.kernel H₂ x y (z • (1 : ℝ)) := by simp
      _ = z * k x y := by rw [map_smul, hk₂ x y, smul_eq_mul]
  rw [h1, h2]

end KernelAndRKHS

/-! ### Section 2.1 & 2.2: Pointwise PCA and Feature-Space KPCA -/

section PCAAndKPCA

/-- Empirical covariance operator `C = M⁻¹ • ∑ j, (x j ⊗ x j)` for `M` observations in `ℝ^n`
(`EuclideanSpace ℝ (Fin n)`). -/
@[expose]
def pointwiseCovOp {n M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  InnerProductSpace.featureCovOp x

/-- Definitional expansion of `pointwiseCovOp`. -/
theorem pointwiseCovOp_def {n M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    pointwiseCovOp x = InnerProductSpace.featureCovOp x := rfl

/-- Action of `pointwiseCovOp x` on a vector `v ∈ ℝ^n`:
`C v = (1 / M) ∑ j, ⟪x j, v⟫_ℝ • x j`. -/
@[simp, grind =]
theorem pointwiseCovOp_apply {n M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    pointwiseCovOp x v = ((M : ℝ)⁻¹) • ∑ j : Fin M, ⟪x j, v⟫_ℝ • x j := by
  simp [pointwiseCovOp_def, InnerProductSpace.featureCovOp_apply]

/-- Empirical covariance matrix `C = (1 / M) ∑ j, x_j x_jᵀ ∈ ℝ^{n × n}` for `M` observations in
`EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def pointwiseCovMatrix {n M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ ((M : ℝ)⁻¹) * ∑ j : Fin M, x j a * x j b

/-- Entrywise evaluation of `pointwiseCovMatrix`. -/
@[simp, grind =]
theorem pointwiseCovMatrix_apply {n M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin n))
    (a b : Fin n) :
    pointwiseCovMatrix x a b = ((M : ℝ)⁻¹) * ∑ j : Fin M, x j a * x j b := rfl

/-- `pointwiseCovMatrix x` is symmetric and positive semidefinite. -/
theorem posSemidef_pointwiseCovMatrix {n M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    (pointwiseCovMatrix x).PosSemidef := by
  have hterm : ∀ j : Fin M, (Matrix.vecMulVec (x j) (x j)).PosSemidef := by
    intro j
    have heq :
        Matrix.vecMulVec (x j) (x j) = Matrix.of fun a b : Fin n ↦ star (x j a) * x j b := by
      ext a b
      simp [Matrix.vecMulVec_apply]
    rw [heq]
    exact TauCeti.posSemidef_rankOne fun a : Fin n ↦ x j a
  have hsum : (∑ j : Fin M, Matrix.vecMulVec (x j) (x j)).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun j _ ↦ hterm j
  have heq :
      ((M : ℝ)⁻¹) • ∑ j : Fin M, Matrix.vecMulVec (x j) (x j) = pointwiseCovMatrix x := by
    ext a b
    simp [pointwiseCovMatrix_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [← heq]
  exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg M))

/-- `pointwiseCovMatrix x` is Hermitian (symmetric). -/
theorem isHermitian_pointwiseCovMatrix {n M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    (pointwiseCovMatrix x).IsHermitian :=
  (posSemidef_pointwiseCovMatrix x).isHermitian

/-- All eigenvalues of `pointwiseCovMatrix x` are nonnegative. -/
theorem eigenvalues_pointwiseCovMatrix_nonneg {n M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin n))
    (a : Fin n) : 0 ≤ (isHermitian_pointwiseCovMatrix x).eigenvalues a :=
  (posSemidef_pointwiseCovMatrix x).eigenvalues_nonneg a

/-- Spectral diagonalization of the empirical covariance matrix `pointwiseCovMatrix x` by its
orthogonal eigenvector unitary `(isHermitian_pointwiseCovMatrix x).eigenvectorUnitary`. -/
theorem pointwiseCovMatrix_spectral_theorem {n M : ℕ}
    (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    pointwiseCovMatrix x =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)
        (isHermitian_pointwiseCovMatrix x).eigenvectorUnitary
        (Matrix.diagonal (RCLike.ofReal ∘ (isHermitian_pointwiseCovMatrix x).eigenvalues)) :=
  (isHermitian_pointwiseCovMatrix x).spectral_theorem

/-- Matrix-vector multiplication by `pointwiseCovMatrix x` agrees coordinatewise with
`pointwiseCovOp x`. -/
theorem pointwiseCovMatrix_mulVec_eq {n M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    (pointwiseCovMatrix x *ᵥ v) a = pointwiseCovOp x v a := by
  rw [pointwiseCovOp_apply]
  simp only [Matrix.mulVec, dotProduct, pointwiseCovMatrix_apply, WithLp.ofLp_smul,
    WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, starRingEnd_apply, star_trivial]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- `pointwiseCovOp x` is self-adjoint and positive on `EuclideanSpace ℝ (Fin n)`. -/
theorem isSelfAdjoint_and_isPositive_pointwiseCovOp {n M : ℕ}
    (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    IsSelfAdjoint (pointwiseCovOp x) ∧ (pointwiseCovOp x).IsPositive :=
  ⟨InnerProductSpace.isSelfAdjoint_featureCovOp x, InnerProductSpace.isPositive_featureCovOp x⟩

/-- The rank of `pointwiseCovOp x` is at most the sample size `M`. -/
theorem finrank_range_pointwiseCovOp_le {n M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    Module.finrank ℝ (LinearMap.range (pointwiseCovOp x).toLinearMap) ≤ M :=
  (InnerProductSpace.finrank_range_featureCovOp_le x).trans_eq (Fintype.card_fin M)

/-- For `M ≥ 1` centered observations (`∑ j, x j = 0`), the rank of `pointwiseCovOp x` is at
most `M - 1`. -/
theorem finrank_range_pointwiseCovOp_le_sub_one {n M : ℕ} [NeZero M]
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (hcenter : ∑ j, x j = 0) :
    Module.finrank ℝ (LinearMap.range (pointwiseCovOp x).toLinearMap) ≤ M - 1 :=
  (InnerProductSpace.finrank_range_featureCovOp_le_sub_one x hcenter).trans_eq
    (by rw [Fintype.card_fin])

/-- When the `M` observation vectors `x : Fin M → EuclideanSpace ℝ (Fin n)` are linearly
independent, the empirical covariance operator `pointwiseCovOp x` has rank `M`. -/
theorem finrank_range_pointwiseCovOp_eq_of_linearIndependent {n M : ℕ}
    {x : Fin M → EuclideanSpace ℝ (Fin n)} (hx : LinearIndependent ℝ x) :
    Module.finrank ℝ (LinearMap.range (pointwiseCovOp x).toLinearMap) = M := by
  cases M with
  | zero =>
    exact Nat.le_zero.mp (finrank_range_pointwiseCovOp_le x)
  | succ m =>
    have hker :
        LinearMap.ker (pointwiseCovOp x).toLinearMap =
          (Submodule.span ℝ (Set.range x))ᗮ := by
      ext v
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonal]
      constructor
      · intro hv u hu
        have hself : ⟪pointwiseCovOp x v, v⟫_ℝ = 0 := by rw [hv, inner_zero_left]
        rw [pointwiseCovOp_def, InnerProductSpace.inner_featureCovOp_self,
          Fintype.card_fin] at hself
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
        have hsum_zero : ∑ j : Fin (m + 1), ⟪x j, v⟫_ℝ ^ 2 = 0 :=
          (mul_eq_zero.mp hself).resolve_left hm_pos.ne'
        have hj_zero : ∀ j : Fin (m + 1), ⟪x j, v⟫_ℝ = 0 := fun j ↦
          sq_eq_zero_iff.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum_zero j
              (Finset.mem_univ j))
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨j, rfl⟩
          exact hj_zero j
        · exact inner_zero_left v
        · intro y z _ _ hy hz
          rw [inner_add_left, hy, hz, add_zero]
        · intro c y _ hy
          rw [inner_smul_left, starRingEnd_apply, star_trivial, hy, mul_zero]
      · intro hv
        exact InnerProductSpace.featureCovOp_apply_eq_zero_of_mem_orthogonal x
          ((Submodule.mem_orthogonal _ _).mpr hv)
    have hrk := LinearMap.finrank_range_add_finrank_ker (pointwiseCovOp x).toLinearMap
    have horth := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range x))
    have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range x)) = m + 1 := by
      simpa only [Fintype.card_fin] using finrank_span_eq_card hx
    rw [hker] at hrk
    omega

/-- Every eigenvector `v` of `pointwiseCovOp x` with nonzero eigenvalue `lam ≠ 0` lies in
`Submodule.span ℝ (Set.range x)`. -/
theorem mem_span_of_pointwiseCovOp_apply_eq {n M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hv : pointwiseCovOp x v = lam • v) (hlam : lam ≠ 0) :
    v ∈ Submodule.span ℝ (Set.range x) :=
  InnerProductSpace.mem_span_of_featureCovOp_apply_eq x hv hlam

/-- Feature-space KPCA covariance operator `C = M⁻¹ • ∑ j, (Φ (x j) ⊗ Φ (x j))` on a real
Hilbert space `H`. -/
@[expose]
def kpcaCovOp {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {M : ℕ}
    (Φ : X → H) (x : Fin M → X) : H →L[ℝ] H :=
  InnerProductSpace.featureCovOp (fun j ↦ Φ (x j))

/-- Definitional expansion of `kpcaCovOp`. -/
theorem kpcaCovOp_def {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {M : ℕ}
    (Φ : X → H) (x : Fin M → X) :
    kpcaCovOp Φ x = InnerProductSpace.featureCovOp (fun j ↦ Φ (x j)) := rfl

/-- Pointwise evaluation of `kpcaCovOp`. -/
@[simp, grind =]
theorem kpcaCovOp_apply {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {M : ℕ}
    (Φ : X → H) (x : Fin M → X) (v : H) :
    kpcaCovOp Φ x v = ((M : ℝ)⁻¹) • ∑ j : Fin M, ⟪Φ (x j), v⟫_ℝ • Φ (x j) := by
  simp [kpcaCovOp_def, InnerProductSpace.featureCovOp_apply]

/-- `kpcaCovOp Φ x` is self-adjoint, positive, and has rank at most `M`. -/
theorem kpcaCovOp_selfAdjoint_positive_finrank {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : ℕ} (Φ : X → H) (x : Fin M → X) :
    IsSelfAdjoint (kpcaCovOp Φ x) ∧ (kpcaCovOp Φ x).IsPositive ∧
      Module.finrank ℝ (LinearMap.range (kpcaCovOp Φ x).toLinearMap) ≤ M :=
  ⟨InnerProductSpace.isSelfAdjoint_featureCovOp _,
    InnerProductSpace.isPositive_featureCovOp _,
    (InnerProductSpace.finrank_range_featureCovOp_le (fun j ↦ Φ (x j))).trans_eq
      (Fintype.card_fin M)⟩

/-- Finite-rank spectral decomposition of `kpcaCovOp Φ x` on the feature span
`Submodule.span ℝ (Set.range fun j ↦ Φ (x j))`: there exist an orthonormal eigenbasis `b` of the
feature span (whose ambient images `(b k : H)` are orthonormal in `H`) and nonnegative eigenvalues
`lam` such that `kpcaCovOp Φ x (b k : H) = lam k • (b k : H)`. -/
theorem kpcaCovOp_spectral_eigenbasis {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : ℕ} (Φ : X → H) (x : Fin M → X) :
    ∃ (b : OrthonormalBasis
          (Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range fun j ↦ Φ (x j))))) ℝ
          (Submodule.span ℝ (Set.range fun j ↦ Φ (x j))))
      (lam : Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range fun j ↦ Φ (x j)))) → ℝ),
      Orthonormal ℝ (fun k ↦ (b k : H)) ∧
        (∀ k, 0 ≤ lam k) ∧
        (∀ k, kpcaCovOp Φ x (b k : H) = lam k • (b k : H)) :=
  ⟨InnerProductSpace.featureCovOpRestrictEigenbasis (fun j ↦ Φ (x j)),
    InnerProductSpace.featureCovOpRestrictEigenvalues (fun j ↦ Φ (x j)),
    InnerProductSpace.orthonormal_coe_featureCovOpRestrictEigenbasis (fun j ↦ Φ (x j)),
    InnerProductSpace.featureCovOpRestrictEigenvalues_nonneg (fun j ↦ Φ (x j)),
    fun k ↦ InnerProductSpace.featureCovOp_apply_restrictEigenbasis (fun j ↦ Φ (x j)) k⟩

/-- Every eigenfunction `v` of `kpcaCovOp Φ x` with nonzero eigenvalue `lam ≠ 0` lies in
`Submodule.span ℝ (Set.range (fun j ↦ Φ (x j)))`. -/
theorem mem_span_of_kpcaCovOp_apply_eq {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : ℕ} (Φ : X → H) (x : Fin M → X) {v : H} {lam : ℝ}
    (hv : kpcaCovOp Φ x v = lam • v) (hlam : lam ≠ 0) :
    v ∈ Submodule.span ℝ (Set.range fun j ↦ Φ (x j)) :=
  InnerProductSpace.mem_span_of_featureCovOp_apply_eq (fun j ↦ Φ (x j)) hv hlam

/-- Feature-map inner-product identity: for `v = ∑ i, α i • Φ (x i)`,
`⟪Φ (x k), C v⟫_ℝ = ∑ i, ∑ j, α i * ⟪Φ (x j), Φ (x i)⟫_ℝ * ⟪Φ (x k), Φ (x j)⟫_ℝ / M`. -/
theorem inner_feature_kpcaCovOp_eq {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : ℕ} (Φ : X → H) (x : Fin M → X) (α : Fin M → ℝ) (k : Fin M) :
    ⟪Φ (x k), kpcaCovOp Φ x (∑ i, α i • Φ (x i))⟫_ℝ =
      ∑ i : Fin M, ∑ j : Fin M,
        α i * ⟪Φ (x j), Φ (x i)⟫_ℝ * ⟪Φ (x k), Φ (x j)⟫_ℝ / (M : ℝ) := by
  rw [kpcaCovOp_apply, real_inner_smul_right, inner_sum, inv_eq_one_div, one_div_mul_eq_div,
    Finset.sum_div]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, inner_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right]

/-- Matrix eigenvalue equation for KPCA: if `v = ∑ i, α i • Φ (x i)` satisfies
`kpcaCovOp Φ x v = lam • v` with `M ≥ 1`, then `(M * lam) • (K *ᵥ α) = (K * K) *ᵥ α` where
`K = Matrix.gram ℝ (fun j ↦ Φ (x j))`. -/
theorem kpca_matrixFormCoefficients {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : ℕ} [NeZero M] (Φ : X → H) (x : Fin M → X) {α : Fin M → ℝ} {v : H} {lam : ℝ}
    (hv_sum : v = ∑ i, α i • Φ (x i)) (hv_eig : kpcaCovOp Φ x v = lam • v) :
    ((M : ℝ) * lam) • (Matrix.gram ℝ (fun j ↦ Φ (x j)) *ᵥ α) =
      (Matrix.gram ℝ (fun j ↦ Φ (x j)) * Matrix.gram ℝ (fun j ↦ Φ (x j))) *ᵥ α := by
  simpa [kpcaCovOp_def] using
    InnerProductSpace.mulVec_matrixForm_of_featureCovOp_apply_eq (fun j ↦ Φ (x j)) hv_sum hv_eig

/-- Sufficiency of `K *ᵥ α = (lam * M) • α`: every eigenvector of the Gram matrix `K` with
eigenvalue `lam * M` yields an eigenfunction `v = ∑ i, α i • Φ (x i)` of `kpcaCovOp Φ x` with
eigenvalue `lam`. -/
theorem kpca_eigenvector_of_gram_eigenvector {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : ℕ} [NeZero M] (Φ : X → H) (x : Fin M → X) {α : Fin M → ℝ}
    {lam : ℝ} (h : Matrix.gram ℝ (fun j ↦ Φ (x j)) *ᵥ α = (lam * (M : ℝ)) • α) :
    kpcaCovOp Φ x (∑ i, α i • Φ (x i)) = lam • ∑ i, α i • Φ (x i) := by
  have h' : Matrix.gram ℝ (fun j ↦ Φ (x j)) *ᵥ α =
      (lam * (Fintype.card (Fin M) : ℝ)) • α := by
    simpa only [Fintype.card_fin] using h
  simpa [kpcaCovOp_def] using
    InnerProductSpace.featureCovOp_sum_smul_eq_of_gram_mulVec_eq (fun j ↦ Φ (x j)) h'

/-- Reconstructed KPCA eigenfunctions from Gram eigenvectors under the sharp normalization
`lamK k * (α k ⬝ᵥ α k) = 1`: for `M ≥ 1` and eigenvectors `α k` of `K = Matrix.gram ℝ (Φ ∘ x)`
with eigenvalues `lamK k` (`K *ᵥ α k = lamK k • α k`), each `v k = ∑ i, α k i • Φ (x i)` has
unit norm in `H` and is an eigenfunction of `kpcaCovOp Φ x` with eigenvalue `lamK k / M`, and
pairwise orthogonality of the `α k` implies orthonormality of the `v k` in `H`. -/
theorem kpca_eigenfunctions_of_gram_eigenvectors {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M N : ℕ} [NeZero M] (Φ : X → H) (x : Fin M → X)
    (α : Fin N → Fin M → ℝ) (lamK : Fin N → ℝ)
    (heig : ∀ k, Matrix.gram ℝ (fun j ↦ Φ (x j)) *ᵥ α k = lamK k • α k)
    (hnorm : ∀ k, lamK k * (α k ⬝ᵥ α k) = 1) :
    (∀ k, ‖∑ i, α k i • Φ (x i)‖ = 1) ∧
      (∀ k, kpcaCovOp Φ x (∑ i, α k i • Φ (x i)) =
        (lamK k / (M : ℝ)) • ∑ i, α k i • Φ (x i)) ∧
      (Pairwise (fun j k ↦ α j ⬝ᵥ α k = 0) →
        Orthonormal ℝ (fun k ↦ ∑ i, α k i • Φ (x i))) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun horth ↦ ?_⟩
  · have hsq : ‖∑ i, α k i • Φ (x i)‖ ^ 2 = 1 := by
      rw [InnerProductSpace.norm_sum_smul_sq_eq_dotProduct_gram (fun j ↦ Φ (x j)) (α k),
        heig k, dotProduct_smul, smul_eq_mul, hnorm k]
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg (∑ i, α k i • Φ (x i))])
  · simpa only [kpcaCovOp_def, Fintype.card_fin] using
      InnerProductSpace.featureCovOp_sum_smul_of_gram_eigenvectors (fun j ↦ Φ (x j)) α lamK heig k
  · exact InnerProductSpace.orthonormal_sum_smul_of_gram_eigenvectors (fun j ↦ Φ (x j)) α lamK
      heig horth hnorm

/-- Every solution `α` to `(M * lam) • (K *ᵥ α) = (K * K) *ᵥ α` with `lam ≠ 0` decomposes as
`α = α₁ + α₀` where `K *ᵥ α₁ = (lam * M) • α₁`, `K *ᵥ α₀ = 0`, and
`∑ i, α i • Φ (x i) = ∑ i, α₁ i • Φ (x i)`. -/
theorem exists_kpca_gram_eigenvector_decomp {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : ℕ} [NeZero M] (Φ : X → H) (x : Fin M → X) {α : Fin M → ℝ}
    {lam : ℝ}
    (h : ((M : ℝ) * lam) • (Matrix.gram ℝ (fun j ↦ Φ (x j)) *ᵥ α) =
      (Matrix.gram ℝ (fun j ↦ Φ (x j)) * Matrix.gram ℝ (fun j ↦ Φ (x j))) *ᵥ α)
    (hlam : lam ≠ 0) :
    ∃ α₁ α₀ : Fin M → ℝ, α = α₁ + α₀ ∧
      Matrix.gram ℝ (fun j ↦ Φ (x j)) *ᵥ α₁ = (lam * (M : ℝ)) • α₁ ∧
      Matrix.gram ℝ (fun j ↦ Φ (x j)) *ᵥ α₀ = 0 ∧
      ∑ i, α i • Φ (x i) = ∑ i, α₁ i • Φ (x i) := by
  have h' : ((Fintype.card (Fin M) : ℝ) * lam) • (Matrix.gram ℝ (fun j ↦ Φ (x j)) *ᵥ α) =
      (Matrix.gram ℝ (fun j ↦ Φ (x j)) * Matrix.gram ℝ (fun j ↦ Φ (x j))) *ᵥ α := by
    simpa only [Fintype.card_fin] using h
  simpa only [Fintype.card_fin] using
    InnerProductSpace.exists_gram_eigenvector_decomp_of_mulVec_sq_eq (fun j ↦ Φ (x j)) h' hlam

/-- The *nonlinear principal component* of `{x_j}` at a test point `x` corresponding to a feature
map `Φ : X → H` and an eigenfunction `v` of the covariance operator, defined as `⟪v, Φ x⟫_ℝ`. -/
@[expose]
def nonlinearPrincipalComponent {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : X → H) (v : H) (x : X) : ℝ :=
  ⟪v, Φ x⟫_ℝ

/-- Definitional expansion of `nonlinearPrincipalComponent`. -/
theorem nonlinearPrincipalComponent_def {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : X → H) (v : H) (x : X) :
    nonlinearPrincipalComponent Φ v x = ⟪v, Φ x⟫_ℝ := rfl

/-- Evaluation of `nonlinearPrincipalComponent` when `v = ∑ i, α i • Φ (x i)`. -/
theorem nonlinearPrincipalComponent_sum_smul {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : ℕ} (Φ : X → H) (x : Fin M → X) (α : Fin M → ℝ) (y : X) :
    nonlinearPrincipalComponent Φ (∑ i, α i • Φ (x i)) y =
      ∑ i : Fin M, α i * ⟪Φ (x i), Φ y⟫_ℝ := by
  rw [nonlinearPrincipalComponent_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left]

/-- Centered Gram matrix `K̃ = K - J_M K - K J_M + J_M K J_M` for uncentered observations. -/
@[expose]
def kpcaCenteredGram {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.centerGram K

/-- Definitional expansion of `kpcaCenteredGram`. -/
theorem kpcaCenteredGram_def {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) :
    kpcaCenteredGram K = Matrix.centerGram K := rfl

/-- Double centering preserves positive semidefiniteness of the Gram matrix. -/
theorem posSemidef_kpcaCenteredGram {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ}
    (hK : K.PosSemidef) : (kpcaCenteredGram K).PosSemidef :=
  PaperLib.Matrix.PosSemidef.centerGram hK

/-- The centered Gram matrix `kpcaCenteredGram (Matrix.gram ℝ (fun j ↦ Φ (x j)))` equals the
Gram matrix of the centered features `Φ (x j) - M⁻¹ • ∑ i, Φ (x i)`. -/
theorem kpcaCenteredGram_eq_gram_centered {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : ℕ} (Φ : X → H) (x : Fin M → X) :
    kpcaCenteredGram (Matrix.gram ℝ (fun j ↦ Φ (x j))) =
      Matrix.gram ℝ (InnerProductSpace.centeredFeature (fun j ↦ Φ (x j))) :=
  (InnerProductSpace.gram_centeredFeature_eq_centerGram (fun j ↦ Φ (x j))).symm

/-- Centered feature-space KPCA eigenfunction reconstruction (Section 2.2, Remark 1): for
uncentered features `Φ (x j)` with `M ≥ 1` and eigenvectors `α k` of the centered Gram matrix
`kpcaCenteredGram (Matrix.gram ℝ (fun j ↦ Φ (x j)))` with eigenvalues `lamK k` normalized by
`lamK k * (α k ⬝ᵥ α k) = 1`, each reconstructed vector `v k = ∑ i, α k i • Φ (x i)` has unit
norm in `H` and is an eigenfunction of the centered feature covariance operator
`InnerProductSpace.featureCovOp (InnerProductSpace.centeredFeature (fun j ↦ Φ (x j)))` with
eigenvalue `lamK k / M`, and pairwise orthogonality of `α` yields orthonormality of `v` in `H`.
-/
theorem kpca_centered_eigenfunctions_of_centeredGram_eigenvectors {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {M N : ℕ} [NeZero M]
    (Φ : X → H) (x : Fin M → X) (α : Fin N → Fin M → ℝ) (lamK : Fin N → ℝ)
    (heig : ∀ k, kpcaCenteredGram (Matrix.gram ℝ (fun j ↦ Φ (x j))) *ᵥ α k = lamK k • α k)
    (hnorm : ∀ k, lamK k * (α k ⬝ᵥ α k) = 1) :
    (∀ k, ‖∑ i, α k i • Φ (x i)‖ = 1) ∧
      (∀ k, InnerProductSpace.featureCovOp
          (InnerProductSpace.centeredFeature (fun j ↦ Φ (x j)))
          (∑ i, α k i • Φ (x i)) =
        (lamK k / (M : ℝ)) • ∑ i, α k i • Φ (x i)) ∧
      (Pairwise (fun j k ↦ α j ⬝ᵥ α k = 0) →
        Orthonormal ℝ (fun k ↦ ∑ i, α k i • Φ (x i))) := by
  have heig' :
      ∀ k, Matrix.centerGram (Matrix.gram ℝ (fun j ↦ Φ (x j))) *ᵥ α k = lamK k • α k :=
    fun k ↦ by simpa only [kpcaCenteredGram_def] using heig k
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun horth ↦ ?_⟩
  · have hlam_ne : lamK k ≠ 0 := left_ne_zero_of_mul_eq_one (hnorm k)
    have hvc :
        ∑ i, α k i • InnerProductSpace.centeredFeature (fun j ↦ Φ (x j)) i =
          ∑ i, α k i • Φ (x i) :=
      InnerProductSpace.sum_smul_centeredFeature_eq_of_centerGram_mulVec_eq
        (fun j ↦ Φ (x j)) (heig' k) hlam_ne
    have hsq : ‖∑ i, α k i • Φ (x i)‖ ^ 2 = 1 := by
      rw [← hvc, InnerProductSpace.norm_sum_smul_sq_eq_dotProduct_gram,
        InnerProductSpace.gram_centeredFeature_eq_centerGram, heig' k, dotProduct_smul,
        smul_eq_mul, hnorm k]
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg (∑ i, α k i • Φ (x i))])
  · simpa only [Fintype.card_fin] using
      InnerProductSpace.featureCovOp_centeredFeature_sum_smul_of_centerGram_eigenvectors
        (fun j ↦ Φ (x j)) α lamK heig' hnorm k
  · exact InnerProductSpace.orthonormal_sum_smul_of_centerGram_eigenvectors
      (fun j ↦ Φ (x j)) α lamK heig' horth hnorm

end PCAAndKPCA

/-! ### Gaussian RBF, Exponential, and Linear Kernels and Canonical RKHSs -/

section GaussianNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- The Gaussian radial basis function kernel `k_μ(x, y) = exp(- ‖x - y‖ ^ 2 / μ)` with width
parameter `μ > 0` on a normed additive commutative group `E`. -/
@[expose]
def gaussianKernel (μ : ℝ) (x y : E) : ℝ :=
  Real.exp (- ‖x - y‖ ^ 2 / μ)

/-- Definitional expansion of `gaussianKernel`. -/
theorem gaussianKernel_def (μ : ℝ) (x y : E) :
    gaussianKernel μ x y = Real.exp (- ‖x - y‖ ^ 2 / μ) := rfl

/-- Entrywise evaluation of `gaussianKernel`. -/
@[simp, grind =]
theorem gaussianKernel_apply (μ : ℝ) (x y : E) :
    gaussianKernel μ x y = Real.exp (- ‖x - y‖ ^ 2 / μ) := rfl

/-- `gaussianKernel μ` is symmetric in `x` and `y`. -/
theorem gaussianKernel_symm (μ : ℝ) (x y : E) :
    gaussianKernel μ x y = gaussianKernel μ y x := by
  simp only [gaussianKernel_apply, norm_sub_rev]

/-- On the diagonal `y = x`, `gaussianKernel μ x x = 1`. -/
theorem gaussianKernel_self (μ : ℝ) (x : E) :
    gaussianKernel μ x x = 1 := by
  simp [gaussianKernel_apply]

/-- `gaussianKernel μ x y` is strictly positive for all `x, y : E`. -/
theorem gaussianKernel_pos (μ : ℝ) (x y : E) :
    0 < gaussianKernel μ x y :=
  Real.exp_pos _

/-- For `0 < μ`, `gaussianKernel μ x y ≤ 1` for all `x, y : E`. -/
theorem gaussianKernel_le_one {μ : ℝ} (hμ : 0 < μ) (x y : E) :
    gaussianKernel μ x y ≤ 1 := by
  rw [gaussianKernel_apply, Real.exp_le_one_iff]
  have hsq : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsq) hμ.le

/-- For `0 < μ` and `x ≠ y`, `gaussianKernel μ x y < 1`. -/
theorem gaussianKernel_lt_one_of_ne {μ : ℝ} (hμ : 0 < μ) {x y : E} (hxy : x ≠ y) :
    gaussianKernel μ x y < 1 := by
  rw [gaussianKernel_apply, Real.exp_lt_one_iff]
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos) hμ

/-- Joint continuity of `gaussianKernel μ` on `E × E`. -/
theorem continuous_gaussianKernel (μ : ℝ) :
    Continuous (Function.uncurry (gaussianKernel (E := E) μ)) := by
  unfold Function.uncurry gaussianKernel
  fun_prop

end GaussianNormed

private lemma posSemidef_inner_real (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Matrix.PosSemidef (fun x y : E ↦ ⟪x, y⟫_ℝ) :=
  TauCeti.posSemidef_of_inner_eq (𝕜 := ℝ) (E₀ := E) (Φ₀ := id) (fun _ _ ↦ rfl)

section ConcreteInnerKernels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `0 < μ`, the Gaussian RBF kernel `k_μ(x, y) = exp(- ‖x - y‖ ^ 2 / μ)` is positive
semidefinite on any real inner product space `E`. -/
theorem posSemidef_gaussianKernel {μ : ℝ} (hμ : 0 < μ) :
    Matrix.PosSemidef (gaussianKernel (E := E) μ) := by
  have hinner : Matrix.PosSemidef (fun x y : E ↦ (2 / μ) * ⟪x, y⟫_ℝ) := by
    convert (posSemidef_inner_real E).smul (by positivity : (0 : ℝ) ≤ 2 / μ)
  have hexp : Matrix.PosSemidef (fun x y : E ↦ Real.exp ((2 / μ) * ⟪x, y⟫_ℝ)) :=
    hinner.real_exp
  have hdiag : Matrix.PosSemidef (fun x y : E ↦
      star (Real.exp (- ‖x‖ ^ 2 / μ)) * Real.exp (- ‖y‖ ^ 2 / μ)) :=
    TauCeti.posSemidef_rankOne (fun x : E ↦ Real.exp (- ‖x‖ ^ 2 / μ))
  have hprod :
      ((Matrix.of fun x y : E ↦
        star (Real.exp (- ‖x‖ ^ 2 / μ)) * Real.exp (- ‖y‖ ^ 2 / μ)) ⊙
      (Matrix.of fun x y : E ↦ Real.exp ((2 / μ) * ⟪x, y⟫_ℝ))).PosSemidef :=
    hdiag.hadamard hexp
  have heq :
      (Matrix.of fun x y : E ↦
        star (Real.exp (- ‖x‖ ^ 2 / μ)) * Real.exp (- ‖y‖ ^ 2 / μ)) ⊙
      (Matrix.of fun x y : E ↦ Real.exp ((2 / μ) * ⟪x, y⟫_ℝ)) =
        Matrix.of (gaussianKernel (E := E) μ) := by
    ext x y
    simp only [Matrix.hadamard_apply, Matrix.of_apply, star_trivial, gaussianKernel_apply]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [norm_sub_sq_real]
    field_simp [hμ.ne']
    ring
  rw [heq] at hprod
  exact hprod

/-- Operator-kernel positivity instance for `gaussianKernel μ` when `Fact (0 < μ)`. -/
@[expose]
instance instFactPosSemidefGaussianKernelOp {μ : ℝ} [hμ : Fact (0 < μ)] :
    Fact (TauCeti.positiveDefiniteKernelOperator (gaussianKernel (E := E) μ)).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_gaussianKernel hμ.out)⟩

end ConcreteInnerKernels

/-- Canonical reproducing kernel Hilbert space `GaussianRKHS E μ` associated with the Gaussian
RBF kernel `k_μ(x, y) = exp(- ‖x - y‖ ^ 2 / μ)` (`0 < μ`). -/
noncomputable abbrev GaussianRKHS (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) [Fact (0 < μ)] :=
  RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (gaussianKernel (E := E) μ))

section ConcreteInnerKernels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise evaluation of the reproducing kernel of `GaussianRKHS E μ`. -/
theorem kernel_gaussianRKHS_apply {μ : ℝ} [Fact (0 < μ)] (x y : E) :
    RKHS.kernel (GaussianRKHS E μ) x y 1 = gaussianKernel μ x y := by
  rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

/-- Joint continuity of the operator-valued kernel of `GaussianRKHS E μ`. -/
theorem continuous_kernel_gaussianRKHS {μ : ℝ} [Fact (0 < μ)] :
    Continuous (fun p : E × E ↦ RKHS.kernel (GaussianRKHS E μ) p.1 p.2) := by
  have heq : (fun p : E × E ↦ RKHS.kernel (GaussianRKHS E μ) p.1 p.2) =
      fun p : E × E ↦ ContinuousLinearMap.mul ℝ ℝ (gaussianKernel μ p.1 p.2) := by
    funext p
    rw [RKHS.OfKernel.kernel_ofKernel]
    exact ContinuousLinearMap.ext fun z ↦ by
      simp [TauCeti.positiveDefiniteKernelOperator_apply]
  rw [heq]
  exact (ContinuousLinearMap.mul ℝ ℝ).continuous.comp (continuous_gaussianKernel μ)

/-- Every function `g : GaussianRKHS E μ` is continuous on `E`. -/
theorem continuous_of_mem_gaussianRKHS {μ : ℝ} [Fact (0 < μ)] (g : GaussianRKHS E μ) :
    Continuous g :=
  RKHS.continuous_of_continuous_kernel continuous_kernel_gaussianRKHS g

/-- The exponential dot-product kernel `k_μ(x, y) = exp(⟪x, y⟫_ℝ / μ)` (`μ > 0`) on a real inner
product space `E`. -/
@[expose]
def exponentialKernel (μ : ℝ) (x y : E) : ℝ :=
  Real.exp (⟪x, y⟫_ℝ / μ)

/-- Entrywise evaluation of `exponentialKernel`. -/
@[simp, grind =]
theorem exponentialKernel_apply (μ : ℝ) (x y : E) :
    exponentialKernel μ x y = Real.exp (⟪x, y⟫_ℝ / μ) := rfl

/-- For `0 < μ`, `exponentialKernel μ` is positive semidefinite on any real inner product space `E`.
-/
theorem posSemidef_exponentialKernel {μ : ℝ} (hμ : 0 < μ) :
    Matrix.PosSemidef (exponentialKernel (E := E) μ) := by
  have hinner : Matrix.PosSemidef (fun x y : E ↦ μ⁻¹ * ⟪x, y⟫_ℝ) := by
    convert (posSemidef_inner_real E).smul (inv_nonneg.mpr hμ.le)
  have hexp := hinner.real_exp
  have heq : (fun x y : E ↦ Real.exp (μ⁻¹ * ⟪x, y⟫_ℝ)) = exponentialKernel (E := E) μ := by
    ext x y
    simp [exponentialKernel, div_eq_inv_mul]
  rwa [heq] at hexp

/-- Joint continuity of `exponentialKernel μ` on `E × E`. -/
theorem continuous_exponentialKernel (μ : ℝ) :
    Continuous (Function.uncurry (exponentialKernel (E := E) μ)) := by
  unfold Function.uncurry exponentialKernel
  fun_prop

/-- The scaled linear inner-product kernel `k_μ(x, y) = ⟪x, y⟫_ℝ / μ` (`μ > 0`) on a real inner
product space `E`. -/
@[expose]
def linearKernel (μ : ℝ) (x y : E) : ℝ :=
  ⟪x, y⟫_ℝ / μ

/-- Entrywise evaluation of `linearKernel`. -/
@[simp, grind =]
theorem linearKernel_apply (μ : ℝ) (x y : E) :
    linearKernel μ x y = ⟪x, y⟫_ℝ / μ := rfl

/-- For `0 < μ`, `linearKernel μ` is positive semidefinite on any real inner product space `E`. -/
theorem posSemidef_linearKernel {μ : ℝ} (hμ : 0 < μ) :
    Matrix.PosSemidef (linearKernel (E := E) μ) := by
  have hsmul : (μ⁻¹ • Matrix.of fun x y : E ↦ ⟪x, y⟫_ℝ).PosSemidef :=
    (posSemidef_inner_real E).smul (inv_nonneg.mpr hμ.le)
  have heq : μ⁻¹ • (Matrix.of fun x y : E ↦ ⟪x, y⟫_ℝ) = Matrix.of (linearKernel (E := E) μ) := by
    ext x y
    simp [linearKernel, div_eq_inv_mul]
  rw [heq] at hsmul
  exact hsmul

/-- Joint continuity of `linearKernel μ` on `E × E`. -/
theorem continuous_linearKernel (μ : ℝ) :
    Continuous (Function.uncurry (linearKernel (E := E) μ)) := by
  unfold Function.uncurry linearKernel
  fun_prop

/-- Operator-kernel positivity instance for `exponentialKernel μ` when `Fact (0 < μ)`. -/
@[expose]
instance instFactPosSemidefExponentialKernelOp {μ : ℝ} [hμ : Fact (0 < μ)] :
    Fact (TauCeti.positiveDefiniteKernelOperator (exponentialKernel (E := E) μ)).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_exponentialKernel hμ.out)⟩

/-- Operator-kernel positivity instance for `linearKernel μ` when `Fact (0 < μ)`. -/
@[expose]
instance instFactPosSemidefLinearKernelOp {μ : ℝ} [hμ : Fact (0 < μ)] :
    Fact (TauCeti.positiveDefiniteKernelOperator (linearKernel (E := E) μ)).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_linearKernel hμ.out)⟩

end ConcreteInnerKernels

/-- Canonical reproducing kernel Hilbert space `ExponentialRKHS E μ` associated with the exponential
dot-product kernel `k_μ(x, y) = exp(⟪x, y⟫_ℝ / μ)` (`0 < μ`). -/
noncomputable abbrev ExponentialRKHS (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) [Fact (0 < μ)] :=
  RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (exponentialKernel (E := E) μ))

/-- Canonical reproducing kernel Hilbert space `LinearRKHS E μ` associated with the scaled linear
kernel `k_μ(x, y) = ⟪x, y⟫_ℝ / μ` (`0 < μ`). -/
noncomputable abbrev LinearRKHS (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) [Fact (0 < μ)] :=
  RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (linearKernel (E := E) μ))

section ConcreteInnerKernels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise evaluation of the reproducing kernel of `ExponentialRKHS E μ`. -/
theorem kernel_exponentialRKHS_apply {μ : ℝ} [Fact (0 < μ)] (x y : E) :
    RKHS.kernel (ExponentialRKHS E μ) x y 1 = exponentialKernel μ x y := by
  rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

/-- Joint continuity of the operator-valued kernel of `ExponentialRKHS E μ`. -/
theorem continuous_kernel_exponentialRKHS {μ : ℝ} [Fact (0 < μ)] :
    Continuous (fun p : E × E ↦ RKHS.kernel (ExponentialRKHS E μ) p.1 p.2) := by
  have heq : (fun p : E × E ↦ RKHS.kernel (ExponentialRKHS E μ) p.1 p.2) =
      fun p : E × E ↦ ContinuousLinearMap.mul ℝ ℝ (exponentialKernel μ p.1 p.2) := by
    funext p
    rw [RKHS.OfKernel.kernel_ofKernel]
    exact ContinuousLinearMap.ext fun z ↦ by
      simp [TauCeti.positiveDefiniteKernelOperator_apply]
  rw [heq]
  exact (ContinuousLinearMap.mul ℝ ℝ).continuous.comp (continuous_exponentialKernel μ)

/-- Every function `g : ExponentialRKHS E μ` is continuous on `E`. -/
theorem continuous_of_mem_exponentialRKHS {μ : ℝ} [Fact (0 < μ)] (g : ExponentialRKHS E μ) :
    Continuous g :=
  RKHS.continuous_of_continuous_kernel continuous_kernel_exponentialRKHS g

/-- Pointwise evaluation of the reproducing kernel of `LinearRKHS E μ`. -/
theorem kernel_linearRKHS_apply {μ : ℝ} [Fact (0 < μ)] (x y : E) :
    RKHS.kernel (LinearRKHS E μ) x y 1 = linearKernel μ x y := by
  rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

/-- Joint continuity of the operator-valued kernel of `LinearRKHS E μ`. -/
theorem continuous_kernel_linearRKHS {μ : ℝ} [Fact (0 < μ)] :
    Continuous (fun p : E × E ↦ RKHS.kernel (LinearRKHS E μ) p.1 p.2) := by
  have heq : (fun p : E × E ↦ RKHS.kernel (LinearRKHS E μ) p.1 p.2) =
      fun p : E × E ↦ ContinuousLinearMap.mul ℝ ℝ (linearKernel μ p.1 p.2) := by
    funext p
    rw [RKHS.OfKernel.kernel_ofKernel]
    exact ContinuousLinearMap.ext fun z ↦ by
      simp [TauCeti.positiveDefiniteKernelOperator_apply]
  rw [heq]
  exact (ContinuousLinearMap.mul ℝ ℝ).continuous.comp (continuous_linearKernel μ)

/-- Every function `g : LinearRKHS E μ` is continuous on `E`. -/
theorem continuous_of_mem_linearRKHS {μ : ℝ} [Fact (0 < μ)] (g : LinearRKHS E μ) :
    Continuous g :=
  RKHS.continuous_of_continuous_kernel continuous_kernel_linearRKHS g

end ConcreteInnerKernels

end Papers.arxiv_2303_11138
