module

public import PaperLib.Analysis.ContinuousFrame.Euclidean
public import PaperLib.Analysis.PDE.DirichletSemigroup.Basic
public import Papers.arxiv_2308_05615.ParabolicMatrix
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification
public import TauCeti.Analysis.PDE.Spectrum.Interval

import TauCeti.Analysis.PDE.DirichletProblem

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Bivziuk, Sergey Dashkovskiy,
   Vitalii Slynko, "Comparison theorem for infinite-dimensional linear impulsive systems",
   arXiv:2308.05615, https://arxiv.org/abs/2308.05615. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Section 5 Parabolic Function Spaces, Matrix Operators, and Vector Dirichlet Laplacian

Formalizes the spatial Hilbert spaces and componentwise Dirichlet Laplacian underlying Section 5
(`revision.tex:480-504`) of Bivziuk–Dashkovskiy–Slynko (`arXiv:2308.05615`):
- Canonical state spaces `ParabolicL2Space n ℓ = L²((0, ℓ); ℝⁿ)` and Hilbert complexification
  `ParabolicComplexL2 n ℓ`, built on `TauCeti.PDE.intervalDomain 0 ℓ`.
- Isometric real embedding `realEmbL2`, continuous projections `rePartL2`/`imPartL2`, and
  conjugation `conjL2`.
- Bounded matrix multiplication operators `matLpOp` and `matComplexLpOp`.
- Componentwise Dirichlet Laplacian `vecDirichletLaplacianL2 n ℓ` with dense domain, symmetry,
  self-adjointness, Poincaré/Friedrichs spectral gap `(π / ℓ)²`, and commutation with `matLpOp`.

All declarations live strictly in `namespace Papers.arxiv_2308_05615`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_05615

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open TauCeti TauCeti.PDE TauCeti.Semigroups
open scoped ENNReal InnerProductSpace Matrix Real

/-! ### 1. Function Spaces, Embeddings, and Matrix Multiplication Operators -/

section SpacesAndMatrices

/-- Scalar real `L²(0, ℓ)` over `TauCeti.PDE.intervalDomain 0 ℓ`. -/
abbrev ParabolicScalarL2 (ℓ : ℝ) : Type :=
  Lp ℝ 2 (volume.restrict (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1))))

/-- Vector real `L²((0, ℓ); ℝⁿ)` state space of `\eqref{PEq-1}`–`\eqref{PEq-2}`. -/
abbrev ParabolicL2Space (n : ℕ) (ℓ : ℝ) : Type :=
  Lp (EuclideanSpace ℝ (Fin n)) 2
    (volume.restrict (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1))))

/-- Hilbert complexification `WithLp 2 (Complexification (L²((0, ℓ); ℝⁿ)))`. -/
abbrev ParabolicComplexL2 (n : ℕ) (ℓ : ℝ) : Type :=
  WithLp 2 (Complexification (ParabolicL2Space n ℓ))

/-- Real-isometric embedding `x ↦ x + i 0` from `ParabolicL2Space n ℓ` into
`ParabolicComplexL2 n ℓ`. -/
def realEmbL2 (n : ℕ) (ℓ : ℝ) : ParabolicL2Space n ℓ →ₗᵢ[ℝ] ParabolicComplexL2 n ℓ where
  toFun x := WithLp.toLp 2 (Complexification.ofReal x)
  map_add' x y := by
    simp only [← Complexification.ofRealLI_apply, map_add, WithLp.toLp_add]
  map_smul' r x := by
    simp only [← Complexification.ofRealLI_apply, map_smul]
    apply WithLp.ofLp_injective
    simp [WithLp.ofLp_smul]
  norm_map' x := WithLp.complexification_norm_toLp_ofReal x

@[simp]
lemma realEmbL2_apply (n : ℕ) (ℓ : ℝ) (x : ParabolicL2Space n ℓ) :
    realEmbL2 n ℓ x = WithLp.toLp 2 (Complexification.ofReal x) := by rfl

/-- Real-part projection `ParabolicComplexL2 n ℓ →L[ℝ] ParabolicL2Space n ℓ`. -/
def rePartL2 (n : ℕ) (ℓ : ℝ) : ParabolicComplexL2 n ℓ →L[ℝ] ParabolicL2Space n ℓ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z.ofLp.re
      map_add' := fun z w ↦ by
        simp only [WithLp.ofLp_add, ← Complexification.reCLM_apply, map_add]
      map_smul' := fun r z ↦ by
        simp only [RingHom.id_apply, WithLp.ofLp_smul, ← Complexification.reCLM_apply, map_smul] }
    1
    (fun z ↦ by
      rw [one_mul]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [WithLp.complexification_norm_sq_eq]; exact le_add_of_nonneg_right (sq_nonneg _))

/-- Imaginary-part projection `ParabolicComplexL2 n ℓ →L[ℝ] ParabolicL2Space n ℓ`. -/
def imPartL2 (n : ℕ) (ℓ : ℝ) : ParabolicComplexL2 n ℓ →L[ℝ] ParabolicL2Space n ℓ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z.ofLp.im
      map_add' := fun z w ↦ by
        simp only [WithLp.ofLp_add, ← Complexification.imCLM_apply, map_add]
      map_smul' := fun r z ↦ by
        simp only [RingHom.id_apply, WithLp.ofLp_smul, ← Complexification.imCLM_apply, map_smul] }
    1
    (fun z ↦ by
      rw [one_mul]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [WithLp.complexification_norm_sq_eq]; exact le_add_of_nonneg_left (sq_nonneg _))

/-- Complex conjugation `x + i y ↦ x - i y` on `ParabolicComplexL2 n ℓ`. -/
def conjL2 (n : ℕ) (ℓ : ℝ) : ParabolicComplexL2 n ℓ →L[ℝ] ParabolicComplexL2 n ℓ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 ⟨z.ofLp.re, -z.ofLp.im⟩
      map_add' := fun z w ↦ by
        have hre : (z + w).ofLp.re = z.ofLp.re + w.ofLp.re := by
          rw [WithLp.ofLp_add, ← Complexification.reCLM_apply, map_add,
            Complexification.reCLM_apply, Complexification.reCLM_apply]
        have him : (z + w).ofLp.im = z.ofLp.im + w.ofLp.im := by
          rw [WithLp.ofLp_add, ← Complexification.imCLM_apply, map_add,
            Complexification.imCLM_apply, Complexification.imCLM_apply]
        apply WithLp.ofLp_injective
        conv_rhs => rw [WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
        rw [WithLp.ofLp_toLp]
        apply Complexification.ext
        · conv_rhs =>
            rw [← Complexification.reCLM_apply, map_add, Complexification.reCLM_apply,
              Complexification.reCLM_apply]
          exact hre
        · conv_rhs =>
            rw [← Complexification.imCLM_apply, map_add, Complexification.imCLM_apply,
              Complexification.imCLM_apply]
          rw [him, neg_add]
      map_smul' := fun r z ↦ by
        have hre : (r • z).ofLp.re = r • z.ofLp.re := by
          rw [WithLp.ofLp_smul, ← Complexification.reCLM_apply, map_smul,
            Complexification.reCLM_apply]
        have him : (r • z).ofLp.im = r • z.ofLp.im := by
          rw [WithLp.ofLp_smul, ← Complexification.imCLM_apply, map_smul,
            Complexification.imCLM_apply]
        apply WithLp.ofLp_injective
        rw [RingHom.id_apply]
        conv_rhs => rw [WithLp.ofLp_smul, WithLp.ofLp_toLp]
        rw [WithLp.ofLp_toLp]
        apply Complexification.ext
        · conv_rhs =>
            rw [← Complexification.reCLM_apply, map_smul, Complexification.reCLM_apply]
          exact hre
        · conv_rhs =>
            rw [← Complexification.imCLM_apply, map_smul, Complexification.imCLM_apply]
          rw [him, smul_neg] }
    1
    (fun z ↦ by
      rw [one_mul]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [WithLp.complexification_norm_sq_eq, WithLp.complexification_norm_sq_eq,
          WithLp.ofLp_toLp]
        change ‖z.ofLp.re‖ ^ 2 + ‖-z.ofLp.im‖ ^ 2 ≤ ‖z.ofLp.re‖ ^ 2 + ‖z.ofLp.im‖ ^ 2
        rw [norm_neg])

@[simp]
lemma rePartL2_apply (n : ℕ) (ℓ : ℝ) (z : ParabolicComplexL2 n ℓ) :
    rePartL2 n ℓ z = z.ofLp.re := by rfl

@[simp]
lemma imPartL2_apply (n : ℕ) (ℓ : ℝ) (z : ParabolicComplexL2 n ℓ) :
    imPartL2 n ℓ z = z.ofLp.im := by rfl

@[simp]
lemma conjL2_apply_re (n : ℕ) (ℓ : ℝ) (z : ParabolicComplexL2 n ℓ) :
    (conjL2 n ℓ z).ofLp.re = z.ofLp.re := by rfl

@[simp]
lemma conjL2_apply_im (n : ℕ) (ℓ : ℝ) (z : ParabolicComplexL2 n ℓ) :
    (conjL2 n ℓ z).ofLp.im = -z.ofLp.im := by rfl

lemma conjL2_realEmbL2 (n : ℕ) (ℓ : ℝ) (x : ParabolicL2Space n ℓ) :
    conjL2 n ℓ (realEmbL2 n ℓ x) = realEmbL2 n ℓ x := by
  apply WithLp.ofLp_injective 2
  apply Complexification.ext
  · simp [Complexification.ofReal_re]
  · simp [Complexification.ofReal_im]

lemma eq_realEmbL2_of_im_eq_zero {n : ℕ} {ℓ : ℝ} {z : ParabolicComplexL2 n ℓ}
    (hz : z.ofLp.im = 0) : z = realEmbL2 n ℓ z.ofLp.re := by
  apply WithLp.ofLp_injective 2
  apply Complexification.ext
  · simp [Complexification.ofReal_re]
  · simp [hz, Complexification.ofReal_im]

/-- Continuous `ℝ`-linear map sending a matrix `M : Matrix (Fin n) (Fin n) ℝ` to its
multiplication operator on `ParabolicL2Space n ℓ`. -/
def matLpOpCLM (n : ℕ) (ℓ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (ParabolicL2Space n ℓ →L[ℝ] ParabolicL2Space n ℓ) :=
  let toCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ⟨(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap,
      Matrix.continuous_toEuclideanCLM⟩
  (ContinuousLinearMap.compLpL₂ 2
    (volume.restrict (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1))))
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))).comp
      toCLM

/-- Pointwise-in-`y` matrix multiplication operator `u ↦ (y ↦ M (u y))` on `ParabolicL2Space n ℓ`.
-/
def matLpOp {n : ℕ} (ℓ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ParabolicL2Space n ℓ →L[ℝ] ParabolicL2Space n ℓ :=
  matLpOpCLM n ℓ M

/-- Complexified matrix multiplication operator on `ParabolicComplexL2 n ℓ`. -/
def matComplexLpOp {n : ℕ} (ℓ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ParabolicComplexL2 n ℓ →L[ℂ] ParabolicComplexL2 n ℓ :=
  (matLpOp ℓ M).complexifyL2

lemma matLpOp_def {n : ℕ} (ℓ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matLpOp ℓ M =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M).compLpL 2
        (volume.restrict (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1)))) := by
  ext1 u
  change matLpOpCLM n ℓ M u = _
  rw [matLpOpCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compLpL₂_apply_apply]
  rfl

lemma matLpOpCLM_apply {n : ℕ} (ℓ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matLpOpCLM n ℓ M = matLpOp ℓ M := by rfl

lemma matComplexLpOp_def {n : ℕ} (ℓ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matComplexLpOp ℓ M = (matLpOp ℓ M).complexifyL2 := by rfl

@[simp]
lemma matLpOp_zero {n : ℕ} (ℓ : ℝ) : matLpOp ℓ (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rw [← matLpOpCLM_apply, map_zero]

@[simp]
lemma matLpOp_add {n : ℕ} (ℓ : ℝ) (M N : Matrix (Fin n) (Fin n) ℝ) :
    matLpOp ℓ (M + N) = matLpOp ℓ M + matLpOp ℓ N := by
  rw [← matLpOpCLM_apply, map_add, matLpOpCLM_apply, matLpOpCLM_apply]

@[simp]
lemma matLpOp_sub {n : ℕ} (ℓ : ℝ) (M N : Matrix (Fin n) (Fin n) ℝ) :
    matLpOp ℓ (M - N) = matLpOp ℓ M - matLpOp ℓ N := by
  rw [← matLpOpCLM_apply, map_sub, matLpOpCLM_apply, matLpOpCLM_apply]

@[simp]
lemma matLpOp_smul {n : ℕ} (ℓ : ℝ) (r : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matLpOp ℓ (r • M) = r • matLpOp ℓ M := by
  rw [← matLpOpCLM_apply, map_smul, matLpOpCLM_apply]

@[simp]
lemma matLpOp_one {n : ℕ} (ℓ : ℝ) :
    matLpOp ℓ (1 : Matrix (Fin n) (Fin n) ℝ) = ContinuousLinearMap.id ℝ _ := by
  ext1 u
  apply MeasureTheory.Lp.ext
  filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)).coeFn_compLpL
    u] with x hx
  simpa [matLpOp_def, map_one] using hx

@[simp]
lemma matLpOp_mul {n : ℕ} (ℓ : ℝ) (M N : Matrix (Fin n) (Fin n) ℝ) :
    matLpOp ℓ (M * N) = (matLpOp ℓ M).comp (matLpOp ℓ N) := by
  ext1 u
  apply MeasureTheory.Lp.ext
  filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ) (M * N)).coeFn_compLpL u,
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).coeFn_compLpL (matLpOp ℓ N u),
    (Matrix.toEuclideanCLM (𝕜 := ℝ) N).coeFn_compLpL u] with x hMN hM hN
  have hMN' : (matLpOp ℓ (M * N) u) x = (Matrix.toEuclideanCLM (𝕜 := ℝ) (M * N)) (u x) := by
    rw [matLpOp_def]; exact hMN
  have hM' : (matLpOp ℓ M (matLpOp ℓ N u)) x =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M) ((matLpOp ℓ N u) x) := by
    rw [matLpOp_def]; exact hM
  have hN' : (matLpOp ℓ N u) x = (Matrix.toEuclideanCLM (𝕜 := ℝ) N) (u x) := by
    rw [matLpOp_def]; exact hN
  change (matLpOp ℓ (M * N) u) x = (matLpOp ℓ M (matLpOp ℓ N u)) x
  rw [hMN', hM', hN', map_mul, mul_apply_eq_comp]

lemma norm_matLpOp_le {n : ℕ} (ℓ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖matLpOp ℓ M‖ ≤ matL2Norm M := by
  rw [matLpOp_def, matL2Norm_def]
  exact ContinuousLinearMap.norm_compLpL_le _

lemma norm_matComplexLpOp_le {n : ℕ} (ℓ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖matComplexLpOp ℓ M‖ ≤ matL2Norm M := by
  rw [matComplexLpOp_def, ContinuousLinearMap.norm_complexifyL2]
  exact norm_matLpOp_le ℓ M

@[simp]
lemma matComplexLpOp_zero {n : ℕ} (ℓ : ℝ) :
    matComplexLpOp ℓ (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [matComplexLpOp_def, ContinuousLinearMap.complexifyL2_zero]

@[simp]
lemma matComplexLpOp_add {n : ℕ} (ℓ : ℝ) (M N : Matrix (Fin n) (Fin n) ℝ) :
    matComplexLpOp ℓ (M + N) = matComplexLpOp ℓ M + matComplexLpOp ℓ N := by
  simp [matComplexLpOp_def, ContinuousLinearMap.complexifyL2_add]

@[simp]
lemma matComplexLpOp_smul {n : ℕ} (ℓ : ℝ) (r : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matComplexLpOp ℓ (r • M) = r • matComplexLpOp ℓ M := by
  simp [matComplexLpOp_def, ContinuousLinearMap.complexifyL2_smul]

@[simp]
lemma matComplexLpOp_sub {n : ℕ} (ℓ : ℝ) (M N : Matrix (Fin n) (Fin n) ℝ) :
    matComplexLpOp ℓ (M - N) = matComplexLpOp ℓ M - matComplexLpOp ℓ N := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ N, matComplexLpOp_add, matComplexLpOp_smul,
    neg_one_smul, ← sub_eq_add_neg]

@[simp]
lemma matComplexLpOp_one {n : ℕ} (ℓ : ℝ) :
    matComplexLpOp ℓ (1 : Matrix (Fin n) (Fin n) ℝ) = ContinuousLinearMap.id ℂ _ := by
  simp [matComplexLpOp_def, ContinuousLinearMap.complexifyL2_id]

@[simp]
lemma matComplexLpOp_mul {n : ℕ} (ℓ : ℝ) (M N : Matrix (Fin n) (Fin n) ℝ) :
    matComplexLpOp ℓ (M * N) = (matComplexLpOp ℓ M).comp (matComplexLpOp ℓ N) := by
  simp [matComplexLpOp_def, ContinuousLinearMap.complexifyL2_comp]

lemma matComplexLpOp_realEmbL2 {n : ℕ} (ℓ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (u : ParabolicL2Space n ℓ) :
    matComplexLpOp ℓ M (realEmbL2 n ℓ u) = realEmbL2 n ℓ (matLpOp ℓ M u) := by
  rw [matComplexLpOp_def, realEmbL2_apply, realEmbL2_apply,
    ContinuousLinearMap.complexifyL2_toLp_ofReal]

lemma matLpOp_adjoint {n : ℕ} (ℓ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ContinuousLinearMap.adjoint (matLpOp ℓ M) = matLpOp ℓ Mᵀ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (matLpOp ℓ Mᵀ) (matLpOp ℓ M)).mpr fun u v ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ).coeFn_compLpL u,
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).coeFn_compLpL v] with y hu hv
  have hu' : (matLpOp ℓ Mᵀ u) y = (Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ) (u y) := by
    rw [matLpOp_def]; exact hu
  have hv' : (matLpOp ℓ M v) y = (Matrix.toEuclideanCLM (𝕜 := ℝ) M) (v y) := by
    rw [matLpOp_def]; exact hv
  rw [hu', hv', ← Matrix.conjTranspose_eq_transpose_of_trivial M, ← Matrix.adjoint_toEuclideanCLM,
    ContinuousLinearMap.adjoint_inner_left]

lemma matLpOp_inner_eq_setIntegral {n : ℕ} (ℓ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : ParabolicL2Space n ℓ) :
    ⟪u, matLpOp ℓ M v⟫_ℝ =
      ∫ y in (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1))),
        (u y).ofLp ⬝ᵥ M *ᵥ (v y).ofLp := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ) M).coeFn_compLpL v] with y hy
  have hy' : (matLpOp ℓ M v) y = (Matrix.toEuclideanCLM (𝕜 := ℝ) M) (v y) := by
    rw [matLpOp_def]; exact hy
  rw [hy', Matrix.inner_toEuclideanCLM]

lemma lpCoord_matLpOp {n : ℕ} (ℓ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (u : ParabolicL2Space n ℓ) (i : Fin n) :
    lpCoord (matLpOp ℓ M u) i = ∑ j : Fin n, M i j • lpCoord u j := by
  let μ := volume.restrict (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1)))
  apply MeasureTheory.Lp.ext
  have h1 := coeFn_lpCoord (matLpOp ℓ M u) i
  have h2 := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).coeFn_compLpL u
  have h3 := Lp.coeFn_finsetSum Finset.univ (fun j : Fin n ↦ M i j • lpCoord u j)
  have h4 : ∀ j : Fin n, (M i j • lpCoord u j) =ᵐ[μ] fun x ↦ M i j * (u x j) := fun j ↦ by
    filter_upwards [Lp.coeFn_smul (M i j) (lpCoord u j), coeFn_lpCoord u j] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  filter_upwards [h1, h2, h3, Filter.eventually_all.mpr h4] with x hx1 hx2 hx3 hx4
  rw [hx1, hx3, Finset.sum_apply]
  have hx2' : (matLpOp ℓ M u) x = Matrix.toEuclideanCLM (𝕜 := ℝ) M (u x) := by
    rw [matLpOp_def]; exact hx2
  rw [hx2', Matrix.toEuclideanCLM_apply_apply]
  exact Finset.sum_congr rfl fun j _ ↦ (hx4 j).symm

end SpacesAndMatrices

/-! ### 2. Componentwise Dirichlet Laplacian on `L²((0, ℓ); ℝⁿ)` -/

section VectorDirichletLaplacian

private lemma mem_vecDirichlet_add {n : ℕ} (ℓ : ℝ) {u v : ParabolicL2Space n ℓ}
    (hu : ∀ i, lpCoord u i ∈ (dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain)
    (hv : ∀ i, lpCoord v i ∈ (dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain) (i : Fin n) :
    lpCoord (u + v) i ∈ (dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain := by
  rw [lpCoord_add]
  exact (dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain.add_mem (hu i) (hv i)

private lemma mem_vecDirichlet_smul {n : ℕ} (ℓ : ℝ) (c : ℝ) {u : ParabolicL2Space n ℓ}
    (hu : ∀ i, lpCoord u i ∈ (dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain) (i : Fin n) :
    lpCoord (c • u) i ∈ (dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain := by
  rw [lpCoord_smul]
  exact (dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain.smul_mem c (hu i)

private def vecDirichletDomain (n : ℕ) (ℓ : ℝ) : Submodule ℝ (ParabolicL2Space n ℓ) where
  carrier := {u | ∀ i : Fin n, lpCoord u i ∈ (dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain}
  zero_mem' _ := by
    rw [lpCoord_zero]; exact (dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain.zero_mem
  add_mem' := mem_vecDirichlet_add ℓ
  smul_mem' := mem_vecDirichlet_smul ℓ

/-- Componentwise Dirichlet Laplacian `Δ_n` on `ParabolicL2Space n ℓ = L²((0, ℓ); ℝⁿ)` with
domain `H²(0, ℓ) ∩ H₀¹(0, ℓ)` (each coordinate in `dom(dirichletLaplacianL2 (intervalDomain 0 ℓ))`).
-/
def vecDirichletLaplacianL2 (n : ℕ) (ℓ : ℝ) :
    ParabolicL2Space n ℓ →ₗ.[ℝ] ParabolicL2Space n ℓ where
  domain := vecDirichletDomain n ℓ
  toFun :=
    let μ := volume.restrict (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1)))
    { toFun := fun u ↦ (lpEuclideanEquiv ℝ μ n).symm (WithLp.toLp 2 fun i ↦
        dirichletLaplacianL2 (intervalDomain 0 ℓ) ⟨lpCoord u.1 i, u.2 i⟩)
      map_add' := fun u v ↦ by
        rw [← map_add]
        congr 1
        refine PiLp.ext fun i ↦ ?_
        simp only [PiLp.add_apply]
        change dirichletLaplacianL2 (intervalDomain 0 ℓ) ⟨lpCoord (u + v).1 i, (u + v).2 i⟩ =
          dirichletLaplacianL2 (intervalDomain 0 ℓ) ⟨lpCoord u.1 i, u.2 i⟩ +
            dirichletLaplacianL2 (intervalDomain 0 ℓ) ⟨lpCoord v.1 i, v.2 i⟩
        exact (congrArg (dirichletLaplacianL2 (intervalDomain 0 ℓ))
          (Subtype.ext (lpCoord_add u.1 v.1 i))).trans
          ((dirichletLaplacianL2 (intervalDomain 0 ℓ)).map_add
            ⟨lpCoord u.1 i, u.2 i⟩ ⟨lpCoord v.1 i, v.2 i⟩)
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        refine PiLp.ext fun i ↦ ?_
        simp only [PiLp.smul_apply]
        change dirichletLaplacianL2 (intervalDomain 0 ℓ) ⟨lpCoord (c • u).1 i, (c • u).2 i⟩ =
          c • dirichletLaplacianL2 (intervalDomain 0 ℓ) ⟨lpCoord u.1 i, u.2 i⟩
        exact (congrArg (dirichletLaplacianL2 (intervalDomain 0 ℓ))
          (Subtype.ext (lpCoord_smul c u.1 i))).trans
          ((dirichletLaplacianL2 (intervalDomain 0 ℓ)).map_smul c ⟨lpCoord u.1 i, u.2 i⟩) }

@[simp]
lemma mem_vecDirichletLaplacianL2_domain_iff {n : ℕ} (ℓ : ℝ) (u : ParabolicL2Space n ℓ) :
    u ∈ (vecDirichletLaplacianL2 n ℓ).domain ↔
      ∀ i : Fin n, lpCoord u i ∈ (dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain := by rfl

@[simp]
lemma lpCoord_vecDirichletLaplacianL2 {n : ℕ} (ℓ : ℝ)
    (u : (vecDirichletLaplacianL2 n ℓ).domain) (i : Fin n) :
    lpCoord (vecDirichletLaplacianL2 n ℓ u) i =
      dirichletLaplacianL2 (intervalDomain 0 ℓ)
        ⟨lpCoord (u : ParabolicL2Space n ℓ) i,
          (mem_vecDirichletLaplacianL2_domain_iff ℓ u.1).mp u.2 i⟩ := by
  change lpCoord ((lpEuclideanEquiv ℝ _ n).symm _) i = _
  rw [lpCoord_lpEuclideanEquiv_symm, PiLp.toLp_apply]

lemma dense_vecDirichletLaplacianL2_domain (n : ℕ) (ℓ : ℝ) :
    Dense ((vecDirichletLaplacianL2 n ℓ).domain : Set (ParabolicL2Space n ℓ)) := by
  let μ := volume.restrict (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1)))
  let D₁ := ((dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain : Set (ParabolicScalarL2 ℓ))
  have hD₁ : Dense D₁ := dense_dirichletLaplacianL2_domain (intervalDomain 0 ℓ)
  rw [Metric.dense_iff]
  intro u ε hε
  let r : ℝ := ε / Real.sqrt (n + 1 : ℝ)
  have hr : 0 < r := div_pos hε (Real.sqrt_pos.mpr (by positivity))
  have hcoord (i : Fin n) : ∃ v : ParabolicScalarL2 ℓ, v ∈ D₁ ∧ dist v (lpCoord u i) < r := by
    obtain ⟨v, hv_ball, hv_mem⟩ := Metric.dense_iff.mp hD₁ (lpCoord u i) r hr
    exact ⟨v, hv_mem, Metric.mem_ball.mp hv_ball⟩
  choose f hf_mem hf_dist using hcoord
  let v : ParabolicL2Space n ℓ := (lpEuclideanEquiv ℝ μ n).symm (WithLp.toLp 2 f)
  have hv_dom : v ∈ (vecDirichletLaplacianL2 n ℓ).domain := by
    rw [mem_vecDirichletLaplacianL2_domain_iff]
    intro i; dsimp only [v]; rw [lpCoord_lpEuclideanEquiv_symm, PiLp.toLp_apply]; exact hf_mem i
  refine ⟨v, ?_, hv_dom⟩
  rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le,
    norm_sq_eq_sum_norm_lpCoord_sq]
  have hterm (i : Fin n) : ‖lpCoord (v - u) i‖ ^ 2 < r ^ 2 := by
    rw [lpCoord_sub, show lpCoord v i = f i by
      dsimp only [v]; rw [lpCoord_lpEuclideanEquiv_symm, PiLp.toLp_apply], ← dist_eq_norm]
    exact sq_lt_sq₀ dist_nonneg hr.le |>.mpr (hf_dist i)
  have hsum : ∑ i : Fin n, ‖lpCoord (v - u) i‖ ^ 2 ≤ (n : ℝ) * r ^ 2 := by
    calc ∑ i : Fin n, ‖lpCoord (v - u) i‖ ^ 2
        ≤ ∑ _i : Fin n, r ^ 2 := Finset.sum_le_sum fun i _ ↦ (hterm i).le
      _ = (n : ℝ) * r ^ 2 := by simp
  have hnr : (n : ℝ) * r ^ 2 < ε ^ 2 := by
    have hsq : Real.sqrt (n + 1 : ℝ) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    rw [show r ^ 2 = ε ^ 2 / ((n : ℝ) + 1) by simp only [r, div_pow, hsq]]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ε]
  exact hsum.trans_lt hnr

private lemma lpEuclideanEquiv_ofLp_eq_lpCoord {n : ℕ} (ℓ : ℝ) (w : ParabolicL2Space n ℓ)
    (i : Fin n) :
    ((lpEuclideanEquiv ℝ
      (volume.restrict (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1)))) n w).ofLp i) =
      lpCoord w i :=
  (lpCoord_def w i).symm

lemma vecDirichletLaplacianL2_symm (n : ℕ) (ℓ : ℝ)
    (u v : (vecDirichletLaplacianL2 n ℓ).domain) :
    ⟪vecDirichletLaplacianL2 n ℓ u, (v : ParabolicL2Space n ℓ)⟫_ℝ =
      ⟪(u : ParabolicL2Space n ℓ), vecDirichletLaplacianL2 n ℓ v⟫_ℝ := by
  let μ := volume.restrict (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1)))
  rw [← (lpEuclideanEquiv ℝ μ n).inner_map_map, ← (lpEuclideanEquiv ℝ μ n).inner_map_map,
    PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lpEuclideanEquiv_ofLp_eq_lpCoord, lpEuclideanEquiv_ofLp_eq_lpCoord,
    lpEuclideanEquiv_ofLp_eq_lpCoord, lpEuclideanEquiv_ofLp_eq_lpCoord,
    lpCoord_vecDirichletLaplacianL2, lpCoord_vecDirichletLaplacianL2]
  exact dirichletLaplacianL2_symm (intervalDomain 0 ℓ)
    ⟨lpCoord u.1 i, (mem_vecDirichletLaplacianL2_domain_iff ℓ u.1).mp u.2 i⟩
    ⟨lpCoord v.1 i, (mem_vecDirichletLaplacianL2_domain_iff ℓ v.1).mp v.2 i⟩

lemma isSelfAdjoint_vecDirichletLaplacianL2 (n : ℕ) (ℓ : ℝ) :
    IsSelfAdjoint (vecDirichletLaplacianL2 n ℓ) := by
  let μ := volume.restrict (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1)))
  let Δ := vecDirichletLaplacianL2 n ℓ
  rw [LinearPMap.isSelfAdjoint_def]
  have hd : Dense (Δ.domain : Set (ParabolicL2Space n ℓ)) :=
    dense_vecDirichletLaplacianL2_domain n ℓ
  have hfa : Δ.IsFormalAdjoint Δ := vecDirichletLaplacianL2_symm n ℓ
  have hle : Δ ≤ Δ.adjoint := hfa.le_adjoint hd
  refine le_antisymm ?_ hle
  refine ⟨fun y hy ↦ ?_, fun _ _ hxy ↦ (hle.2 hxy.symm).symm⟩
  set g := y - Δ.adjoint ⟨y, hy⟩
  set u : ParabolicL2Space n ℓ := (lpEuclideanEquiv ℝ μ n).symm
    (WithLp.toLp 2 fun i ↦ dirichletResolventL2 (intervalDomain 0 ℓ) one_pos (lpCoord g i))
  have hu_mem : u ∈ Δ.domain := by
    rw [mem_vecDirichletLaplacianL2_domain_iff]
    intro i; dsimp only [u]; rw [lpCoord_lpEuclideanEquiv_symm, PiLp.toLp_apply]
    exact dirichletResolventL2_mem_domain (intervalDomain 0 ℓ) (lpCoord g i)
  have hu_eq : u - Δ ⟨u, hu_mem⟩ = g := by
    apply (lpEuclideanEquiv ℝ μ n).injective
    refine PiLp.ext fun i ↦ ?_
    rw [lpEuclideanEquiv_ofLp_eq_lpCoord, lpEuclideanEquiv_ofLp_eq_lpCoord,
      lpCoord_sub, lpCoord_vecDirichletLaplacianL2]
    have hcoord : lpCoord u i =
        dirichletResolventL2 (intervalDomain 0 ℓ) one_pos (lpCoord g i) := by
      dsimp only [u]; rw [lpCoord_lpEuclideanEquiv_symm, PiLp.toLp_apply]
    have hact := dirichletLaplacianL2_apply_resolvent_one (intervalDomain 0 ℓ) (lpCoord g i)
    have hsub := congrArg (dirichletLaplacianL2 (intervalDomain 0 ℓ))
      (Subtype.ext hcoord :
        (⟨lpCoord u i, (mem_vecDirichletLaplacianL2_domain_iff ℓ u).mp hu_mem i⟩ :
          (dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain) =
        ⟨dirichletResolventL2 (intervalDomain 0 ℓ) one_pos (lpCoord g i),
          dirichletResolventL2_mem_domain _ _⟩)
    rw [hsub, hact, hcoord, sub_sub_cancel]
  have hdiff : ∀ z : Δ.domain, ⟪u - y, (z : ParabolicL2Space n ℓ) - Δ z⟫_ℝ = 0 := fun z ↦ by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, ← vecDirichletLaplacianL2_symm n ℓ
        ⟨u, hu_mem⟩ z, ← (LinearPMap.adjoint_isFormalAdjoint hd) ⟨y, hy⟩ z]
    have h1 : ⟪u, (z : ParabolicL2Space n ℓ)⟫_ℝ - ⟪Δ ⟨u, hu_mem⟩, (z : ParabolicL2Space n ℓ)⟫_ℝ =
        ⟪g, (z : ParabolicL2Space n ℓ)⟫_ℝ := by rw [← inner_sub_left, hu_eq]
    have h2 :
        ⟪y, (z : ParabolicL2Space n ℓ)⟫_ℝ - ⟪Δ.adjoint ⟨y, hy⟩, (z : ParabolicL2Space n ℓ)⟫_ℝ =
          ⟪g, (z : ParabolicL2Space n ℓ)⟫_ℝ := by rw [← inner_sub_left]
    linarith
  set z0 : ParabolicL2Space n ℓ := (lpEuclideanEquiv ℝ μ n).symm
    (WithLp.toLp 2 fun i ↦ dirichletResolventL2 (intervalDomain 0 ℓ) one_pos (lpCoord (u - y) i))
  have hz0_mem : z0 ∈ Δ.domain := by
    rw [mem_vecDirichletLaplacianL2_domain_iff]
    intro i; dsimp only [z0]; rw [lpCoord_lpEuclideanEquiv_symm, PiLp.toLp_apply]
    exact dirichletResolventL2_mem_domain (intervalDomain 0 ℓ) (lpCoord (u - y) i)
  have hz0_eq : z0 - Δ ⟨z0, hz0_mem⟩ = u - y := by
    apply (lpEuclideanEquiv ℝ μ n).injective
    refine PiLp.ext fun i ↦ ?_
    rw [lpEuclideanEquiv_ofLp_eq_lpCoord, lpEuclideanEquiv_ofLp_eq_lpCoord,
      lpCoord_sub, lpCoord_vecDirichletLaplacianL2]
    have hcoord : lpCoord z0 i =
        dirichletResolventL2 (intervalDomain 0 ℓ) one_pos (lpCoord (u - y) i) := by
      dsimp only [z0]; rw [lpCoord_lpEuclideanEquiv_symm, PiLp.toLp_apply]
    have hact := dirichletLaplacianL2_apply_resolvent_one (intervalDomain 0 ℓ) (lpCoord (u - y) i)
    have hsub := congrArg (dirichletLaplacianL2 (intervalDomain 0 ℓ))
      (Subtype.ext hcoord :
        (⟨lpCoord z0 i, (mem_vecDirichletLaplacianL2_domain_iff ℓ z0).mp hz0_mem i⟩ :
          (dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain) =
        ⟨dirichletResolventL2 (intervalDomain 0 ℓ) one_pos (lpCoord (u - y) i),
          dirichletResolventL2_mem_domain _ _⟩)
    rw [hsub, hact, hcoord, sub_sub_cancel]
  have huy : u - y = 0 := inner_self_eq_zero.mp <| by
    have hz := hdiff ⟨z0, hz0_mem⟩
    rwa [hz0_eq] at hz
  rwa [← sub_eq_zero.mp huy]

/-- Scalar Poincaré/Friedrichs inequality on `intervalDomain 0 ℓ` for `u ∈ dom(Δ_{D,2})`:
`(π / ℓ)² ‖u‖² ≤ -⟪Δ_{D,2} u, u⟫`. -/
lemma poincare_dirichletLaplacianL2 {ℓ : ℝ} (hℓ : 0 < ℓ)
    (u : (dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain) :
    (Real.pi / ℓ) ^ 2 * ‖(u : ParabolicScalarL2 ℓ)‖ ^ 2 ≤
      -⟪dirichletLaplacianL2 (intervalDomain 0 ℓ) u, (u : ParabolicScalarL2 ℓ)⟫_ℝ := by
  obtain ⟨uW, huW, hu⟩ := exists_w1p0_of_mem_dirichletLaplacianL2_domain (intervalDomain 0 ℓ) u
  have hpoin := (isGreatest_mul_norm_value_sq_le_energyFormH1_intervalDomain hℓ).1 uW
  rw [sub_zero, energyFormH1_one_zero_zero_eq_inner, hu uW, huW] at hpoin
  exact hpoin

/-- Vector Poincaré/Friedrichs inequality for `vecDirichletLaplacianL2 n ℓ`:
`(π / ℓ)² ‖u‖² ≤ -⟪Δ_n u, u⟫`. -/
lemma poincare_vecDirichletLaplacianL2 {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (u : (vecDirichletLaplacianL2 n ℓ).domain) :
    (Real.pi / ℓ) ^ 2 * ‖(u : ParabolicL2Space n ℓ)‖ ^ 2 ≤
      -⟪vecDirichletLaplacianL2 n ℓ u, (u : ParabolicL2Space n ℓ)⟫_ℝ := by
  let μ := volume.restrict (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1)))
  rw [norm_sq_eq_sum_norm_lpCoord_sq (u : ParabolicL2Space n ℓ), Finset.mul_sum,
    ← (lpEuclideanEquiv ℝ μ n).inner_map_map, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [lpEuclideanEquiv_ofLp_eq_lpCoord, lpEuclideanEquiv_ofLp_eq_lpCoord,
    lpCoord_vecDirichletLaplacianL2]
  exact poincare_dirichletLaplacianL2 hℓ
    ⟨lpCoord u.1 i, (mem_vecDirichletLaplacianL2_domain_iff ℓ u.1).mp u.2 i⟩

lemma matLpOp_mem_vecDirichletLaplacianL2_domain {n : ℕ} (ℓ : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) {u : ParabolicL2Space n ℓ}
    (hu : u ∈ (vecDirichletLaplacianL2 n ℓ).domain) :
    matLpOp ℓ M u ∈ (vecDirichletLaplacianL2 n ℓ).domain := by
  rw [mem_vecDirichletLaplacianL2_domain_iff] at hu ⊢
  intro i
  rw [lpCoord_matLpOp]
  exact (dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain.sum_mem fun j _ ↦
    (dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain.smul_mem (M i j) (hu j)

lemma vecDirichletLaplacianL2_matLpOp {n : ℕ} (ℓ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (u : (vecDirichletLaplacianL2 n ℓ).domain) :
    vecDirichletLaplacianL2 n ℓ ⟨matLpOp ℓ M u,
      matLpOp_mem_vecDirichletLaplacianL2_domain ℓ M u.2⟩ =
      matLpOp ℓ M (vecDirichletLaplacianL2 n ℓ u) := by
  let μ := volume.restrict (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1)))
  apply (lpEuclideanEquiv ℝ μ n).injective
  refine PiLp.ext fun i ↦ ?_
  rw [lpEuclideanEquiv_ofLp_eq_lpCoord, lpEuclideanEquiv_ofLp_eq_lpCoord,
    lpCoord_vecDirichletLaplacianL2]
  conv_rhs => rw [lpCoord_matLpOp]
  have hsum : (⟨lpCoord (matLpOp ℓ M u) i,
      (mem_vecDirichletLaplacianL2_domain_iff ℓ _).mp
        (matLpOp_mem_vecDirichletLaplacianL2_domain ℓ M u.2) i⟩ :
      (dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain) =
      ∑ j : Fin n, M i j • ⟨lpCoord (u : ParabolicL2Space n ℓ) j,
        (mem_vecDirichletLaplacianL2_domain_iff ℓ u.1).mp u.2 j⟩ := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, SetLike.val_smul] using lpCoord_matLpOp ℓ M u.1 i
  change (dirichletLaplacianL2 (intervalDomain 0 ℓ)).toFun _ = _
  rw [hsum, map_sum (dirichletLaplacianL2 (intervalDomain 0 ℓ)).toFun]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]
  exact congrArg (M i j • ·) (lpCoord_vecDirichletLaplacianL2 ℓ u j).symm

end VectorDirichletLaplacian

end Papers.arxiv_2308_05615
end
