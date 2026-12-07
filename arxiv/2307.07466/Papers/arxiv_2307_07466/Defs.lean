module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masha Naslidnyk, Motonobu Kanagawa, Toni
   Karvonen, Maren Mahsereci, "Comparing Scale Parameter Estimators for Gaussian Process
   Interpolation with the Brownian Motion Prior: Leave-One-Out Cross Validation and Maximum
   Likelihood", arXiv:2307.07466 (v3), https://arxiv.org/abs/2307.07466, DOI:
   https://doi.org/10.1137/23M1586884. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GaussianProcess.Calibration
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# General GP Regression, Scale Parameter Estimators, and Interval Partitions

This module formalizes Section 2 and Sections 3.1–3.2 of `arXiv:2307.07466v3`: Gaussian process
(GP) interpolation bridged to `ProbabilityTheory.simpleKrigingPredMean` and
`ProbabilityTheory.simpleKrigingPredCov`, maximum likelihood (ML), leave-one-out cross-validation
(LOO-CV), and interior cross-validation (ICV) scale parameter estimators, global optimality of the
closed-form ML and LOO-CV scale estimators over `(0, ∞)`, the one-step Schur-complement RKHS norm
recursion and sequential ML decomposition, the Brownian motion kernel $k(x, x') = \min(x, x')$,
and interval partitions and quasi-uniformity on `[0, T]`.

## Main declarations

* `Papers.arxiv_2307_07466.scaledKernel`, `Papers.arxiv_2307_07466.gramMatrix`,
  `Papers.arxiv_2307_07466.gpPostMean`, `Papers.arxiv_2307_07466.gpPostCov`,
  `Papers.arxiv_2307_07466.gpZeroPostMean`, `Papers.arxiv_2307_07466.gpZeroPostCov`,
  `Papers.arxiv_2307_07466.gpZeroPostVar`: Gram matrix and GP posterior moments.
* `Papers.arxiv_2307_07466.rkhsNormSqOn`, `Papers.arxiv_2307_07466.rkhsNormSqOn_insert_sub`:
  Mahalanobis / RKHS norm squared and one-step Schur-complement recursion.
* `Papers.arxiv_2307_07466.mlLoss`, `Papers.arxiv_2307_07466.looCVLoss`,
  `Papers.arxiv_2307_07466.sigmaSqMLGeneral`, `Papers.arxiv_2307_07466.sigmaSqMLSequential`,
  `Papers.arxiv_2307_07466.sigmaSqCVGeneral`, `Papers.arxiv_2307_07466.sigmaSqICVGeneral`,
  `Papers.arxiv_2307_07466.isMinOn_mlLoss_sigmaSqMLGeneral`,
  `Papers.arxiv_2307_07466.isMinOn_looCVLoss_sigmaSqCVGeneral`,
  `Papers.arxiv_2307_07466.sigmaSqMLGeneral_eq_sigmaSqMLSequential`: ML, LOO-CV, and ICV
  estimators, optimality, and sequential identity.
* `Papers.arxiv_2307_07466.bmKernel`, `Papers.arxiv_2307_07466.sigmaSqML`,
  `Papers.arxiv_2307_07466.sigmaSqCV`, `Papers.arxiv_2307_07466.sigmaSqICV`,
  `Papers.arxiv_2307_07466.IsIntervalPartition`, `Papers.arxiv_2307_07466.stepSize`,
  `Papers.arxiv_2307_07466.meshSize`, `Papers.arxiv_2307_07466.minStep`,
  `Papers.arxiv_2307_07466.IsQuasiUniformWith`, `Papers.arxiv_2307_07466.IsQuasiUniform`,
  `Papers.arxiv_2307_07466.stepSize_bounds_of_isQuasiUniformWith`,
  `Papers.arxiv_2307_07466.equispacedPts`,
  `Papers.arxiv_2307_07466.isQuasiUniform_equispacedPts`:
  Brownian kernel, partitions of `[0, T]`, quasi-uniformity bounds, and uniform grids.

## Source correspondence

* `main.tex` (`arXiv:2307.07466v3`):
  * Equations `\label{eq:scale-kernel}`, `\label{eq:rkhs-norm-recursion}`.
  * Section 3.2 unlabelled Definition (`main.tex:441-448`) and `\label{eq:quasi-uniformity-2}`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped Asymptotics BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2307_07466

/-! ### 1. General Gaussian process regression and Schur-complement recursion -/

section GPRegression

variable {Ω ι : Type*}

/-- Scaled covariance kernel $k_\sigma(x, x') = \sigma^2 k(x, x')$. -/
def scaledKernel (σSq : ℝ) (k : Ω → Ω → ℝ) (x x' : Ω) : ℝ :=
  σSq * k x x'

lemma scaledKernel_def (σSq : ℝ) (k : Ω → Ω → ℝ) :
    scaledKernel σSq k = fun x x' ↦ σSq * k x x' := by rfl

@[simp]
lemma scaledKernel_apply (σSq : ℝ) (k : Ω → Ω → ℝ) (x x' : Ω) :
    scaledKernel σSq k x x' = σSq * k x x' := by rfl

/-- Kernel Gram matrix $k(\mathbf{x}, \mathbf{x})_{i, j} = k(x_i, x_j)$. -/
def gramMatrix (k : Ω → Ω → ℝ) (xs : ι → Ω) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ k (xs i) (xs j)

lemma gramMatrix_def (k : Ω → Ω → ℝ) (xs : ι → Ω) :
    gramMatrix k xs = Matrix.of fun i j ↦ k (xs i) (xs j) := by rfl

@[simp]
lemma gramMatrix_apply (k : Ω → Ω → ℝ) (xs : ι → Ω) (i j : ι) :
    gramMatrix k xs i j = k (xs i) (xs j) := by rfl

@[simp]
lemma gramMatrix_scaledKernel (σSq : ℝ) (k : Ω → Ω → ℝ) (xs : ι → Ω) :
    gramMatrix (scaledKernel σSq k) xs = σSq • gramMatrix k xs := by
  ext i j; simp [scaledKernel_apply]

/-- Cross-covariance vector $k(x, \mathbf{x}) = [k(x, x_i)]_{i \in \iota}$. -/
def crossCovVec (k : Ω → Ω → ℝ) (xs : ι → Ω) (x : Ω) : ι → ℝ :=
  fun i ↦ k x (xs i)

@[simp]
lemma crossCovVec_apply (k : Ω → Ω → ℝ) (xs : ι → Ω) (x : Ω) (i : ι) :
    crossCovVec k xs x i = k x (xs i) := by rfl

@[simp]
lemma crossCovVec_scaledKernel (σSq : ℝ) (k : Ω → Ω → ℝ) (xs : ι → Ω) (x : Ω) :
    crossCovVec (scaledKernel σSq k) xs x = σSq • crossCovVec k xs x := by
  ext i; simp [scaledKernel_apply]

/-- Helper equivalence invariance of `Matrix` nonsingular inverse under index bijection. -/
private lemma matrix_reindex_inv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (A : Matrix α α ℝ) :
    (A.reindex e e)⁻¹ = A⁻¹.reindex e e := by
  simp [Matrix.reindex_apply]

/-- Nonsingular inverse of a nonzero scalar multiple `(c • A)⁻¹ = c⁻¹ • A⁻¹` over `ℝ`. -/
private lemma matrix_smul_inv {α : Type*} [Fintype α] [DecidableEq α] {c : ℝ} (hc : c ≠ 0)
    (A : Matrix α α ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ hA]
  · have hcA : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul, IsUnit.mul_iff]
      rintro ⟨_, hAdet⟩
      exact hA hAdet
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcA, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      smul_zero]

section FiniteObservations

variable [Fintype ι] [DecidableEq ι]

/-- GP posterior mean $m_N(x) = m(x) + k(x, \mathbf{x})^\top k(\mathbf{x}, \mathbf{x})^{-1}
(f(\mathbf{x}) - m(\mathbf{x}))$, defined via the canonical
`ProbabilityTheory.simpleKrigingPredMean`. -/
noncomputable def gpPostMean (m : Ω → ℝ) (k : Ω → Ω → ℝ) (xs : ι → Ω) (f : Ω → ℝ) (x : Ω) : ℝ :=
  simpleKrigingPredMean (gramMatrix k xs)
    (Matrix.of fun (_ : Unit) i ↦ k x (xs i))
    (f ∘ xs) (m ∘ xs) (fun _ ↦ m x) ()

lemma gpPostMean_def (m : Ω → ℝ) (k : Ω → Ω → ℝ) (xs : ι → Ω) (f : Ω → ℝ) (x : Ω) :
    gpPostMean m k xs f x =
      m x + crossCovVec k xs x ⬝ᵥ ((gramMatrix k xs)⁻¹ *ᵥ fun i ↦ f (xs i) - m (xs i)) := by
  simp [gpPostMean, simpleKrigingPredMean_apply, Matrix.mulVec, dotProduct, crossCovVec]

/-- GP posterior covariance $k_N(x, x') = k(x, x') - k(x, \mathbf{x})^\top
k(\mathbf{x}, \mathbf{x})^{-1} k(x', \mathbf{x})$, bridged to
`ProbabilityTheory.simpleKrigingPredCov` on two-point target evaluation. -/
noncomputable def gpPostCov (k : Ω → Ω → ℝ) (xs : ι → Ω) (x x' : Ω) : ℝ :=
  simpleKrigingPredCov
    (Matrix.of fun a b : Bool ↦ k (bif a then x' else x) (bif b then x' else x))
    (Matrix.of fun (a : Bool) i ↦ k (bif a then x' else x) (xs i))
    (gramMatrix k xs) false true

lemma gpPostCov_def (k : Ω → Ω → ℝ) (xs : ι → Ω) (x x' : Ω) :
    gpPostCov k xs x x' =
      k x x' - crossCovVec k xs x ⬝ᵥ ((gramMatrix k xs)⁻¹ *ᵥ crossCovVec k xs x') := by
  simp only [gpPostCov, simpleKrigingPredCov_apply, Matrix.of_apply, Bool.cond_false,
    Bool.cond_true, Matrix.mul_apply, Matrix.transpose_apply, crossCovVec_apply, dotProduct,
    Matrix.mulVec]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Zero-prior-mean GP posterior mean $m_N(x) = k(x, \mathbf{x})^\top
k(\mathbf{x}, \mathbf{x})^{-1} f(\mathbf{x})$. -/
noncomputable def gpZeroPostMean (k : Ω → Ω → ℝ) (xs : ι → Ω) (f : Ω → ℝ) (x : Ω) : ℝ :=
  gpPostMean (fun _ ↦ 0) k xs f x

lemma gpZeroPostMean_def (k : Ω → Ω → ℝ) (xs : ι → Ω) (f : Ω → ℝ) (x : Ω) :
    gpZeroPostMean k xs f x =
      crossCovVec k xs x ⬝ᵥ ((gramMatrix k xs)⁻¹ *ᵥ (f ∘ xs)) := by
  rw [gpZeroPostMean, gpPostMean_def, zero_add]
  have hsub : (fun i ↦ f (xs i) - (0 : ℝ)) = f ∘ xs := by ext i; simp
  rw [hsub]

/-- Zero-prior-mean GP posterior covariance $k_N(x, x')$. -/
noncomputable def gpZeroPostCov (k : Ω → Ω → ℝ) (xs : ι → Ω) (x x' : Ω) : ℝ :=
  gpPostCov k xs x x'

lemma gpZeroPostCov_def (k : Ω → Ω → ℝ) (xs : ι → Ω) (x x' : Ω) :
    gpZeroPostCov k xs x x' =
      k x x' - crossCovVec k xs x ⬝ᵥ ((gramMatrix k xs)⁻¹ *ᵥ crossCovVec k xs x') := by
  rw [gpZeroPostCov, gpPostCov_def]

/-- GP posterior variance $k_N(x) = k_N(x, x)$. -/
noncomputable def gpZeroPostVar (k : Ω → Ω → ℝ) (xs : ι → Ω) (x : Ω) : ℝ :=
  gpZeroPostCov k xs x x

lemma gpZeroPostVar_eq_gpZeroPostCov (k : Ω → Ω → ℝ) (xs : ι → Ω) (x : Ω) :
    gpZeroPostVar k xs x = gpZeroPostCov k xs x x := by rfl

lemma gpZeroPostVar_def (k : Ω → Ω → ℝ) (xs : ι → Ω) (x : Ω) :
    gpZeroPostVar k xs x =
      k x x - crossCovVec k xs x ⬝ᵥ ((gramMatrix k xs)⁻¹ *ᵥ crossCovVec k xs x) := by
  rw [gpZeroPostVar, gpZeroPostCov_def]

/-- The GP posterior mean is invariant under positive scaling $k_\sigma = \sigma^2 k$. -/
theorem gpZeroPostMean_scaledKernel {σSq : ℝ} (hσ : σSq ≠ 0)
    (k : Ω → Ω → ℝ) (xs : ι → Ω) (f : Ω → ℝ) (x : Ω) :
    gpZeroPostMean (scaledKernel σSq k) xs f x = gpZeroPostMean k xs f x := by
  rw [gpZeroPostMean_def, gpZeroPostMean_def, gramMatrix_scaledKernel, crossCovVec_scaledKernel,
    matrix_smul_inv hσ]
  simp [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, hσ]

/-- The GP posterior covariance scales linearly under $k_\sigma = \sigma^2 k$. -/
theorem gpZeroPostCov_scaledKernel {σSq : ℝ} (hσ : σSq ≠ 0)
    (k : Ω → Ω → ℝ) (xs : ι → Ω) (x x' : Ω) :
    gpZeroPostCov (scaledKernel σSq k) xs x x' = σSq * gpZeroPostCov k xs x x' := by
  rw [gpZeroPostCov_def, gpZeroPostCov_def, gramMatrix_scaledKernel, crossCovVec_scaledKernel,
    crossCovVec_scaledKernel, matrix_smul_inv hσ, scaledKernel_apply]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hcancel : σSq * (σSq⁻¹ * (σSq *
      (crossCovVec k xs x ⬝ᵥ ((gramMatrix k xs)⁻¹ *ᵥ crossCovVec k xs x')))) =
      σSq * (crossCovVec k xs x ⬝ᵥ ((gramMatrix k xs)⁻¹ *ᵥ crossCovVec k xs x')) := by
    field_simp [hσ]
  linarith

theorem gpZeroPostVar_scaledKernel {σSq : ℝ} (hσ : σSq ≠ 0)
    (k : Ω → Ω → ℝ) (xs : ι → Ω) (x : Ω) :
    gpZeroPostVar (scaledKernel σSq k) xs x = σSq * gpZeroPostVar k xs x :=
  gpZeroPostCov_scaledKernel hσ k xs x x

end FiniteObservations

/-- Reindexing invariance of `gpZeroPostMean` along any bijection of finite observation types. -/
lemma gpZeroPostMean_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (k : Ω → Ω → ℝ) (xs : ι₂ → Ω) (f : Ω → ℝ) (x : Ω) :
    gpZeroPostMean k (xs ∘ e) f x = gpZeroPostMean k xs f x := by
  rw [gpZeroPostMean_def, gpZeroPostMean_def]
  have hG : gramMatrix k (xs ∘ e) = (gramMatrix k xs).reindex e.symm e.symm := rfl
  rw [hG, matrix_reindex_inv]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, dotProduct,
    Matrix.mulVec, crossCovVec_apply, Function.comp_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [← e.sum_comp]

/-- Reindexing invariance of `gpZeroPostVar` along any bijection of finite observation types. -/
lemma gpZeroPostVar_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (k : Ω → Ω → ℝ) (xs : ι₂ → Ω) (x : Ω) :
    gpZeroPostVar k (xs ∘ e) x = gpZeroPostVar k xs x := by
  rw [gpZeroPostVar_def, gpZeroPostVar_def]
  congr 1
  have hG : gramMatrix k (xs ∘ e) = (gramMatrix k xs).reindex e.symm e.symm := rfl
  rw [hG, matrix_reindex_inv]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, dotProduct,
    Matrix.mulVec, crossCovVec_apply, Function.comp_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [← e.sum_comp]

section SubsetNorm

variable [DecidableEq ι]

/-- RKHS / Mahalanobis norm squared $\nu(\mathbf{x}_S) = f(\mathbf{x}_S)^\top
k(\mathbf{x}_S, \mathbf{x}_S)^{-1} f(\mathbf{x}_S)$ over a finite observation subset `S`. -/
noncomputable def rkhsNormSqOn (k : Ω → Ω → ℝ) (xs : ι → Ω) (f : Ω → ℝ) (S : Finset ι) : ℝ :=
  (fun i : S ↦ f (xs i.1)) ⬝ᵥ
    ((gramMatrix k (fun i : S ↦ xs i.1))⁻¹ *ᵥ fun i : S ↦ f (xs i.1))

lemma rkhsNormSqOn_def (k : Ω → Ω → ℝ) (xs : ι → Ω) (f : Ω → ℝ) (S : Finset ι) :
    rkhsNormSqOn k xs f S =
      (fun i : S ↦ f (xs i.1)) ⬝ᵥ
        ((gramMatrix k (fun i : S ↦ xs i.1))⁻¹ *ᵥ fun i : S ↦ f (xs i.1)) := by rfl

@[simp]
lemma rkhsNormSqOn_empty (k : Ω → Ω → ℝ) (xs : ι → Ω) (f : Ω → ℝ) :
    rkhsNormSqOn k xs f ∅ = 0 := by
  simp [rkhsNormSqOn, dotProduct]

/-- **One-step Schur-complement variance positivity and RKHS norm recursion**:
when the Gram matrix on `insert a S` (`a ∉ S`)
is positive definite, the conditional variance $k_S(x_a)$ is strictly positive and
$\nu(S \cup \{a\}) - \nu(S) = [f(x_a) - m_S(x_a)]^2 / k_S(x_a)$. -/
theorem rkhsNormSqOn_insert_sub {k : Ω → Ω → ℝ} {xs : ι → Ω} {S : Finset ι} {a : ι}
    (ha : a ∉ S)
    (hPD : (gramMatrix k (fun i : (insert a S : Finset ι) ↦ xs i.1)).PosDef)
    (f : Ω → ℝ) :
    0 < gpZeroPostVar k (fun i : S ↦ xs i.1) (xs a) ∧
      rkhsNormSqOn k xs f (insert a S) - rkhsNormSqOn k xs f S =
        (f (xs a) - gpZeroPostMean k (fun i : S ↦ xs i.1) f (xs a)) ^ 2 /
          gpZeroPostVar k (fun i : S ↦ xs i.1) (xs a) := by
  let T : Finset ι := insert a S
  let KS : Matrix S S ℝ := gramMatrix k (fun i : S ↦ xs i.1)
  let KT : Matrix T T ℝ := gramMatrix k (fun i : T ↦ xs i.1)
  have embInj : Function.Injective (fun i : S ↦ (⟨i.1, Finset.mem_insert_of_mem i.2⟩ : T)) :=
    fun i j hij ↦ Subtype.ext (Subtype.mk.inj hij)
  have hKS_eq : KS = KT.submatrix (fun i : S ↦ ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
      (fun i : S ↦ ⟨i.1, Finset.mem_insert_of_mem i.2⟩) := rfl
  have hKS : KS.PosDef := hKS_eq ▸ hPD.submatrix embInj
  have hKS_symm : KS.IsSymm := by simpa [Matrix.IsSymm] using hKS.1
  have hKT_symm : KT.IsSymm := by simpa [Matrix.IsSymm] using hPD.1
  have hKS_inv_symm : KS⁻¹.IsSymm := hKS_symm.inv
  have hKS_mul_inv : KS * KS⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hKS.det_pos.ne')
  let kSa : S → ℝ := crossCovVec k (fun i : S ↦ xs i.1) (xs a)
  let u : S → ℝ := KS⁻¹ *ᵥ kSa
  have hKSu : KS *ᵥ u = kSa := by
    rw [Matrix.mulVec_mulVec, hKS_mul_inv, Matrix.one_mulVec]
  let aT : T := ⟨a, Finset.mem_insert_self a S⟩
  let w : T → ℝ := fun j ↦
    if hj : j.1 = a then 1 else -u ⟨j.1, Finset.mem_of_mem_insert_of_ne j.2 hj⟩
  have hw_a : w aT = 1 := by simp [w, aT]
  have hw_ne : w ≠ 0 := fun h0 ↦ one_ne_zero (hw_a.symm.trans (congr_fun h0 aT))
  have sum_T (g : T → ℝ) : ∑ j : T, g j = g aT +
      ∑ i : S, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := by
    have h1 : (Finset.univ : Finset T) =
        insert aT (S.attach.map ⟨fun i ↦ ⟨i.1, Finset.mem_insert_of_mem i.2⟩, embInj⟩) := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Finset.mem_attach,
        Function.Embedding.coeFn_mk, Subtype.mk.injEq, true_and, true_iff, aT]
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨j, hjS⟩, rfl⟩
    have hnot : aT ∉ S.attach.map ⟨fun i ↦ ⟨i.1, Finset.mem_insert_of_mem i.2⟩, embInj⟩ := by
      simp [aT, ha]
    rw [h1, Finset.sum_insert hnot, Finset.sum_map]
    rfl
  have hKTw_S (i : S) : (KT *ᵥ w) ⟨i.1, Finset.mem_insert_of_mem i.2⟩ = 0 := by
    rw [Matrix.mulVec, dotProduct, sum_T]
    simp only [KT, aT, gramMatrix_apply, hw_a, mul_one]
    have hsum : ∑ j : S, k (xs i.1) (xs j.1) * w ⟨j.1, Finset.mem_insert_of_mem j.2⟩ =
        -(KS *ᵥ u) i := by
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjne : j.1 ≠ a := fun h ↦ ha (h ▸ j.2)
      simp [w, hjne, KS, gramMatrix_apply]
    rw [hsum, hKSu]
    have hsymm_ia : k (xs i.1) (xs a) = k (xs a) (xs i.1) := by
      have h := Matrix.IsSymm.apply hKT_symm aT ⟨i.1, Finset.mem_insert_of_mem i.2⟩
      simpa [KT, aT, gramMatrix_apply] using h
    simp [kSa, crossCovVec_apply, hsymm_ia]
  have hKTw_a : (KT *ᵥ w) aT = gpZeroPostVar k (fun i : S ↦ xs i.1) (xs a) := by
    rw [Matrix.mulVec, dotProduct, sum_T, gpZeroPostVar_def]
    simp only [KT, aT, gramMatrix_apply, hw_a, mul_one]
    have hsum : ∑ j : S, k (xs a) (xs j.1) * w ⟨j.1, Finset.mem_insert_of_mem j.2⟩ =
        -(kSa ⬝ᵥ u) := by
      rw [dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjne : j.1 ≠ a := fun h ↦ ha (h ▸ j.2)
      simp [w, hjne, kSa, crossCovVec_apply]
    linarith
  have hv_pos : 0 < gpZeroPostVar k (fun i : S ↦ xs i.1) (xs a) := by
    have hpos : 0 < star w ⬝ᵥ (KT *ᵥ w) := hPD.dotProduct_mulVec_pos hw_ne
    simp only [star_trivial] at hpos
    rw [dotProduct, sum_T] at hpos
    simp only [hw_a, hKTw_a, one_mul, hKTw_S, mul_zero, Finset.sum_const_zero, add_zero] at hpos
    exact hpos
  refine ⟨hv_pos, ?_⟩
  let yS : S → ℝ := fun i ↦ f (xs i.1)
  let yT : T → ℝ := fun j ↦ f (xs j.1)
  let vS : S → ℝ := KS⁻¹ *ᵥ yS
  have hKSv : KS *ᵥ vS = yS := by
    rw [Matrix.mulVec_mulVec, hKS_mul_inv, Matrix.one_mulVec]
  let z₀ : T → ℝ := fun j ↦
    if hj : j.1 = a then 0 else vS ⟨j.1, Finset.mem_of_mem_insert_of_ne j.2 hj⟩
  have hz_a : z₀ aT = 0 := by simp [z₀, aT]
  have hKTz_S (i : S) : (KT *ᵥ z₀) ⟨i.1, Finset.mem_insert_of_mem i.2⟩ = yS i := by
    rw [Matrix.mulVec, dotProduct, sum_T, hz_a, mul_zero, zero_add, ← hKSv, Matrix.mulVec,
      dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjne : j.1 ≠ a := fun h ↦ ha (h ▸ j.2)
    simp [z₀, hjne, KT, KS, gramMatrix_apply]
  have hKTz_a : (KT *ᵥ z₀) aT = gpZeroPostMean k (fun i : S ↦ xs i.1) f (xs a) := by
    rw [Matrix.mulVec, dotProduct, sum_T, gpZeroPostMean_def, hz_a, mul_zero, zero_add, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjne : j.1 ≠ a := fun h ↦ ha (h ▸ j.2)
    simp only [KT, aT, gramMatrix_apply, z₀, hjne, ↓reduceDIte, crossCovVec_apply]
    rfl
  let mSa := gpZeroPostMean k (fun i : S ↦ xs i.1) f (xs a)
  let vSa := gpZeroPostVar k (fun i : S ↦ xs i.1) (xs a)
  let c : ℝ := (f (xs a) - mSa) / vSa
  have hsol : KT *ᵥ (z₀ + c • w) = yT := by
    ext ⟨j, hj⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hja : j = a
    · subst hja
      change (KT *ᵥ z₀) aT + c * (KT *ᵥ w) aT = f (xs j)
      rw [hKTz_a, hKTw_a]
      dsimp [c, mSa, vSa]
      field_simp [hv_pos.ne']
      ring
    · have hjS : j ∈ S := Finset.mem_of_mem_insert_of_ne hj hja
      change (KT *ᵥ z₀) ⟨j, Finset.mem_insert_of_mem hjS⟩ +
        c * (KT *ᵥ w) ⟨j, Finset.mem_insert_of_mem hjS⟩ = f (xs j)
      rw [hKTz_S ⟨j, hjS⟩, hKTw_S ⟨j, hjS⟩, mul_zero, add_zero]
  have hinv_yT : KT⁻¹ *ᵥ yT = z₀ + c • w := by
    rw [← hsol, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPD.det_pos.ne'), Matrix.one_mulVec]
  have hdot_z₀ : yT ⬝ᵥ z₀ = rkhsNormSqOn k xs f S := by
    rw [dotProduct, sum_T, rkhsNormSqOn, hz_a, mul_zero, zero_add, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjne : j.1 ≠ a := fun h ↦ ha (h ▸ j.2)
    simp only [yT, z₀, hjne, ↓reduceDIte]
    rfl
  have hdot_w : yT ⬝ᵥ w = f (xs a) - mSa := by
    rw [dotProduct, sum_T]
    simp only [yT, aT, hw_a, mul_one]
    have hsum : ∑ j : S, f (xs j.1) * w ⟨j.1, Finset.mem_insert_of_mem j.2⟩ = -mSa := by
      have hmSa_symm : mSa = yS ⬝ᵥ u := by
        dsimp [mSa, u, yS, kSa]
        rw [gpZeroPostMean_def]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hsym := Matrix.IsSymm.apply hKS_inv_symm j i
        change KS⁻¹ i j = KS⁻¹ j i at hsym
        rw [hsym]
        dsimp [KS, Function.comp_apply]
        ring
      rw [hmSa_symm, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjne : j.1 ≠ a := fun h ↦ ha (h ▸ j.2)
      simp [w, hjne, yS]
    linarith
  change yT ⬝ᵥ (KT⁻¹ *ᵥ yT) - rkhsNormSqOn k xs f S = (f (xs a) - mSa) ^ 2 / vSa
  rw [hinv_yT, dotProduct_add, dotProduct_smul, smul_eq_mul, hdot_z₀, hdot_w]
  dsimp [c]
  ring

end SubsetNorm

/-! ### 2. ML, LOO-CV, and ICV loss functions and scale parameter estimators -/

section Estimators

variable [Fintype ι] [DecidableEq ι]

/-- ML objective $\mathcal{L}_{\mathrm{ML}}(k_\theta) = f(\mathbf{x})^\top
k_\theta(\mathbf{x}, \mathbf{x})^{-1} f(\mathbf{x}) +
\log \det k_\theta(\mathbf{x}, \mathbf{x})$. -/
noncomputable def mlLoss (k : Ω → Ω → ℝ) (xs : ι → Ω) (f : Ω → ℝ) : ℝ :=
  (f ∘ xs) ⬝ᵥ ((gramMatrix k xs)⁻¹ *ᵥ (f ∘ xs)) + Real.log (gramMatrix k xs).det

/-- Leave-one-out posterior mean $m_{\setminus n}(x)$ excluding observation `n`. -/
noncomputable def looPostMean (k : Ω → Ω → ℝ) (xs : ι → Ω) (f : Ω → ℝ) (n : ι) (x : Ω) : ℝ :=
  gpZeroPostMean k (fun i : {i : ι // i ≠ n} ↦ xs i.1) f x

lemma looPostMean_def (k : Ω → Ω → ℝ) (xs : ι → Ω) (f : Ω → ℝ) (n : ι) (x : Ω) :
    looPostMean k xs f n x = gpZeroPostMean k (fun i : {i : ι // i ≠ n} ↦ xs i.1) f x := by rfl

/-- Leave-one-out posterior variance $k_{\setminus n}(x)$ excluding observation `n`. -/
noncomputable def looPostVar (k : Ω → Ω → ℝ) (xs : ι → Ω) (n : ι) (x : Ω) : ℝ :=
  gpZeroPostVar k (fun i : {i : ι // i ≠ n} ↦ xs i.1) x

lemma looPostVar_def (k : Ω → Ω → ℝ) (xs : ι → Ω) (n : ι) (x : Ω) :
    looPostVar k xs n x = gpZeroPostVar k (fun i : {i : ι // i ≠ n} ↦ xs i.1) x := by rfl

/-- LOO-CV objective $\mathcal{L}_{\mathrm{CV}}(k_\theta) = \sum_n \big([f(x_n) -
m_{\theta, \setminus n}(x_n)]^2 / k_{\theta, \setminus n}(x_n) +
\log k_{\theta, \setminus n}(x_n)\big)$. -/
noncomputable def looCVLoss (k : Ω → Ω → ℝ) (xs : ι → Ω) (f : Ω → ℝ) : ℝ :=
  ∑ n : ι, ((f (xs n) - looPostMean k xs f n (xs n)) ^ 2 / looPostVar k xs n (xs n) +
    Real.log (looPostVar k xs n (xs n)))

/-- Closed-form ML scale parameter estimator $\hat{\sigma}_{\mathrm{ML}}^2 =
f(\mathbf{x})^\top k(\mathbf{x}, \mathbf{x})^{-1} f(\mathbf{x}) / N$. -/
noncomputable def sigmaSqMLGeneral (k : Ω → Ω → ℝ) (xs : ι → Ω) (f : Ω → ℝ) : ℝ :=
  ((f ∘ xs) ⬝ᵥ ((gramMatrix k xs)⁻¹ *ᵥ (f ∘ xs))) / (Fintype.card ι : ℝ)

lemma sigmaSqMLGeneral_def (k : Ω → Ω → ℝ) (xs : ι → Ω) (f : Ω → ℝ) :
    sigmaSqMLGeneral k xs f =
      ((f ∘ xs) ⬝ᵥ ((gramMatrix k xs)⁻¹ *ᵥ (f ∘ xs))) / (Fintype.card ι : ℝ) := by rfl

/-- Closed-form LOO-CV scale parameter estimator $\hat{\sigma}_{\mathrm{CV}}^2 =
\frac{1}{N} \sum_n [f(x_n) - m_{\setminus n}(x_n)]^2 / k_{\setminus n}(x_n)$. -/
noncomputable def sigmaSqCVGeneral (k : Ω → Ω → ℝ) (xs : ι → Ω) (f : Ω → ℝ) : ℝ :=
  (∑ n : ι, (f (xs n) - looPostMean k xs f n (xs n)) ^ 2 / looPostVar k xs n (xs n)) /
    (Fintype.card ι : ℝ)

lemma sigmaSqCVGeneral_def (k : Ω → Ω → ℝ) (xs : ι → Ω) (f : Ω → ℝ) :
    sigmaSqCVGeneral k xs f =
      (∑ n : ι, (f (xs n) - looPostMean k xs f n (xs n)) ^ 2 / looPostVar k xs n (xs n)) /
        (Fintype.card ι : ℝ) := by rfl

private lemma unique_min_inv_add_mul_log {A c : ℝ} {N : ℕ} (hA : 0 < A) (hN : 0 < N) :
    ∀ s ∈ Ioi (0 : ℝ),
      (A / (A / (N : ℝ)) + (N : ℝ) * Real.log (A / (N : ℝ)) + c ≤
        A / s + (N : ℝ) * Real.log s + c) ∧
      (A / s + (N : ℝ) * Real.log s + c =
        A / (A / (N : ℝ)) + (N : ℝ) * Real.log (A / (N : ℝ)) + c ↔ s = A / (N : ℝ)) := by
  intro s (hs : 0 < s)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set s₀ : ℝ := A / (N : ℝ)
  have hs₀ : 0 < s₀ := div_pos hA hNR
  have hr : 0 < s₀ / s := div_pos hs₀ hs
  have hlog : Real.log (s₀ / s) ≤ s₀ / s - 1 := Real.log_le_sub_one_of_pos hr
  have hAs₀ : A / s₀ = (N : ℝ) := by dsimp [s₀]; field_simp [hA.ne', hNR.ne']
  have hAs : A / s = (N : ℝ) * (s₀ / s) := by
    dsimp [s₀]; field_simp [hs.ne', hNR.ne']
  have hlog_div : Real.log (s₀ / s) = Real.log s₀ - Real.log s := Real.log_div hs₀.ne' hs.ne'
  constructor
  · rw [hAs₀, hAs]
    have hmul := mul_le_mul_of_nonneg_left hlog hNR.le
    rw [hlog_div] at hmul
    linarith
  · constructor
    · intro heq
      have hmul_eq : (N : ℝ) * (s₀ / s - 1 - Real.log (s₀ / s)) = 0 := by
        rw [hAs₀, hAs] at heq
        rw [hlog_div]
        linarith
      have hdiff_eq : s₀ / s - 1 - Real.log (s₀ / s) = 0 :=
        (mul_eq_zero.mp hmul_eq).resolve_left hNR.ne'
      have hr1 : s₀ / s = 1 := by
        by_contra hne1
        have hlt := Real.log_lt_sub_one_of_pos hr hne1
        linarith
      exact ((div_eq_one_iff_eq hs.ne').mp hr1).symm
    · rintro rfl; rfl

/-- **Optimality of $\hat{\sigma}_{\mathrm{ML}}^2$**: for positive-definite `gramMatrix k xs`
and nonzero observation vector,
`sigmaSqMLGeneral k xs f` is the unique global minimizer of
`σSq ↦ mlLoss (scaledKernel σSq k) xs f` over `σSq ∈ (0, ∞)`. -/
theorem isMinOn_mlLoss_sigmaSqMLGeneral [Nonempty ι] {k : Ω → Ω → ℝ} {xs : ι → Ω}
    (hPD : (gramMatrix k xs).PosDef) {f : Ω → ℝ} (hf : (fun i ↦ f (xs i)) ≠ 0) :
    0 < sigmaSqMLGeneral k xs f ∧
      (∀ s ∈ Ioi (0 : ℝ),
        mlLoss (scaledKernel (sigmaSqMLGeneral k xs f) k) xs f ≤
          mlLoss (scaledKernel s k) xs f) ∧
      (∀ s ∈ Ioi (0 : ℝ),
        mlLoss (scaledKernel s k) xs f =
          mlLoss (scaledKernel (sigmaSqMLGeneral k xs f) k) xs f ↔
          s = sigmaSqMLGeneral k xs f) := by
  have hN : 0 < Fintype.card ι := Fintype.card_pos
  have hNR : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hN
  set A : ℝ := (f ∘ xs) ⬝ᵥ ((gramMatrix k xs)⁻¹ *ᵥ (f ∘ xs))
  have hA : 0 < A := by
    have hpos := hPD.inv.dotProduct_mulVec_pos hf
    simpa [A, Function.comp_def] using hpos
  have hs₀ : 0 < sigmaSqMLGeneral k xs f := div_pos hA hNR
  have hdet_pos : 0 < (gramMatrix k xs).det := hPD.det_pos
  have hloss (s : ℝ) (hs : 0 < s) :
      mlLoss (scaledKernel s k) xs f =
        A / s + (Fintype.card ι : ℝ) * Real.log s + Real.log (gramMatrix k xs).det := by
    rw [mlLoss, gramMatrix_scaledKernel, matrix_smul_inv hs.ne',
      Matrix.det_smul, Real.log_mul (pow_pos hs _).ne' hdet_pos.ne', Real.log_pow]
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, A, div_eq_inv_mul]
    ring
  refine ⟨hs₀, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hloss _ hs₀, hloss s hs]
    exact (unique_min_inv_add_mul_log hA hN s hs).1
  · rw [hloss _ hs₀, hloss s hs]
    exact (unique_min_inv_add_mul_log hA hN s hs).2

/-- **Optimality of $\hat{\sigma}_{\mathrm{CV}}^2$**: when `gramMatrix k xs` is positive definite
and at least one leave-one-out
residual is nonzero, `sigmaSqCVGeneral k xs f` is the unique global minimizer of
`σSq ↦ looCVLoss (scaledKernel σSq k) xs f` over `σSq ∈ (0, ∞)`. -/
theorem isMinOn_looCVLoss_sigmaSqCVGeneral [Nonempty ι] {k : Ω → Ω → ℝ} {xs : ι → Ω}
    (hPD : (gramMatrix k xs).PosDef) {f : Ω → ℝ}
    (hf : ∃ n : ι, f (xs n) ≠ looPostMean k xs f n (xs n)) :
    0 < sigmaSqCVGeneral k xs f ∧
      (∀ s ∈ Ioi (0 : ℝ),
        looCVLoss (scaledKernel (sigmaSqCVGeneral k xs f) k) xs f ≤
          looCVLoss (scaledKernel s k) xs f) ∧
      (∀ s ∈ Ioi (0 : ℝ),
        looCVLoss (scaledKernel s k) xs f =
          looCVLoss (scaledKernel (sigmaSqCVGeneral k xs f) k) xs f ↔
          s = sigmaSqCVGeneral k xs f) := by
  have hN : 0 < Fintype.card ι := Fintype.card_pos
  have hNR : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hN
  have hvar_pos (n : ι) : 0 < looPostVar k xs n (xs n) := by
    let S : Finset ι := Finset.univ.erase n
    have hn : n ∉ S := Finset.notMem_erase n Finset.univ
    have hPD_T : (gramMatrix k (fun i : (insert n S : Finset ι) ↦ xs i.1)).PosDef :=
      hPD.submatrix Subtype.val_injective
    have hv := (rkhsNormSqOn_insert_sub hn hPD_T f).1
    let e : S ≃ {i : ι // i ≠ n} :=
      { toFun := fun i ↦ ⟨i.1, (Finset.mem_erase.mp i.2).1⟩
        invFun := fun i ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ i.1⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hEq : gpZeroPostVar k (fun i : S ↦ xs i.1) (xs n) = looPostVar k xs n (xs n) :=
      gpZeroPostVar_comp_equiv e k (fun i : {i : ι // i ≠ n} ↦ xs i.1) (xs n)
    rwa [← hEq]
  set A : ℝ := ∑ n : ι, (f (xs n) - looPostMean k xs f n (xs n)) ^ 2 / looPostVar k xs n (xs n)
  have hA : 0 < A := by
    obtain ⟨n₀, hn₀⟩ := hf
    refine Finset.sum_pos' (fun n _ ↦ div_nonneg (sq_nonneg _) (hvar_pos n).le)
      ⟨n₀, Finset.mem_univ n₀, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn₀)) (hvar_pos n₀)⟩
  have hs₀ : 0 < sigmaSqCVGeneral k xs f := div_pos hA hNR
  set c : ℝ := ∑ n : ι, Real.log (looPostVar k xs n (xs n))
  have hloss (s : ℝ) (hs : 0 < s) :
      looCVLoss (scaledKernel s k) xs f = A / s + (Fintype.card ι : ℝ) * Real.log s + c := by
    have hmean_s (n : ι) : looPostMean (scaledKernel s k) xs f n (xs n) =
        looPostMean k xs f n (xs n) :=
      gpZeroPostMean_scaledKernel hs.ne' k _ f (xs n)
    have hvar_s (n : ι) : looPostVar (scaledKernel s k) xs n (xs n) =
        s * looPostVar k xs n (xs n) :=
      gpZeroPostVar_scaledKernel hs.ne' k _ (xs n)
    rw [looCVLoss]
    have hterm (n : ι) :
        (f (xs n) - looPostMean (scaledKernel s k) xs f n (xs n)) ^ 2 /
            looPostVar (scaledKernel s k) xs n (xs n) +
          Real.log (looPostVar (scaledKernel s k) xs n (xs n)) =
        ((f (xs n) - looPostMean k xs f n (xs n)) ^ 2 / looPostVar k xs n (xs n)) / s +
          Real.log s + Real.log (looPostVar k xs n (xs n)) := by
      rw [hmean_s n, hvar_s n, Real.log_mul hs.ne' (hvar_pos n).ne', div_mul_eq_div_div_swap]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rfl
  refine ⟨hs₀, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hloss _ hs₀, hloss s hs]
    exact (unique_min_inv_add_mul_log hA hN s hs).1
  · rw [hloss _ hs₀, hloss s hs]
    exact (unique_min_inv_add_mul_log hA hN s hs).2

end Estimators

/-- Sequential ML expression $\frac{1}{N} \sum_{n=0}^{N-1}
[f(x_n) - m_{n-1}(x_n)]^2 / k_{n-1}(x_n)$. -/
noncomputable def sigmaSqMLSequential {N : ℕ} (k : Ω → Ω → ℝ) (xs : Fin N → Ω) (f : Ω → ℝ) : ℝ :=
  (∑ n : Fin N,
    (f (xs n) - gpZeroPostMean k (fun i : {i : Fin N // i < n} ↦ xs i.1) f (xs n)) ^ 2 /
      gpZeroPostVar k (fun i : {i : Fin N // i < n} ↦ xs i.1) (xs n)) / (N : ℝ)

lemma sigmaSqMLSequential_def {N : ℕ} (k : Ω → Ω → ℝ) (xs : Fin N → Ω) (f : Ω → ℝ) :
    sigmaSqMLSequential k xs f =
      (∑ n : Fin N,
        (f (xs n) - gpZeroPostMean k (fun i : {i : Fin N // i < n} ↦ xs i.1) f (xs n)) ^ 2 /
          gpZeroPostVar k (fun i : {i : Fin N // i < n} ↦ xs i.1) (xs n)) / (N : ℝ) := by rfl

/-- **Sequential decomposition of the ML scale estimator**:
for any positive-definite Gram matrix on `xs : Fin N → Ω`, the matrix quadratic form
`sigmaSqMLGeneral k xs f` equals the sequential one-step prediction sum
`sigmaSqMLSequential k xs f`. -/
theorem sigmaSqMLGeneral_eq_sigmaSqMLSequential {N : ℕ} {k : Ω → Ω → ℝ} {xs : Fin N → Ω}
    (hPD : (gramMatrix k xs).PosDef) (f : Ω → ℝ) :
    sigmaSqMLGeneral k xs f = sigmaSqMLSequential k xs f := by
  let pref (m : ℕ) : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ i.1 < m)
  have hstep (n : Fin N) :
      (f (xs n) - gpZeroPostMean k (fun i : {i : Fin N // i < n} ↦ xs i.1) f (xs n)) ^ 2 /
          gpZeroPostVar k (fun i : {i : Fin N // i < n} ↦ xs i.1) (xs n) =
        rkhsNormSqOn k xs f (pref (n.1 + 1)) - rkhsNormSqOn k xs f (pref n.1) := by
    have ha : n ∉ pref n.1 := by simp [pref]
    have hins : insert n (pref n.1) = pref (n.1 + 1) := by
      ext j
      simp only [Finset.mem_insert, pref, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff]
      omega
    let S' : Finset (Fin N) := insert n (pref n.1)
    have hPD_sub : (gramMatrix k (fun i : S' ↦ xs i.1)).PosDef :=
      hPD.submatrix Subtype.val_injective
    have hrec := (rkhsNormSqOn_insert_sub ha hPD_sub f).2
    rw [← hins, hrec]
    let e : pref n.1 ≃ {i : Fin N // i < n} :=
      { toFun := fun i ↦ ⟨i.1, (Finset.mem_filter.mp i.2).2⟩
        invFun := fun i ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← gpZeroPostMean_comp_equiv e k (fun i : {i : Fin N // i < n} ↦ xs i.1) f (xs n),
      ← gpZeroPostVar_comp_equiv e k (fun i : {i : Fin N // i < n} ↦ xs i.1) (xs n)]
    rfl
  have htel : ∑ n : Fin N,
      (f (xs n) - gpZeroPostMean k (fun i : {i : Fin N // i < n} ↦ xs i.1) f (xs n)) ^ 2 /
        gpZeroPostVar k (fun i : {i : Fin N // i < n} ↦ xs i.1) (xs n) =
      rkhsNormSqOn k xs f (pref N) - rkhsNormSqOn k xs f (pref 0) := by
    simp_rw [hstep]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ rkhsNormSqOn k xs f (pref (m + 1)) -
      rkhsNormSqOn k xs f (pref m)),
      Finset.sum_range_sub (fun m ↦ rkhsNormSqOn k xs f (pref m)) N]
  rw [sigmaSqMLSequential, htel]
  have h0 : pref 0 = ∅ := by ext i; simp [pref]
  have hN_univ : pref N = Finset.univ := by ext i; simp [pref]
  rw [h0, rkhsNormSqOn_empty, sub_zero, hN_univ, sigmaSqMLGeneral, Fintype.card_fin]
  congr 1
  let eUniv : (Finset.univ : Finset (Fin N)) ≃ Fin N :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [rkhsNormSqOn]
  have hG : gramMatrix k xs =
      (gramMatrix k (fun i : (Finset.univ : Finset (Fin N)) ↦ xs i.1)).reindex eUniv eUniv := rfl
  rw [hG, matrix_reindex_inv]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, dotProduct, Matrix.mulVec,
    Function.comp_apply]
  rw [← eUniv.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [← eUniv.sum_comp]
  rfl

/-- General interior cross-validation (ICV) scale parameter estimator
$\hat{\sigma}_{\mathrm{ICV}}^2 = \frac{1}{N} \sum_{n=2}^{N-1}
[f(x_n) - m_{\setminus n}(x_n)]^2 / k_{\setminus n}(x_n)$ (indexed in
0-based `Fin N` by interior indices `0 < n.1 ∧ n.1 + 1 < N`). -/
noncomputable def sigmaSqICVGeneral {N : ℕ} (k : Ω → Ω → ℝ) (xs : Fin N → Ω) (f : Ω → ℝ) : ℝ :=
  (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ 0 < n.1 ∧ n.1 + 1 < N),
    (f (xs n) - looPostMean k xs f n (xs n)) ^ 2 / looPostVar k xs n (xs n)) / (N : ℝ)

lemma sigmaSqICVGeneral_def {N : ℕ} (k : Ω → Ω → ℝ) (xs : Fin N → Ω) (f : Ω → ℝ) :
    sigmaSqICVGeneral k xs f =
      (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ 0 < n.1 ∧ n.1 + 1 < N),
        (f (xs n) - looPostMean k xs f n (xs n)) ^ 2 / looPostVar k xs n (xs n)) / (N : ℝ) := by rfl

end GPRegression

/-! ### 3. Brownian motion kernel, interval partitions, and quasi-uniformity -/

section Partitions

/-- Unscaled Brownian motion covariance kernel $k(x, x') = \min(x, x')$. -/
def bmKernel (x x' : ℝ) : ℝ :=
  min x x'

lemma bmKernel_def : bmKernel = min := by rfl

@[simp]
lemma bmKernel_apply (x x' : ℝ) : bmKernel x x' = min x x' := by rfl

lemma bmKernel_symm (x x' : ℝ) : bmKernel x x' = bmKernel x' x := min_comm x x'

lemma bmKernel_self (x : ℝ) : bmKernel x x = x := min_self x

/-- Specialization of $\hat{\sigma}_{\mathrm{ML}}^2$ to the Brownian motion kernel. -/
noncomputable def sigmaSqML {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → ℝ) : ℝ :=
  sigmaSqMLGeneral bmKernel xs f

lemma sigmaSqML_def {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → ℝ) :
    sigmaSqML xs f = sigmaSqMLGeneral bmKernel xs f := by rfl

/-- Specialization of $\hat{\sigma}_{\mathrm{CV}}^2$ to the Brownian motion kernel. -/
noncomputable def sigmaSqCV {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → ℝ) : ℝ :=
  sigmaSqCVGeneral bmKernel xs f

lemma sigmaSqCV_def {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → ℝ) :
    sigmaSqCV xs f = sigmaSqCVGeneral bmKernel xs f := by rfl

/-- Specialization of $\hat{\sigma}_{\mathrm{ICV}}^2$ to the Brownian motion kernel. -/
noncomputable def sigmaSqICV {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → ℝ) : ℝ :=
  sigmaSqICVGeneral bmKernel xs f

lemma sigmaSqICV_def {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → ℝ) :
    sigmaSqICV xs f = sigmaSqICVGeneral bmKernel xs f := by rfl

/-- An ordered partition $0 = x_{N, 0} < x_{N, 1} < \dots < x_{N, N} = T$ of `[0, T]` into `N`
subintervals. -/
def IsIntervalPartition (T : ℝ) (N : ℕ) (P : Fin (N + 1) → ℝ) : Prop :=
  StrictMono P ∧ P 0 = 0 ∧ P (Fin.last N) = T

@[simp]
lemma isIntervalPartition_iff {T : ℝ} {N : ℕ} {P : Fin (N + 1) → ℝ} :
    IsIntervalPartition T N P ↔ StrictMono P ∧ P 0 = 0 ∧ P (Fin.last N) = T := by rfl

/-- Observation points $(x_{N, 1}, \dots, x_{N, N})$ extracted from `P : Fin (N + 1) → ℝ`. -/
def obsPts {N : ℕ} (P : Fin (N + 1) → ℝ) : Fin N → ℝ :=
  fun i ↦ P i.succ

@[simp]
lemma obsPts_apply {N : ℕ} (P : Fin (N + 1) → ℝ) (i : Fin N) :
    obsPts P i = P i.succ := by rfl

lemma strictMono_obsPts {T : ℝ} {N : ℕ} {P : Fin (N + 1) → ℝ} (hP : IsIntervalPartition T N P) :
    StrictMono (obsPts P) :=
  fun _ _ hij ↦ hP.1 (Fin.succ_lt_succ_iff.mpr hij)

lemma obsPts_pos {T : ℝ} {N : ℕ} {P : Fin (N + 1) → ℝ} (hP : IsIntervalPartition T N P)
    (i : Fin N) : 0 < obsPts P i := by
  rw [obsPts_apply, ← hP.2.1]
  exact hP.1 (Fin.succ_pos i)

lemma mem_Icc_of_isIntervalPartition {T : ℝ} {N : ℕ} {P : Fin (N + 1) → ℝ}
    (hP : IsIntervalPartition T N P) (k : Fin (N + 1)) :
    P k ∈ Icc 0 T :=
  ⟨hP.2.1 ▸ hP.1.monotone (Fin.zero_le k), hP.2.2 ▸ hP.1.monotone (Fin.le_last k)⟩

/-- Subinterval length $\Delta x_{N, n} = x_{N, n+1} - x_{N, n}$ for `n : Fin N`. -/
def stepSize {N : ℕ} (P : Fin (N + 1) → ℝ) (n : Fin N) : ℝ :=
  P n.succ - P n.castSucc

@[simp]
lemma stepSize_apply {N : ℕ} (P : Fin (N + 1) → ℝ) (n : Fin N) :
    stepSize P n = P n.succ - P n.castSucc := by rfl

lemma stepSize_pos {T : ℝ} {N : ℕ} {P : Fin (N + 1) → ℝ} (hP : IsIntervalPartition T N P)
    (n : Fin N) : 0 < stepSize P n := by
  rw [stepSize_apply]
  exact sub_pos.mpr (hP.1 Fin.castSucc_lt_succ)

lemma sum_stepSize {T : ℝ} {N : ℕ} {P : Fin (N + 1) → ℝ} (hP : IsIntervalPartition T N P) :
    ∑ n : Fin N, stepSize P n = T := by
  let g (k : ℕ) : ℝ := if hk : k ≤ N then P ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  have hstep (n : Fin N) : stepSize P n = g (n.1 + 1) - g n.1 := by
    rw [stepSize_apply]
    simp only [g, Nat.succ_le_of_lt n.2, n.2.le, ↓reduceDIte]
    rfl
  simp_rw [hstep]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1) - g k), Finset.sum_range_sub g N]
  have hgN : g N = P (Fin.last N) := by simp [g, Fin.last]
  have hg0 : g 0 = P 0 := by simp [g]
  rw [hgN, hg0, hP.2.2, hP.2.1, sub_zero]

/-- Partition mesh size $\|\mathcal{P}_N\| = \max_{0 \le n < N} \Delta x_{N, n}$. -/
noncomputable def meshSize {N : ℕ} (P : Fin (N + 1) → ℝ) : ℝ :=
  sSup (Set.range (stepSize P))

/-- Shortest subinterval length $\min_{0 \le n < N} \Delta x_{N, n}$. -/
noncomputable def minStep {N : ℕ} (P : Fin (N + 1) → ℝ) : ℝ :=
  sInf (Set.range (stepSize P))

lemma stepSize_le_meshSize {N : ℕ} (P : Fin (N + 1) → ℝ) (n : Fin N) :
    stepSize P n ≤ meshSize P :=
  le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self n)

lemma minStep_le_stepSize {N : ℕ} (P : Fin (N + 1) → ℝ) (n : Fin N) :
    minStep P ≤ stepSize P n :=
  csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self n)

lemma meshSize_le_iff {N : ℕ} (hN : 1 ≤ N) {P : Fin (N + 1) → ℝ} {B : ℝ} :
    meshSize P ≤ B ↔ ∀ n : Fin N, stepSize P n ≤ B := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact (csSup_le_iff (Set.finite_range _).bddAbove (Set.range_nonempty _)).trans
    Set.forall_mem_range

lemma le_minStep_iff {N : ℕ} (hN : 1 ≤ N) {P : Fin (N + 1) → ℝ} {B : ℝ} :
    B ≤ minStep P ↔ ∀ n : Fin N, B ≤ stepSize P n := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact (le_csInf_iff (Set.finite_range _).bddBelow (Set.range_nonempty _)).trans
    Set.forall_mem_range

lemma minStep_pos {T : ℝ} {N : ℕ} (hN : 1 ≤ N) {P : Fin (N + 1) → ℝ}
    (hP : IsIntervalPartition T N P) : 0 < minStep P := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨n₀, _, hn₀⟩ := Finset.exists_min_image Finset.univ (stepSize P) hne
  have hle : stepSize P n₀ ≤ minStep P :=
    (le_minStep_iff hN).mpr fun n ↦ hn₀ n (Finset.mem_univ n)
  exact (stepSize_pos hP n₀).trans_le hle

lemma meshSize_pos {T : ℝ} {N : ℕ} (hN : 1 ≤ N) {P : Fin (N + 1) → ℝ}
    (hP : IsIntervalPartition T N P) : 0 < meshSize P :=
  (minStep_pos hN hP).trans_le
    ((minStep_le_stepSize P ⟨0, hN⟩).trans (stepSize_le_meshSize P ⟨0, hN⟩))

/-- Ratio $\max_n \Delta x_{N, n} / \min_n \Delta x_{N, n}$ of longest to shortest subinterval. -/
noncomputable def stepRatio {N : ℕ} (P : Fin (N + 1) → ℝ) : ℝ :=
  meshSize P / minStep P

lemma stepRatio_def {N : ℕ} (P : Fin (N + 1) → ℝ) :
    stepRatio P = meshSize P / minStep P := rfl

/-- A sequence of partitions $(\mathcal{P}_N)_{N \ge 1}$ is quasi-uniform with bound `C_qu` if
`1 ≤ C_qu` and `stepRatio (P N) ≤ C_qu` for every `N ≥ 1`. -/
def IsQuasiUniformWith (C_qu : ℝ) (P : (N : ℕ) → Fin (N + 1) → ℝ) : Prop :=
  1 ≤ C_qu ∧ ∀ N : ℕ, 1 ≤ N → stepRatio (P N) ≤ C_qu

@[simp]
lemma isQuasiUniformWith_iff {C_qu : ℝ} {P : (N : ℕ) → Fin (N + 1) → ℝ} :
    IsQuasiUniformWith C_qu P ↔ 1 ≤ C_qu ∧ ∀ N : ℕ, 1 ≤ N → stepRatio (P N) ≤ C_qu := by rfl

/-- Supremum quasi-uniformity constant $C_{\mathrm{qu}} = \sup_{N \ge 1}
(\max_n \Delta x_{N, n} / \min_n \Delta x_{N, n})$. -/
noncomputable def quasiUniformConst (P : (N : ℕ) → Fin (N + 1) → ℝ) : ℝ :=
  sSup (Set.range fun N : {N : ℕ // 1 ≤ N} ↦ stepRatio (P N.1))

/-- **Quasi-uniform sequence of partitions**: there exists a
finite constant $1 \le C_{\mathrm{qu}} < \infty$ equal to $\sup_{N \ge 1}
(\max_n \Delta x_{N, n} / \min_n \Delta x_{N, n})$. -/
def IsQuasiUniform (P : (N : ℕ) → Fin (N + 1) → ℝ) : Prop :=
  ∃ C_qu : ℝ, IsQuasiUniformWith C_qu P ∧ quasiUniformConst P = C_qu

theorem isQuasiUniform_iff_exists_isQuasiUniformWith {T : ℝ} {P : (N : ℕ) → Fin (N + 1) → ℝ}
    (hP : ∀ N ≥ 1, IsIntervalPartition T N (P N)) :
    IsQuasiUniform P ↔ ∃ C_qu : ℝ, IsQuasiUniformWith C_qu P := by
  refine ⟨fun ⟨C, hC, _⟩ ↦ ⟨C, hC⟩, fun ⟨C, hC⟩ ↦ ?_⟩
  have hbdd : BddAbove (Set.range fun N : {N : ℕ // 1 ≤ N} ↦ stepRatio (P N.1)) :=
    ⟨C, Set.forall_mem_range.mpr fun N ↦ hC.2 N.1 N.2⟩
  have h1 : 1 ≤ stepRatio (P 1) := by
    have hmin := minStep_pos le_rfl (hP 1 le_rfl)
    have hle := (minStep_le_stepSize (P 1) ⟨0, Nat.zero_lt_one⟩).trans
      (stepSize_le_meshSize (P 1) ⟨0, Nat.zero_lt_one⟩)
    exact (one_le_div hmin).mpr hle
  refine ⟨quasiUniformConst P, ⟨?_, fun N hN ↦ ?_⟩, rfl⟩
  · exact h1.trans (le_csSup hbdd ⟨⟨1, le_rfl⟩, rfl⟩)
  · exact le_csSup hbdd ⟨⟨N, hN⟩, rfl⟩

/-- **Quasi-uniform subinterval bounds**:
for any partition of `[0, T]` with `stepRatio ≤ C_qu`, every subinterval length is bounded
between `(T * N⁻¹) / C_qu` and `T * C_qu * N⁻¹`. -/
theorem stepSize_bounds_of_isQuasiUniformWith {T C_qu : ℝ} {P : (N : ℕ) → Fin (N + 1) → ℝ}
    (hP : ∀ N ≥ 1, IsIntervalPartition T N (P N)) (hqu : IsQuasiUniformWith C_qu P)
    {N : ℕ} (hN : 1 ≤ N) (n₀ : Fin N) :
    T * (N : ℝ)⁻¹ / C_qu ≤ minStep (P N) ∧
      minStep (P N) ≤ stepSize (P N) n₀ ∧
      stepSize (P N) n₀ ≤ meshSize (P N) ∧
      meshSize (P N) ≤ T * C_qu * (N : ℝ)⁻¹ := by
  have hPN := hP N hN
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hC_pos : 0 < C_qu := zero_lt_one.trans_le hqu.1
  have hmin_pos : 0 < minStep (P N) := minStep_pos hN hPN
  have hsum := sum_stepSize hPN
  have hmin_le_avg : minStep (P N) ≤ T * (N : ℝ)⁻¹ := by
    have hle : (N : ℝ) * minStep (P N) ≤ T := by
      rw [← hsum]
      calc (N : ℝ) * minStep (P N) = ∑ _ : Fin N, minStep (P N) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n : Fin N, stepSize (P N) n :=
            Finset.sum_le_sum fun n _ ↦ minStep_le_stepSize (P N) n
    rwa [le_mul_inv_iff₀ hNR, mul_comm]
  have havg_le_max : T * (N : ℝ)⁻¹ ≤ meshSize (P N) := by
    have hle : T ≤ (N : ℝ) * meshSize (P N) := by
      rw [← hsum]
      calc ∑ n : Fin N, stepSize (P N) n ≤ ∑ _ : Fin N, meshSize (P N) :=
            Finset.sum_le_sum fun n _ ↦ stepSize_le_meshSize (P N) n
        _ = (N : ℝ) * meshSize (P N) := by simp [Finset.sum_const, nsmul_eq_mul]
    rwa [mul_inv_le_iff₀ hNR, mul_comm]
  have hrat : meshSize (P N) ≤ C_qu * minStep (P N) :=
    (div_le_iff₀ hmin_pos).mp (hqu.2 N hN)
  refine ⟨?_, minStep_le_stepSize (P N) n₀, stepSize_le_meshSize (P N) n₀, ?_⟩
  · rw [div_le_iff₀ hC_pos]
    calc T * (N : ℝ)⁻¹ ≤ meshSize (P N) := havg_le_max
      _ ≤ C_qu * minStep (P N) := hrat
      _ = minStep (P N) * C_qu := mul_comm _ _
  · calc meshSize (P N) ≤ C_qu * minStep (P N) := hrat
      _ ≤ C_qu * (T * (N : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hmin_le_avg hC_pos.le
      _ = T * C_qu * (N : ℝ)⁻¹ := by ring

lemma meshSize_isBigO_of_isQuasiUniformWith {T C_qu : ℝ}
    {P : (N : ℕ) → Fin (N + 1) → ℝ}
    (hP : ∀ N ≥ 1, IsIntervalPartition T N (P N)) (hqu : IsQuasiUniformWith C_qu P) :
    (fun N ↦ meshSize (P N)) =O[atTop] (fun N : ℕ ↦ (N : ℝ)⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (|T| * C_qu) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hb := (stepSize_bounds_of_isQuasiUniformWith hP hqu hN ⟨0, hN⟩).2.2.2
  have hm_pos := (meshSize_pos hN (hP N hN)).le
  have hC_pos : 0 ≤ C_qu := zero_le_one.trans hqu.1
  rw [Real.norm_of_nonneg hm_pos, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self T) hC_pos) (inv_nonneg.mpr (Nat.cast_nonneg N)))

/-- Equally-spaced grid $x_{N, k} = k T / N$ on `[0, T]`. -/
noncomputable def equispacedPts (T : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  fun k ↦ (k.1 : ℝ) * T / (N : ℝ)

@[simp]
lemma equispacedPts_apply (T : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    equispacedPts T N k = (k.1 : ℝ) * T / (N : ℝ) := by rfl

theorem isIntervalPartition_equispacedPts {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) :
    IsIntervalPartition T N (equispacedPts T N) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨fun i j hij ↦ ?_, by simp, ?_⟩
  · rw [equispacedPts_apply, equispacedPts_apply]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hT) hNR
  · rw [equispacedPts_apply]
    simp [Fin.last, mul_div_cancel_left₀ _ hNR.ne']

lemma stepSize_equispacedPts (T : ℝ) {N : ℕ} (hN : 1 ≤ N) (n : Fin N) :
    stepSize (equispacedPts T N) n = T / (N : ℝ) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [stepSize_apply, equispacedPts_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
    Nat.cast_one]
  field_simp [hNR]
  ring

@[simp]
lemma meshSize_equispacedPts {T : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    meshSize (equispacedPts T N) = T / (N : ℝ) := by
  apply le_antisymm
  · rw [meshSize_le_iff hN]
    intro n; rw [stepSize_equispacedPts T hN n]
  · have := stepSize_le_meshSize (equispacedPts T N) ⟨0, hN⟩
    rwa [stepSize_equispacedPts T hN] at this

@[simp]
lemma minStep_equispacedPts {T : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    minStep (equispacedPts T N) = T / (N : ℝ) := by
  apply le_antisymm
  · have := minStep_le_stepSize (equispacedPts T N) ⟨0, hN⟩
    rwa [stepSize_equispacedPts T hN] at this
  · rw [le_minStep_iff hN]
    intro n; rw [stepSize_equispacedPts T hN n]

/-- Equally-spaced partitions satisfy quasi-uniformity with exact constant $C_{\mathrm{qu}} = 1$. -/
theorem isQuasiUniform_equispacedPts {T : ℝ} (hT : 0 < T) :
    IsQuasiUniformWith 1 (equispacedPts T) ∧ quasiUniformConst (equispacedPts T) = 1 := by
  have hrat (N : ℕ) (hN : 1 ≤ N) : stepRatio (equispacedPts T N) = 1 := by
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [stepRatio, meshSize_equispacedPts hN, minStep_equispacedPts hN,
      div_self (div_pos hT hNR).ne']
  refine ⟨⟨le_rfl, fun N hN ↦ (hrat N hN).le⟩, ?_⟩
  have hrng : (Set.range fun N : {N : ℕ // 1 ≤ N} ↦ stepRatio (equispacedPts T N.1)) = {1} := by
    ext y
    constructor
    · rintro ⟨N, rfl⟩; exact Set.mem_singleton_iff.mpr (hrat N.1 N.2)
    · rintro rfl; exact ⟨⟨1, le_rfl⟩, hrat 1 le_rfl⟩
  rw [quasiUniformConst, hrng, csSup_singleton]

end Partitions

end Papers.arxiv_2307_07466
