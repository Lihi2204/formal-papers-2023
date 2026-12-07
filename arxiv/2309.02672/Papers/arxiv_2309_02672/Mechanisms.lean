module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanshen Xiao, Jun Wan, Srinivas Devadas,
   "Geometry of Sensitivity: Twice Sampling and Hybrid Clipping in Differential Privacy with
   Optimal Gaussian Noise and Application to Deep Learning", arXiv:2309.02672 (v2),
   https://arxiv.org/abs/2309.02672v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02672.Preliminaries
public import Papers.arxiv_2309_02672.OptimalGaussianNoise
public import Papers.arxiv_2309_02672.HybridClippingNoise
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Divergence
import PaperLib.InformationTheory.Renyi.Hellinger
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Adaptive Composition and Multivariate Gaussian Covariance Bridge

This module formalizes two mechanism-level bridges of `arXiv:2309.02672v2` under standard Lean
axioms:

1. **Adaptive $T$-step RDP composition and conversion (Lemma 2.3)**: the sequential adaptive
   composition `adaptiveMech` of Markov kernels `(K t D)` over `t = 0, ..., T - 1`, its
   heterogeneous (`isRenyiDP_adaptiveMech_sum`) and homogeneous (`isRenyiDP_adaptiveMech`) Rényi
   differential privacy composition bounds, and its conversion to $(\tilde{\epsilon},
   \tilde{\delta})$-DP (`isApproxDP_adaptiveMech_of_eq`).
2. **Covariance matrix and spectral bridge for Section 4**: mapping an orthonormal basis $U$ and
   standard deviation vector $\bm{\sigma}$ to the covariance matrix
   `covMatrix U σ = B * diagonal (fun i ↦ σ i ^ 2) * Bᵀ`, relating
   `⟪s, (covMatrix U σ)⁻¹.toEuclideanLin s⟫` directly to `gaussianPointLoss U σ s` and
   `IsRenyiDP` (including singular `S.PosSemidef` covariances via
   `isRenyiDP_multivariateGaussian_covMatrix_posSemidef_iff`), proving
   `∫ x, ‖x‖ ^ 2 ∂(multivariateGaussian 0 S) = S.trace`, proving that every positive-semidefinite
   covariance matrix `S` admits a spectral factorization `covMatrix U σ`, and lifting the
   Section 4 optimality theorems (`thm: signAndperm`, `cor: l_p mix`, `thm: cube`,
   `thm: hybrid clipping`) to `IsRenyiDP` and expected squared noise over all `S.PosSemidef`.

## Main declarations

* `Papers.arxiv_2309_02672.adaptiveMech`, `Papers.arxiv_2309_02672.isRenyiDP_adaptiveMech`,
  `Papers.arxiv_2309_02672.isApproxDP_adaptiveMech_of_eq`
* `Papers.arxiv_2309_02672.basisMatrix`, `Papers.arxiv_2309_02672.covMatrix`,
  `Papers.arxiv_2309_02672.isRenyiDP_multivariateGaussian_covMatrix_iff`,
  `Papers.arxiv_2309_02672.isRenyiDP_multivariateGaussian_covMatrix_posSemidef_iff`,
  `Papers.arxiv_2309_02672.integral_norm_sq_multivariateGaussian`,
  `Papers.arxiv_2309_02672.covMatrix_spectral_eq`
* `Papers.arxiv_2309_02672.optimal_multivariateGaussian_sign_perm_invariant`,
  `Papers.arxiv_2309_02672.optimal_multivariateGaussian_lpMixtureSet`,
  `Papers.arxiv_2309_02672.optimal_multivariateGaussian_hypercubeSet`,
  `Papers.arxiv_2309_02672.optimal_multivariateGaussian_hybridClippingSet`

## Source correspondence

* Section 2, Lemma 2.3 (`\label{lemma: composition-RDP}`, `main2-preliminary.tex:29-35`) ->
  `adaptiveMech`, `isRenyiDP_adaptiveMech_sum`, `isRenyiDP_adaptiveMech`,
  `isApproxDP_adaptiveMech`, `isApproxDP_adaptiveMech_of_eq`
* Section 4, Equations, Theorems 4.3, 4.5,
  4.6, and Corollary 4.4 (`main3-geometry.tex:119-267`, `appen1-opt-error.tex:43-335`) ->
  `covMatrix`, `isRenyiDP_multivariateGaussian_covMatrix_iff`,
  `isRenyiDP_multivariateGaussian_covMatrix_posSemidef_iff`,
  `integral_norm_sq_multivariateGaussian`, `covMatrix_spectral_eq`,
  `optimal_multivariateGaussian_sign_perm_invariant`,
  `optimal_multivariateGaussian_lpMixtureSet`, `optimal_multivariateGaussian_hypercubeSet`,
  `optimal_multivariateGaussian_hybridClippingSet`
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2309_02672

/-! ### Section 1: Adaptive $T$-Step Composition via RDP (Lemma 2.3) -/

section AdaptiveComposition

private theorem measurable_fin_snoc {Ω : Type*} [MeasurableSpace Ω] (t : ℕ) :
    Measurable (fun p : (Fin t → Ω) × Ω ↦ Fin.snoc (α := fun _ ↦ Ω) p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
  · simpa [Fin.snoc_last] using measurable_snd

/-- $T$-fold sequential **adaptive composition** of Markov kernels
`K t : Finset X → Kernel (Fin t → Ω) Ω` producing a joint output measure on `Fin T → Ω`. -/
noncomputable def adaptiveMech {X Ω : Type*} [MeasurableSpace Ω]
    (K : (t : ℕ) → Finset X → Kernel (Fin t → Ω) Ω) :
    (T : ℕ) → Finset X → Measure (Fin T → Ω)
  | 0, _ => Measure.dirac Fin.elim0
  | t + 1, D => ((adaptiveMech K t D) ⊗ₘ (K t D)).map
      (fun p ↦ Fin.snoc (α := fun _ ↦ Ω) p.1 p.2)

instance instIsProbabilityMeasureAdaptiveMech {X Ω : Type*} [MeasurableSpace Ω]
    (K : (t : ℕ) → Finset X → Kernel (Fin t → Ω) Ω) [∀ t D, IsMarkovKernel (K t D)]
    (T : ℕ) (D : Finset X) : IsProbabilityMeasure (adaptiveMech K T D) := by
  induction T with
  | zero => dsimp [adaptiveMech]; infer_instance
  | succ t ih =>
    dsimp [adaptiveMech]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_fin_snoc t).aemeasurable).mpr
      inferInstance

/-- Heterogeneous **$T$-step adaptive RDP composition**: if each step `t < T` of an adaptive
sequence of Markov kernels `K t` has conditional $\alpha$-Rényi divergence at most `ε t ≥ 0`
for all histories `hist : Fin t → Ω`, then `adaptiveMech K T` is
$(\alpha, \sum_{k=0}^{T-1} \epsilon_k)$-RDP. -/
theorem isRenyiDP_adaptiveMech_sum {X Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω]
    (K : (t : ℕ) → Finset X → Kernel (Fin t → Ω) Ω) [∀ t D, IsMarkovKernel (K t D)]
    {T : ℕ} {α : ℝ} (hα : 1 < α) {ε : ℕ → ℝ} (hε : ∀ t < T, 0 ≤ ε t)
    (hK : ∀ t < T, ∀ ⦃D D' : Finset X⦄, IsAdjacentDataset D D' → ∀ hist : Fin t → Ω,
      InformationTheory.renyiDiv (ENNReal.ofReal α) (K t D hist) (K t D' hist) ≤
        ENNReal.ofReal (ε t)) :
    IsRenyiDP (adaptiveMech K T) α (∑ k : Fin T, ε k.1) := by
  induction T with
  | zero =>
    rw [isRenyiDP_iff, and_iff_right hα]
    intro _ _ _
    simp [adaptiveMech, InformationTheory.renyiDiv_self]
  | succ t ih =>
    have ih' := ih (fun s hs ↦ hε s (Nat.lt_succ_of_lt hs))
      (fun s hs D D' hD hist ↦ hK s (Nat.lt_succ_of_lt hs) hD hist)
    have hsum_nn : 0 ≤ ∑ k : Fin t, ε k.1 :=
      Finset.sum_nonneg fun k _ ↦ hε k.1 (Nat.lt_succ_of_lt k.2)
    have hεt : 0 ≤ ε t := hε t (Nat.lt_succ_self t)
    rw [isRenyiDP_iff, and_iff_right hα]
    intro D D' hD
    have hcomp := renyiDiv_compProd_le hα hsum_nn hεt (ih'.renyiDiv_le hD)
      (hK t (Nat.lt_succ_self t) hD)
    have hmap := (InformationTheory.renyiDiv_map_le (ENNReal.ofReal α)
      (measurable_fin_snoc t) (μ := adaptiveMech K t D ⊗ₘ K t D)
      (ν := adaptiveMech K t D' ⊗ₘ K t D')).trans hcomp
    simpa [adaptiveMech, Fin.sum_univ_castSucc] using hmap

/-- Homogeneous **$T$-step adaptive RDP composition**: if every step `t < T` has conditional
$\alpha$-Rényi divergence at most $\epsilon \ge 0$, then `adaptiveMech K T` is
$(\alpha, T \epsilon)$-RDP. -/
theorem isRenyiDP_adaptiveMech {X Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω]
    (K : (t : ℕ) → Finset X → Kernel (Fin t → Ω) Ω) [∀ t D, IsMarkovKernel (K t D)]
    {T : ℕ} {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (hK : ∀ t < T, ∀ ⦃D D' : Finset X⦄, IsAdjacentDataset D D' → ∀ hist : Fin t → Ω,
      InformationTheory.renyiDiv (ENNReal.ofReal α) (K t D hist) (K t D' hist) ≤
        ENNReal.ofReal ε) :
    IsRenyiDP (adaptiveMech K T) α ((T : ℝ) * ε) := by
  have h := isRenyiDP_adaptiveMech_sum K hα (ε := fun _ ↦ ε) (fun _ _ ↦ hε) hK
  simpa [Finset.sum_const, nsmul_eq_mul] using h

/-- **$T$-step adaptive RDP-to-DP conversion (Lemma 2.3)**: an adaptive $T$-step composition of
$(\alpha, \epsilon)$-RDP kernels satisfies $(\tilde{\epsilon}, \tilde{\delta})$-DP for
$\tilde{\epsilon} = T \epsilon - \log(\tilde{\delta}) / (\alpha - 1)$ and any
$\tilde{\delta} > 0$. -/
theorem isApproxDP_adaptiveMech {X Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω]
    (K : (t : ℕ) → Finset X → Kernel (Fin t → Ω) Ω) [∀ t D, IsMarkovKernel (K t D)]
    {T : ℕ} {α ε δ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hK : ∀ t < T, ∀ ⦃D D' : Finset X⦄, IsAdjacentDataset D D' → ∀ hist : Fin t → Ω,
      InformationTheory.renyiDiv (ENNReal.ofReal α) (K t D hist) (K t D' hist) ≤
        ENNReal.ofReal ε) :
    IsApproxDP (adaptiveMech K T) ((T : ℝ) * ε - Real.log δ / (α - 1)) δ :=
  (isRenyiDP_adaptiveMech K hα hε hK).isApproxDP
    (mul_nonneg (Nat.cast_nonneg T) hε) hδ

/-- Explicit equation form of Lemma 2.3 for adaptive $T$-step composition when
$\tilde{\epsilon} = T \epsilon - \log(\tilde{\delta}) / (\alpha - 1)$. -/
theorem isApproxDP_adaptiveMech_of_eq {X Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω]
    (K : (t : ℕ) → Finset X → Kernel (Fin t → Ω) Ω) [∀ t D, IsMarkovKernel (K t D)]
    {T : ℕ} {α ε ε' δ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hε' : ε' = (T : ℝ) * ε - Real.log δ / (α - 1))
    (hK : ∀ t < T, ∀ ⦃D D' : Finset X⦄, IsAdjacentDataset D D' → ∀ hist : Fin t → Ω,
      InformationTheory.renyiDiv (ENNReal.ofReal α) (K t D hist) (K t D' hist) ≤
        ENNReal.ofReal ε) :
    IsApproxDP (adaptiveMech K T) ε' δ := by
  subst hε'; exact isApproxDP_adaptiveMech K hα hε hδ hK

end AdaptiveComposition

/-! ### Section 2: Basis Matrices, Covariance Bridge, Spectral Decomposition & Section 4 Lifting -/

section CovarianceAndSpectral

/-- Orthogonal matrix `basisMatrix U` whose `j`-th column is the orthonormal basis vector
`U j : EuclideanSpace ℝ (Fin d)`. -/
noncomputable def basisMatrix {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ U j i

theorem basisMatrix_apply {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
    basisMatrix U i j = U j i := by rfl

@[simp, grind =]
theorem basisMatrix_transpose_mul {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    (basisMatrix U)ᵀ * basisMatrix U = 1 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h : (∑ i : Fin d, (basisMatrix U)ᵀ j i * basisMatrix U i k) = ⟪U j, U k⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [basisMatrix_apply, mul_comm]
  rw [h, orthonormal_iff_ite.mp U.orthonormal j k]

@[simp, grind =]
theorem basisMatrix_mul_transpose {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    basisMatrix U * (basisMatrix U)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h : (∑ k : Fin d, basisMatrix U i k * (basisMatrix U)ᵀ k j) =
      ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ := by
    have hp := U.sum_inner_mul_inner
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    rw [← hp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [basisMatrix_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right]
  rw [h, orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ)) i j]

private theorem toEuclideanLin_mul_apply {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    (A * B).toEuclideanLin s = A.toEuclideanLin (B.toEuclideanLin s) := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Applying `(basisMatrix U)ᵀ` to `s : EuclideanSpace ℝ (Fin d)` extracts the basis inner
products `⟪s, U j⟫`. -/
@[simp, grind =]
theorem basisMatrix_transpose_toEuclideanLin_apply {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ((basisMatrix U)ᵀ.toEuclideanLin s) j = ⟪s, U j⟫ := by
  change ∑ i : Fin d, (basisMatrix U)ᵀ j i * s i = ⟪s, U j⟫
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [basisMatrix_apply]

/-- Covariance matrix $U \mathrm{Diag}(\sigma_1^2, \dots, \sigma_d^2) U^T$ generated by an
orthonormal basis $U$ and coordinate standard deviations $\bm{\sigma}$. -/
noncomputable def covMatrix {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (σ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  basisMatrix U * Matrix.diagonal (fun i ↦ (σ i) ^ 2) * (basisMatrix U)ᵀ

theorem covMatrix_def {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ) :
    covMatrix U σ = basisMatrix U * Matrix.diagonal (fun i ↦ (σ i) ^ 2) * (basisMatrix U)ᵀ := by
  rfl

@[simp]
theorem covMatrix_const {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ₀ : ℝ) :
    covMatrix U (fun _ ↦ σ₀) = (σ₀ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  unfold covMatrix
  have hdiag : Matrix.diagonal (fun _ : Fin d ↦ σ₀ ^ 2) =
      (σ₀ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, basisMatrix_mul_transpose]

theorem covMatrix_trace {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ) :
    (covMatrix U σ).trace = ∑ i : Fin d, (σ i) ^ 2 := by
  unfold covMatrix
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, basisMatrix_transpose_mul, Matrix.one_mul,
    Matrix.trace_diagonal]

theorem covMatrix_eq_mul_transpose_self {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ) :
    covMatrix U σ =
      (basisMatrix U * Matrix.diagonal σ) * (basisMatrix U * Matrix.diagonal σ)ᵀ := by
  rw [covMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose]
  calc basisMatrix U * Matrix.diagonal (fun i ↦ σ i ^ 2) * (basisMatrix U)ᵀ
      = basisMatrix U * (Matrix.diagonal σ * Matrix.diagonal σ) * (basisMatrix U)ᵀ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2; ext i j; by_cases h : i = j <;> simp [h, sq]
    _ = basisMatrix U * Matrix.diagonal σ * (Matrix.diagonal σ * (basisMatrix U)ᵀ) := by
        simp only [Matrix.mul_assoc]

theorem covMatrix_posSemidef {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ) :
    (covMatrix U σ).PosSemidef := by
  rw [covMatrix_eq_mul_transpose_self]
  simpa using Matrix.posSemidef_self_mul_conjTranspose (basisMatrix U * Matrix.diagonal σ)

theorem covMatrix_mul_inv_eq_one {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, σ i ≠ 0) :
    covMatrix U σ * covMatrix U (fun i ↦ (σ i)⁻¹) = 1 := by
  unfold covMatrix
  calc basisMatrix U * Matrix.diagonal (fun i ↦ (σ i) ^ 2) * (basisMatrix U)ᵀ *
        (basisMatrix U * Matrix.diagonal (fun i ↦ ((σ i)⁻¹) ^ 2) * (basisMatrix U)ᵀ)
      = basisMatrix U * (Matrix.diagonal (fun i ↦ (σ i) ^ 2) *
          ((basisMatrix U)ᵀ * basisMatrix U) * Matrix.diagonal (fun i ↦ ((σ i)⁻¹) ^ 2)) *
          (basisMatrix U)ᵀ := by simp only [Matrix.mul_assoc]
    _ = basisMatrix U * (Matrix.diagonal (fun i ↦ (σ i) ^ 2) *
          Matrix.diagonal (fun i ↦ ((σ i)⁻¹) ^ 2)) * (basisMatrix U)ᵀ := by
        rw [basisMatrix_transpose_mul, Matrix.mul_one]
    _ = basisMatrix U * (1 : Matrix (Fin d) (Fin d) ℝ) * (basisMatrix U)ᵀ := by
        have hdiag : Matrix.diagonal (fun i ↦ (σ i) ^ 2) *
            Matrix.diagonal (fun i ↦ ((σ i)⁻¹) ^ 2) = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, inv_pow, hσ]
        rw [hdiag]
    _ = 1 := by rw [Matrix.mul_one, basisMatrix_mul_transpose]

theorem covMatrix_inv {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, σ i ≠ 0) :
    (covMatrix U σ)⁻¹ = covMatrix U (fun i ↦ (σ i)⁻¹) :=
  Matrix.inv_eq_right_inv (covMatrix_mul_inv_eq_one U hσ)

theorem covMatrix_posDef {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, σ i ≠ 0) :
    (covMatrix U σ).PosDef := by
  let M : Matrix (Fin d) (Fin d) ℝ := basisMatrix U * Matrix.diagonal σ
  let N : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i ↦ (σ i)⁻¹) * (basisMatrix U)ᵀ
  have hMN : M * N = 1 := by
    dsimp [M, N]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal σ), Matrix.diagonal_mul_diagonal]
    have h1 : Matrix.diagonal (fun i ↦ σ i * (σ i)⁻¹) = 1 := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, hσ]
    rw [h1, Matrix.one_mul, basisMatrix_mul_transpose]
  have hM_inj : Function.Injective M.vecMul := by
    intro x y hxy
    have h := congrArg (fun v ↦ Matrix.vecMul v N) hxy
    simpa [Matrix.vecMul_vecMul, hMN] using h
  rw [covMatrix_eq_mul_transpose_self]
  change (M * Mᵀ).PosDef
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.mul_conjTranspose_self M hM_inj

/-- Quadratic form of `(covMatrix U σ)⁻¹` equals `gaussianPointLoss U σ s`. -/
theorem inner_inv_covMatrix_eq_gaussianPointLoss {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, σ i ≠ 0) (s : EuclideanSpace ℝ (Fin d)) :
    ⟪s, (covMatrix U σ)⁻¹.toEuclideanLin s⟫ = gaussianPointLoss U σ s := by
  rw [covMatrix_inv U hσ, covMatrix_def, gaussianPointLoss_def]
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  have hadj : (basisMatrix U).toEuclideanLin.adjoint = (basisMatrix U)ᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← LinearMap.adjoint_inner_left, hadj, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiag : ((Matrix.diagonal fun j ↦ (σ j)⁻¹ ^ 2).toEuclideanLin
      ((basisMatrix U)ᵀ.toEuclideanLin s)) i = (σ i)⁻¹ ^ 2 * ⟪s, U i⟫ := by
    change ((Matrix.diagonal fun j ↦ (σ j)⁻¹ ^ 2) *ᵥ
        ((basisMatrix U)ᵀ.toEuclideanLin s).ofLp) i = (σ i)⁻¹ ^ 2 * ⟪s, U i⟫
    rw [Matrix.mulVec_diagonal, basisMatrix_transpose_toEuclideanLin_apply]
  rw [hdiag, basisMatrix_transpose_toEuclideanLin_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- Equivalence between $(\alpha, \epsilon)$-RDP of the multivariate Gaussian mechanism with
covariance `covMatrix U σ` ($\epsilon \ge 0$, $\alpha > 1$) and the Section 4 loss inequality
$\frac{\alpha}{2} \mathcal{L}(U, \bm{\sigma}, \mathsf{S}) \le \epsilon$. -/
theorem isRenyiDP_multivariateGaussian_covMatrix_iff {X : Type*} {d : ℕ}
    (F : Finset X → EuclideanSpace ℝ (Fin d))
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, σ i ≠ 0)
    (hne : (sensitivitySet F).Nonempty) (hbdd : Bornology.IsBounded (sensitivitySet F))
    {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) :
    IsRenyiDP (fun D ↦ multivariateGaussian (F D) (covMatrix U σ)) α ε ↔
      (α / 2) * gaussianSetLoss U σ (sensitivitySet F) ≤ ε := by
  rw [isRenyiDP_multivariateGaussian_iff_le F (covMatrix_posDef U hσ) hα hε]
  have hα₀ : 0 < α / 2 := by linarith
  have hpt : ∀ s : EuclideanSpace ℝ (Fin d),
      α * ⟪s, (covMatrix U σ)⁻¹.toEuclideanLin s⟫ / 2 =
        (α / 2) * gaussianPointLoss U σ s := fun s ↦ by
    rw [inner_inv_covMatrix_eq_gaussianPointLoss U hσ s]; ring
  simp_rw [hpt]
  constructor
  · intro h
    rw [← le_div_iff₀' hα₀, gaussianSetLoss_le_iff U σ hne hbdd]
    intro s hs
    rw [le_div_iff₀' hα₀]
    exact h s hs
  · intro h s hs
    exact (mul_le_mul_of_nonneg_left (le_gaussianSetLoss_of_mem U σ hbdd hs) hα₀.le).trans h

private noncomputable def basisMeasurableEquiv {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) where
  toFun x i := ⟪x, U i⟫
  invFun c := (basisMatrix U).toEuclideanLin (WithLp.toLp 2 c)
  left_inv x := by
    dsimp only
    have h1 : WithLp.toLp 2 (fun i : Fin d ↦ ⟪x, U i⟫) = (basisMatrix U)ᵀ.toEuclideanLin x := by
      ext i; exact (basisMatrix_transpose_toEuclideanLin_apply U x i).symm
    rw [h1, ← toEuclideanLin_mul_apply, basisMatrix_mul_transpose]
    simp
  right_inv c := by
    dsimp only
    ext j
    rw [← basisMatrix_transpose_toEuclideanLin_apply, ← toEuclideanLin_mul_apply,
      basisMatrix_transpose_mul]
    simp
  measurable_toFun := by
    refine Measurable.of_eval fun i ↦ ?_
    exact (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable
  measurable_invFun :=
    (basisMatrix U).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable

private theorem map_basisMeasurableEquiv_multivariateGaussian {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d)) (σ : Fin d → ℝ) :
    (multivariateGaussian m (covMatrix U σ)).map (basisMeasurableEquiv U) =
      Measure.pi fun i : Fin d ↦ gaussianReal ⟪m, U i⟫ (NNReal.mk ((σ i) ^ 2) (sq_nonneg _)) := by
  let B := basisMatrix U
  let m' : EuclideanSpace ℝ (Fin d) := Bᵀ.toEuclideanLin m
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal σ
  have hBcov : Bᵀ * covMatrix U σ * Bᵀᵀ = Matrix.diagonal (fun i ↦ (σ i) ^ 2) := by
    rw [Matrix.transpose_transpose, covMatrix_def]
    calc Bᵀ * (B * Matrix.diagonal (fun i ↦ (σ i) ^ 2) * Bᵀ) * B
        = (Bᵀ * B) * Matrix.diagonal (fun i ↦ (σ i) ^ 2) * (Bᵀ * B) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (σ i) ^ 2) := by
          rw [basisMatrix_transpose_mul, Matrix.one_mul, Matrix.mul_one]
  have hDcov : D * (1 : Matrix (Fin d) (Fin d) ℝ) * Dᵀ = Matrix.diagonal (fun i ↦ (σ i) ^ 2) := by
    rw [Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; simp [sq]
  have hstep1 : (multivariateGaussian m (covMatrix U σ)).map Bᵀ.toEuclideanLin =
      multivariateGaussian m' (Matrix.diagonal (fun i ↦ (σ i) ^ 2)) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian m (covMatrix_posSemidef U σ) Bᵀ 0
    simpa only [add_zero, hBcov] using h
  have hstep2 : (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map
        (fun x ↦ D.toEuclideanLin x + m') =
      multivariateGaussian m' (Matrix.diagonal (fun i ↦ (σ i) ^ 2)) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      Matrix.PosSemidef.one D m'
    rw [map_zero, zero_add, hDcov] at h
    exact h
  have hfun1 : (basisMeasurableEquiv U : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) =
      WithLp.ofLp ∘ Bᵀ.toEuclideanLin := by
    ext x i
    exact (basisMatrix_transpose_toEuclideanLin_apply U x i).symm
  have hmeas_ofLp : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) := by
    fun_prop
  have hmeas_B : Measurable (Bᵀ.toEuclideanLin :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    Bᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hmeas_D : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ D.toEuclideanLin x + m') :=
    (D.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const).measurable
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by
    fun_prop
  rw [hfun1, ← Measure.map_map hmeas_ofLp hmeas_B, hstep1, ← hstep2,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
    Measure.map_map hmeas_D hmeas_toLp,
    Measure.map_map hmeas_ofLp (hmeas_D.comp hmeas_toLp)]
  have hcomp : WithLp.ofLp ∘ (fun x ↦ D.toEuclideanLin x + m') ∘ WithLp.toLp 2 =
      fun (c : Fin d → ℝ) (i : Fin d) ↦ m' i + σ i * c i := by
    ext c i
    simp [D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, add_comm]
  rw [hcomp]
  have hpi : (Measure.pi fun i : Fin d ↦ gaussianReal ((0 : EuclideanSpace ℝ (Fin d)) i) 1).map
      (fun (c : Fin d → ℝ) (i : Fin d) ↦ m' i + σ i * c i) =
      Measure.pi fun i : Fin d ↦ (gaussianReal 0 1).map (fun t ↦ m' i + σ i * t) := by
    have h0 : (fun i : Fin d ↦ gaussianReal ((0 : EuclideanSpace ℝ (Fin d)) i) 1) =
        fun _ : Fin d ↦ gaussianReal 0 1 := by ext i; simp
    rw [h0]
    exact Measure.pi_map_pi (f := fun (i : Fin d) (t : ℝ) ↦ m' i + σ i * t)
      (fun _ ↦ (continuous_const.add (continuous_const.mul continuous_id)).measurable.aemeasurable)
  rw [hpi]
  congr 1; funext i
  rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  have hm' : m' i = ⟪m, U i⟫ := basisMatrix_transpose_toEuclideanLin_apply U m i
  simp [hm']

private theorem renyiDiv_dirac_of_ne {a b : ℝ} (hab : a ≠ b) {α : ℝ} (hα : 1 < α) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (Measure.dirac a) (Measure.dirac b) = ∞ := by
  have hnot_ac : ¬ Measure.dirac a ≪ Measure.dirac b := by
    intro hac
    have hb0 : Measure.dirac b {a} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton a)]
      simp [Set.indicator, Ne.symm hab]
    have ha0 : Measure.dirac a {a} = 0 := hac hb0
    rw [Measure.dirac_apply' _ (measurableSet_singleton a)] at ha0
    simp at ha0
  rw [InformationTheory.renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne',
    InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hα hnot_ac, ENNReal.log_top]
  have hpos : (0 : EReal) < (((α - 1)⁻¹ : ℝ) : EReal) :=
    EReal.coe_pos.mpr (inv_pos.mpr (sub_pos.mpr hα))
  rw [EReal.mul_top_of_pos hpos, EReal.toENNReal_top]

private theorem renyiDiv_multivariateGaussian_covMatrix_le_iff {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) :
    InformationTheory.renyiDiv (ENNReal.ofReal α)
        (multivariateGaussian m₁ (covMatrix U σ))
        (multivariateGaussian m₂ (covMatrix U σ)) ≤ ENNReal.ofReal ε ↔
      (∀ i : Fin d, σ i = 0 → ⟪m₁ - m₂, U i⟫ = 0) ∧
      (α / 2) * gaussianPointLoss U σ (m₁ - m₂) ≤ ε := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hsum : InformationTheory.renyiDiv (ENNReal.ofReal α)
        (multivariateGaussian m₁ (covMatrix U σ))
        (multivariateGaussian m₂ (covMatrix U σ)) =
      ∑ i : Fin d, InformationTheory.renyiDiv (ENNReal.ofReal α)
        (gaussianReal ⟪m₁, U i⟫ (NNReal.mk ((σ i) ^ 2) (sq_nonneg _)))
        (gaussianReal ⟪m₂, U i⟫ (NNReal.mk ((σ i) ^ 2) (sq_nonneg _))) := by
    rw [← InformationTheory.renyiDiv_map_measurableEquiv _ (basisMeasurableEquiv U),
      map_basisMeasurableEquiv_multivariateGaussian,
      map_basisMeasurableEquiv_multivariateGaussian,
      InformationTheory.renyiDiv_pi _ _ (ENNReal.ofReal_pos.mpr hα_pos).ne']
  rw [hsum]
  have hterm_eq : ∀ i : Fin d, (σ i = 0 → ⟪m₁ - m₂, U i⟫ = 0) →
      InformationTheory.renyiDiv (ENNReal.ofReal α)
        (gaussianReal ⟪m₁, U i⟫ (NNReal.mk ((σ i) ^ 2) (sq_nonneg _)))
        (gaussianReal ⟪m₂, U i⟫ (NNReal.mk ((σ i) ^ 2) (sq_nonneg _))) =
      ENNReal.ofReal ((α / 2) * (⟪m₁ - m₂, U i⟫ / σ i) ^ 2) := fun i hi ↦ by
    by_cases hσi : σ i = 0
    · have h0 : ⟪m₁ - m₂, U i⟫ = 0 := hi hσi
      have heq : ⟪m₁, U i⟫ = ⟪m₂, U i⟫ := sub_eq_zero.mp (by rwa [← inner_sub_left])
      have hv0 : NNReal.mk ((σ i) ^ 2) (sq_nonneg _) = 0 := by ext; simp [hσi]
      rw [hv0, heq, InformationTheory.renyiDiv_self, h0]
      simp
    · have hv_ne : NNReal.mk ((σ i) ^ 2) (sq_nonneg _) ≠ 0 := by
        intro h; apply hσi
        have hsq : (σ i) ^ 2 = 0 := congrArg NNReal.toReal h
        exact sq_eq_zero_iff.mp hsq
      rw [InformationTheory.renyiDiv_gaussianReal_same_var _ _ hv_ne hα_pos]
      congr 1
      rw [inner_sub_left]
      change α * (⟪m₁, U i⟫ - ⟪m₂, U i⟫) ^ 2 / (2 * (σ i) ^ 2) =
        α / 2 * ((⟪m₁, U i⟫ - ⟪m₂, U i⟫) / σ i) ^ 2
      ring
  constructor
  · intro hle
    have horth : ∀ i : Fin d, σ i = 0 → ⟪m₁ - m₂, U i⟫ = 0 := by
      intro i hσi
      by_contra hne
      have hne' : ⟪m₁, U i⟫ ≠ ⟪m₂, U i⟫ := fun heq ↦ hne (by rw [inner_sub_left, heq, sub_self])
      have hv0 : NNReal.mk ((σ i) ^ 2) (sq_nonneg _) = 0 := by ext; simp [hσi]
      have htop : InformationTheory.renyiDiv (ENNReal.ofReal α)
          (gaussianReal ⟪m₁, U i⟫ (NNReal.mk ((σ i) ^ 2) (sq_nonneg _)))
          (gaussianReal ⟪m₂, U i⟫ (NNReal.mk ((σ i) ^ 2) (sq_nonneg _))) = ∞ := by
        rw [hv0, ProbabilityTheory.gaussianReal_zero_var, ProbabilityTheory.gaussianReal_zero_var]
        exact renyiDiv_dirac_of_ne hne' hα
      have hle_top : ∞ ≤ ENNReal.ofReal ε := by
        calc ∞ = InformationTheory.renyiDiv (ENNReal.ofReal α)
              (gaussianReal ⟪m₁, U i⟫ (NNReal.mk ((σ i) ^ 2) (sq_nonneg _)))
              (gaussianReal ⟪m₂, U i⟫ (NNReal.mk ((σ i) ^ 2) (sq_nonneg _))) := htop.symm
          _ ≤ ∑ j : Fin d, InformationTheory.renyiDiv (ENNReal.ofReal α)
              (gaussianReal ⟪m₁, U j⟫ (NNReal.mk ((σ j) ^ 2) (sq_nonneg _)))
              (gaussianReal ⟪m₂, U j⟫ (NNReal.mk ((σ j) ^ 2) (sq_nonneg _))) :=
            Finset.single_le_sum (f := fun j ↦ InformationTheory.renyiDiv (ENNReal.ofReal α)
              (gaussianReal ⟪m₁, U j⟫ (NNReal.mk ((σ j) ^ 2) (sq_nonneg _)))
              (gaussianReal ⟪m₂, U j⟫ (NNReal.mk ((σ j) ^ 2) (sq_nonneg _))))
              (fun _ _ ↦ bot_le) (Finset.mem_univ i)
          _ ≤ ENNReal.ofReal ε := hle
      exact ENNReal.ofReal_lt_top.not_ge hle_top
    refine ⟨horth, ?_⟩
    have hsum_eq : (∑ i : Fin d, InformationTheory.renyiDiv (ENNReal.ofReal α)
        (gaussianReal ⟪m₁, U i⟫ (NNReal.mk ((σ i) ^ 2) (sq_nonneg _)))
        (gaussianReal ⟪m₂, U i⟫ (NNReal.mk ((σ i) ^ 2) (sq_nonneg _)))) =
        ENNReal.ofReal ((α / 2) * gaussianPointLoss U σ (m₁ - m₂)) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hterm_eq i (horth i),
        ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity),
        gaussianPointLoss_def, Finset.mul_sum]
    rw [hsum_eq] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hε).mp hle
  · rintro ⟨horth, hloss⟩
    rw [Finset.sum_congr rfl fun i _ ↦ hterm_eq i (horth i),
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity), ← Finset.mul_sum,
      ← gaussianPointLoss_def]
    exact ENNReal.ofReal_le_ofReal hloss

/-- Equivalence between $(\alpha, \epsilon)$-RDP of the multivariate Gaussian mechanism with
arbitrary (possibly singular) positive-semidefinite covariance `covMatrix U σ` ($\epsilon \ge 0$,
$\alpha > 1$) and orthogonality of zero-variance directions to `sensitivitySet F` together with
$\frac{\alpha}{2} \mathcal{L}(U, \bm{\sigma}, \mathsf{S}) \le \epsilon$. -/
theorem isRenyiDP_multivariateGaussian_covMatrix_posSemidef_iff {X : Type*} {d : ℕ}
    (F : Finset X → EuclideanSpace ℝ (Fin d))
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (σ : Fin d → ℝ)
    (hne : (sensitivitySet F).Nonempty) (hbdd : Bornology.IsBounded (sensitivitySet F))
    {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) :
    IsRenyiDP (fun D ↦ multivariateGaussian (F D) (covMatrix U σ)) α ε ↔
      (∀ s ∈ sensitivitySet F, ∀ i : Fin d, σ i = 0 → ⟪s, U i⟫ = 0) ∧
      (α / 2) * gaussianSetLoss U σ (sensitivitySet F) ≤ ε := by
  have hα₀ : 0 < α / 2 := by linarith
  rw [isRenyiDP_iff, and_iff_right hα]
  simp_rw [renyiDiv_multivariateGaussian_covMatrix_le_iff U σ _ _ hα hε]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro s hs i hσi
      rcases mem_sensitivitySet_iff.mp hs with ⟨D, D', hD, rfl⟩
      exact (h hD).1 i hσi
    · rw [← le_div_iff₀' hα₀, gaussianSetLoss_le_iff U σ hne hbdd]
      intro s hs
      rcases mem_sensitivitySet_iff.mp hs with ⟨D, D', hD, rfl⟩
      rw [le_div_iff₀' hα₀]
      exact (h hD).2
  · rintro ⟨horth, hloss⟩ D D' hD
    have hmem : F D - F D' ∈ sensitivitySet F :=
      sub_mem_sensitivitySet_of_isAdjacentDataset F hD
    exact ⟨horth _ hmem,
      (mul_le_mul_of_nonneg_left (le_gaussianSetLoss_of_mem U σ hbdd hmem) hα₀.le).trans hloss⟩

/-- **Expected squared $\ell_2$-norm of centered multivariate Gaussian noise** (`main3-geometry.tex`
Eq. `optimal main`): $\mathbb{E}_{x \sim \mathcal{N}(0, S)}[\|x\|_2^2] = \mathrm{tr}(S)$. -/
theorem integral_norm_sq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∫ x : EuclideanSpace ℝ ι, ‖x‖ ^ 2 ∂(multivariateGaussian 0 S) = S.trace := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have hid : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 μ :=
    ProbabilityTheory.IsGaussian.memLp_two_id
  have hcoord_memLp : ∀ i : ι, MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 μ := fun i ↦ by
    have h1 : MemLp ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ) ∘ id) 2 μ :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp_memLp' hid
    simpa using h1
  have hcoord_int : ∀ i : ι, Integrable (fun x : EuclideanSpace ℝ ι ↦ (x i) ^ 2) μ := fun i ↦
    (hcoord_memLp i).integrable_sq
  have hnorm_eq : (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) =
      fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, (x i) ^ 2 := by
    ext x; rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
  rw [hnorm_eq, integral_finsetSum _ (fun i _ ↦ hcoord_int i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvar := ProbabilityTheory.variance_eq_sub (hcoord_memLp i)
  have hmean : (∫ x : EuclideanSpace ℝ ι, x i ∂μ) = 0 := by
    dsimp [μ]; rw [TauCeti.Probability.integral_eval_multivariateGaussian]; simp
  have hcov : cov[fun x : EuclideanSpace ℝ ι ↦ x i, fun x : EuclideanSpace ℝ ι ↦ x i; μ] =
      S i i := ProbabilityTheory.covariance_eval_multivariateGaussian hS i i
  rw [← ProbabilityTheory.covariance_self (hcoord_memLp i).aestronglyMeasurable.aemeasurable,
    hcov] at hvar
  change S i i = (∫ x : EuclideanSpace ℝ ι, (x i) ^ 2 ∂μ) -
    (∫ x : EuclideanSpace ℝ ι, x i ∂μ) ^ 2 at hvar
  rw [hmean, sq, mul_zero, sub_zero] at hvar
  exact hvar.symm

/-- Expected squared $\ell_2$-norm of Gaussian noise with covariance `covMatrix U σ` equals
$\sum_{i=1}^d \sigma_i^2$. -/
theorem integral_norm_sq_multivariateGaussian_covMatrix {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂(multivariateGaussian 0 (covMatrix U σ)) =
      ∑ i : Fin d, (σ i) ^ 2 := by
  rw [integral_norm_sq_multivariateGaussian (covMatrix_posSemidef U σ), covMatrix_trace]

/-- **Spectral factorization**: every positive-semidefinite covariance matrix
`S : Matrix (Fin d) (Fin d) ℝ` equals
`covMatrix hS.isHermitian.eigenvectorBasis (fun i ↦ √(hS.isHermitian.eigenvalues i))`. -/
theorem covMatrix_spectral_eq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    S = covMatrix hS.isHermitian.eigenvectorBasis
      (fun i ↦ Real.sqrt (hS.isHermitian.eigenvalues i)) := by
  ext i j
  have hspec := hS.isHermitian.apply_eq_sum_eigenvalues i j
  rw [hspec, covMatrix_def, Matrix.mul_apply]
  have hrow : ∀ k : Fin d,
      (basisMatrix hS.isHermitian.eigenvectorBasis *
        Matrix.diagonal (fun l ↦ (Real.sqrt (hS.isHermitian.eigenvalues l)) ^ 2)) i k =
      (hS.isHermitian.eigenvalues k) *
        (hS.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) i k := fun k ↦ by
    rw [Matrix.mul_diagonal, Real.sq_sqrt (hS.eigenvalues_nonneg k), basisMatrix_apply,
      ← Matrix.IsHermitian.eigenvectorUnitary_apply]
    ring
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hrow k, Matrix.transpose_apply, basisMatrix_apply,
    ← Matrix.IsHermitian.eigenvectorUnitary_apply, star_trivial,
    RCLike.ofReal_real_eq_id, id_eq, mul_assoc]

private theorem exists_covMatrix_of_posSemidef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    ∃ (W : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ),
      S = covMatrix W σ :=
  ⟨hS.isHermitian.eigenvectorBasis, fun i ↦ Real.sqrt (hS.isHermitian.eigenvalues i),
    covMatrix_spectral_eq hS⟩

/-- **Mechanism-level Theorem 4.3 (`thm: signAndperm`)**: for any query `F` with nonempty,
bounded, sign- and permutation-invariant sensitivity set ($d > 0$) and noise scale
$\sigma_0 = \sqrt{\alpha / (2\varepsilon)} \sqrt{\sup_{s \in \mathsf{S}} \|s\|_2^2}$,
isotropic Gaussian noise $\mathcal{N}(0, \sigma_0^2 I)$ achieves $(\alpha, \varepsilon)$-RDP and
minimizes $\mathbb{E}[\|e\|_2^2]$ among all positive-semidefinite Gaussian mechanisms
`multivariateGaussian (F D) S` achieving $(\alpha, \varepsilon)$-RDP. -/
theorem optimal_multivariateGaussian_sign_perm_invariant {X : Type*} {d : ℕ} (hd : 0 < d)
    (F : Finset X → EuclideanSpace ℝ (Fin d))
    (hne : (sensitivitySet F).Nonempty) (hbdd : Bornology.IsBounded (sensitivitySet F))
    (hSign : IsSignInvariant (sensitivitySet F)) (hPerm : IsPermInvariant (sensitivitySet F))
    {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    let b₀ := Real.sqrt (α / (2 * ε))
    let σ₀ := b₀ * Real.sqrt (sSup ((fun s ↦ ‖s‖ ^ 2) '' sensitivitySet F))
    IsRenyiDP (fun D ↦ multivariateGaussian (F D) ((σ₀ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      α ε ∧
    (∀ S : Matrix (Fin d) (Fin d) ℝ, S.PosSemidef →
      IsRenyiDP (fun D ↦ multivariateGaussian (F D) S) α ε →
      ∫ x, ‖x‖ ^ 2 ∂(multivariateGaussian 0 ((σ₀ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤
        ∫ x, ‖x‖ ^ 2 ∂(multivariateGaussian 0 S)) := by
  intro b₀ σ₀
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hb₀_pos : 0 < b₀ := Real.sqrt_pos.mpr (div_pos hα_pos (by linarith))
  have hb₀_sq : b₀ ^ 2 = α / (2 * ε) := Real.sq_sqrt (div_nonneg hα_pos.le (by linarith))
  have hSup_nn : 0 ≤ sSup ((fun s ↦ ‖s‖ ^ 2) '' sensitivitySet F) := by
    rcases hne with ⟨s, hs⟩
    exact (sq_nonneg ‖s‖).trans
      (le_csSup (bddAbove_image_norm_sq_of_isBounded hbdd) ⟨s, hs, rfl⟩)
  have hσ₀_sq : σ₀ ^ 2 = (α / (2 * ε)) * sSup ((fun s ↦ ‖s‖ ^ 2) '' sensitivitySet F) := by
    dsimp [σ₀]; rw [mul_pow, hb₀_sq, Real.sq_sqrt hSup_nn]
  have hS₀_psd : ((σ₀ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
    rw [← covMatrix_const (EuclideanSpace.basisFun (Fin d) ℝ) σ₀]
    exact covMatrix_posSemidef _ _
  constructor
  · have h_orth : ∀ s ∈ sensitivitySet F, ∀ i : Fin d,
        σ₀ = 0 → ⟪s, EuclideanSpace.basisFun (Fin d) ℝ i⟫ = 0 := by
      intro s hs i hσ₀
      have hsup0 : sSup ((fun s ↦ ‖s‖ ^ 2) '' sensitivitySet F) = 0 := by
        have hsqrt0 : Real.sqrt (sSup ((fun s ↦ ‖s‖ ^ 2) '' sensitivitySet F)) = 0 :=
          (mul_eq_zero.mp hσ₀).resolve_left hb₀_pos.ne'
        rw [← Real.sq_sqrt hSup_nn, hsqrt0, zero_pow two_ne_zero]
      have hnorm0 : ‖s‖ ^ 2 ≤ 0 :=
        (le_csSup (bddAbove_image_norm_sq_of_isBounded hbdd) ⟨s, hs, rfl⟩).trans hsup0.le
      have hs0 : s = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg ‖s‖)))
      simp [hs0]
    have hloss : (α / 2) *
        gaussianSetLoss (EuclideanSpace.basisFun (Fin d) ℝ) (fun _ ↦ σ₀) (sensitivitySet F) ≤
          ε := by
      rw [gaussianSetLoss_const]
      by_cases hσ₀ : σ₀ = 0
      · simp [hσ₀, hε.le]
      · have hsup_pos : 0 < sSup ((fun s ↦ ‖s‖ ^ 2) '' sensitivitySet F) := by
          have hpos : 0 < σ₀ ^ 2 := sq_pos_of_ne_zero hσ₀
          rw [hσ₀_sq] at hpos
          exact pos_of_mul_pos_right hpos (div_nonneg hα_pos.le (by linarith))
        rw [hσ₀_sq]
        have h_eq : (α / 2) * (((α / (2 * ε)) * sSup ((fun s ↦ ‖s‖ ^ 2) '' sensitivitySet F))⁻¹ *
            sSup ((fun s ↦ ‖s‖ ^ 2) '' sensitivitySet F)) = ε := by
          field_simp [hα_pos.ne', hε.ne', hsup_pos.ne']
        exact le_of_eq h_eq
    have hrdp := (isRenyiDP_multivariateGaussian_covMatrix_posSemidef_iff F
      (EuclideanSpace.basisFun (Fin d) ℝ) (fun _ ↦ σ₀) hne hbdd hα hε.le).mpr ⟨h_orth, hloss⟩
    simpa [covMatrix_const] using hrdp
  · intro S hS hrdp
    rcases exists_covMatrix_of_posSemidef hS with ⟨W, σ, rfl⟩
    rw [integral_norm_sq_multivariateGaussian hS₀_psd,
      integral_norm_sq_multivariateGaussian_covMatrix, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    have ⟨hσ_orth, hloss⟩ :=
      (isRenyiDP_multivariateGaussian_covMatrix_posSemidef_iff F W σ hne hbdd hα hε.le).mp hrdp
    have hvar := variance_ge_of_unit_trace_lower_bound W
      (fun σ_u h_u_orth h_u_sum ↦
        mul_sSup_norm_sq_le_gaussianSetLoss hd W h_u_orth h_u_sum hne hbdd hSign hPerm)
      (fun hzero ↦ by
        have hle : sSup ((fun s ↦ ‖s‖ ^ 2) '' sensitivitySet F) ≤ 0 :=
          csSup_le (hne.image _) (by rintro _ ⟨s, hs, rfl⟩; simp [hzero s hs])
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) hle)
      hα hε hσ_orth hloss
    have hlhs : σ₀ ^ 2 * (d : ℝ) =
        b₀ ^ 2 * ((d : ℝ) * sSup ((fun s ↦ ‖s‖ ^ 2) '' sensitivitySet F)) := by
      rw [hσ₀_sq, hb₀_sq]; ring
    rw [hlhs]
    exact hvar

/-- **Mechanism-level Corollary 4.4 (`cor: l_p mix`)**: if `sensitivitySet F = lpMixtureSet p c`
with $d > 0$, $m > 0$, $p_j > 0$, $c_j > 0$, then isotropic Gaussian noise achieves
$(\alpha, \varepsilon)$-RDP with minimum expected squared norm over all `S.PosSemidef`. -/
theorem optimal_multivariateGaussian_lpMixtureSet {X : Type*} {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (F : Finset X → EuclideanSpace ℝ (Fin d)) {p c : Fin m → ℝ}
    (hp : ∀ j : Fin m, 0 < p j) (hc : ∀ j : Fin m, 0 < c j)
    (hF : sensitivitySet F = lpMixtureSet (d := d) p c) {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    let b₀ := Real.sqrt (α / (2 * ε))
    let σ₀ := b₀ * Real.sqrt (sSup ((fun s ↦ ‖s‖ ^ 2) '' sensitivitySet F))
    IsRenyiDP (fun D ↦ multivariateGaussian (F D) ((σ₀ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      α ε ∧
    (∀ S : Matrix (Fin d) (Fin d) ℝ, S.PosSemidef →
      IsRenyiDP (fun D ↦ multivariateGaussian (F D) S) α ε →
      ∫ x, ‖x‖ ^ 2 ∂(multivariateGaussian 0 ((σ₀ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤
        ∫ x, ‖x‖ ^ 2 ∂(multivariateGaussian 0 S)) := by
  have hne : (sensitivitySet F).Nonempty := hF ▸ nonempty_lpMixtureSet hp (fun j ↦ (hc j).le)
  have hbdd : Bornology.IsBounded (sensitivitySet F) := hF ▸ isBounded_lpMixtureSet hm hp
  have hSign : IsSignInvariant (sensitivitySet F) := hF ▸ isSignInvariant_lpMixtureSet p c
  have hPerm : IsPermInvariant (sensitivitySet F) := hF ▸ isPermInvariant_lpMixtureSet p c
  exact optimal_multivariateGaussian_sign_perm_invariant hd F hne hbdd hSign hPerm hα hε

/-- **Mechanism-level Theorem 4.5 (`thm: cube`)**: if `sensitivitySet F = hypercubeSet U V`
with $V_l \ge 0$, then the anisotropic covariance `S_opt = covMatrix U σ_opt` achieves
$(\alpha, \varepsilon)$-RDP and minimizes $\mathbb{E}[\|e\|_2^2]$ over all `S.PosSemidef`
satisfying $(\alpha, \varepsilon)$-RDP. -/
theorem optimal_multivariateGaussian_hypercubeSet {X : Type*} {d : ℕ}
    (F : Finset X → EuclideanSpace ℝ (Fin d))
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {V : Fin d → ℝ} (hV : ∀ l : Fin d, 0 ≤ V l)
    (hF : sensitivitySet F = hypercubeSet U V) {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    let b₀ := Real.sqrt (α / (2 * ε))
    let σ_opt : Fin d → ℝ := fun l ↦ b₀ * Real.sqrt (V l * ∑ j : Fin d, V j)
    let S_opt := covMatrix U σ_opt
    IsRenyiDP (fun D ↦ multivariateGaussian (F D) S_opt) α ε ∧
    (∀ S : Matrix (Fin d) (Fin d) ℝ, S.PosSemidef →
      IsRenyiDP (fun D ↦ multivariateGaussian (F D) S) α ε →
      ∫ x, ‖x‖ ^ 2 ∂(multivariateGaussian 0 S_opt) ≤ ∫ x, ‖x‖ ^ 2 ∂(multivariateGaussian 0 S)) := by
  intro b₀ σ_opt S_opt
  have hne : (sensitivitySet F).Nonempty := hF ▸ nonempty_hypercubeSet U hV
  have hbdd : Bornology.IsBounded (sensitivitySet F) := hF ▸ isBounded_hypercubeSet U V
  have hopt := optimal_gaussian_variance_hypercubeSet U hV hα hε
  refine ⟨?_, fun S hS hrdp ↦ ?_⟩
  · rw [isRenyiDP_multivariateGaussian_covMatrix_posSemidef_iff F U σ_opt hne hbdd hα hε.le, hF]
    exact ⟨hopt.1, hopt.2.1⟩
  · rcases exists_covMatrix_of_posSemidef hS with ⟨W, σ, rfl⟩
    rw [integral_norm_sq_multivariateGaussian_covMatrix,
      integral_norm_sq_multivariateGaussian_covMatrix]
    have ⟨hσ_orth, hloss⟩ :=
      (isRenyiDP_multivariateGaussian_covMatrix_posSemidef_iff F W σ hne hbdd hα hε.le).mp hrdp
    rw [hF] at hσ_orth hloss
    exact hopt.2.2.2.2 W σ hσ_orth hloss

/-- **Mechanism-level Theorem 4.6 (`thm: hybrid clipping`)**: if
`sensitivitySet F = hybridClippingSet U blockOf c₂` with $c_{2,j} \ge 0$,
then `S_opt = covMatrix U σ_opt` achieves $(\alpha, \varepsilon)$-RDP and minimizes
$\mathbb{E}[\|e\|_2^2]$ over all `S.PosSemidef` satisfying $(\alpha, \varepsilon)$-RDP. -/
theorem optimal_multivariateGaussian_hybridClippingSet {X : Type*} {d m : ℕ}
    (F : Finset X → EuclideanSpace ℝ (Fin d))
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {blockOf : Fin d → Fin m} {c₂ : Fin m → ℝ} (hc₂ : ∀ j : Fin m, 0 ≤ c₂ j)
    (hF : sensitivitySet F = hybridClippingSet U blockOf c₂)
    {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    let b₀ := Real.sqrt (α / (2 * ε))
    let S_sum : ℝ := ∑ k : Fin m, c₂ k * Real.sqrt (blockRank blockOf k : ℝ)
    let σ_opt : Fin d → ℝ := fun l ↦
      b₀ * Real.sqrt (c₂ (blockOf l) * S_sum / Real.sqrt (blockRank blockOf (blockOf l) : ℝ))
    let S_opt := covMatrix U σ_opt
    IsRenyiDP (fun D ↦ multivariateGaussian (F D) S_opt) α ε ∧
    (∀ S : Matrix (Fin d) (Fin d) ℝ, S.PosSemidef →
      IsRenyiDP (fun D ↦ multivariateGaussian (F D) S) α ε →
      ∫ x, ‖x‖ ^ 2 ∂(multivariateGaussian 0 S_opt) ≤ ∫ x, ‖x‖ ^ 2 ∂(multivariateGaussian 0 S)) := by
  intro b₀ S_sum σ_opt S_opt
  have hne : (sensitivitySet F).Nonempty := hF ▸ nonempty_hybridClippingSet U blockOf c₂
  have hbdd : Bornology.IsBounded (sensitivitySet F) :=
    hF ▸ isBounded_hybridClippingSet U blockOf c₂
  have hopt := optimal_gaussian_variance_hybridClippingSet U blockOf hc₂ hα hε
  refine ⟨?_, fun S hS hrdp ↦ ?_⟩
  · rw [isRenyiDP_multivariateGaussian_covMatrix_posSemidef_iff F U σ_opt hne hbdd hα hε.le, hF]
    exact ⟨hopt.1, hopt.2.1⟩
  · rcases exists_covMatrix_of_posSemidef hS with ⟨W, σ, rfl⟩
    rw [integral_norm_sq_multivariateGaussian_covMatrix,
      integral_norm_sq_multivariateGaussian_covMatrix]
    have ⟨hσ_orth, hloss⟩ :=
      (isRenyiDP_multivariateGaussian_covMatrix_posSemidef_iff F W σ hne hbdd hα hε.le).mp hrdp
    rw [hF] at hσ_orth hloss
    exact hopt.2.2.2.2 W σ hσ_orth hloss

end CovarianceAndSpectral

end Papers.arxiv_2309_02672
