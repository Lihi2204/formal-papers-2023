module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Emilie Chouzenoux,
   Giorgia Franchini, Salla Latva-Aijo, Dominik Narnhofer, Jean-Christophe Pesquet, Sebastian J.
   Scott, Mahsa Yousefi, "Majorization-Minimization for sparse SVMs", arXiv:2308.16858 (v1),
   https://arxiv.org/abs/2308.16858. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Adam
public import Papers.arxiv_2308_16858.ProblemFormulation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Stochastic Minimization and Hybrid Warm-Up Algorithms for Sparse SVMs

This module formalizes the per-sample sparse-SVM objective and its exact Fréchet gradient, the
stochastic gradient (SG), minibatch SG, Momentum, and Adam training iterations, the algebraic
equivalence between Algorithm 3 and canonical Kingma–Ba `Optimization.adamStep`, and the hybrid
stochastic warm-up plus deterministic tail strategy with its convergence invariance property from
Section 4.3 and Section 4.3.1 of Benfenati et al., *Majorization-Minimization for sparse SVMs*
(`arXiv:2308.16858v1`), under standard Lean axioms.

## Main declarations

- **Per-sample objective & Fréchet gradient**: `designRow`, `inner_designRow_eq`,
  `sampleObjective`, `sampleObjective_eq_inner`, `sampleObjective_eq_explicit`,
  `sum_sampleObjective_eq`, `inv_card_mul_sum_sampleObjective_eq`, `sampleObjective_fin_one`,
  `convexOn_sampleObjective`, `sampleGrad`, `sampleGrad_eq_hingeLoss`,
  `hasGradientAt_sampleObjective`, `gradient_sampleObjective`, `sum_sampleGrad_eq`,
  `sampleGrad_fin_one`, `source_grad_sampleObjective_ne_grad`.
- **Stochastic gradient & minibatch SG**: `sgStep`, `sgIterates`, `minibatchSGStep`,
  `minibatchSGStep_eq_inv_card_smul`, `minibatchSGStep_singleton`, `minibatchSGIterates`,
  `minibatchSGIterates_singleton`.
- **Momentum**: `momentumStep`, `momentumIterates`, `momentumIterates_beta_zero_fst`.
- **Adam & Kingma–Ba equivalence**: `adamStepsize`, `adamStepsize_pos`, `adamAlgStep`,
  `adamAlgIterates`, `adamAlgIterates_secondMoment_nonneg`, `adamAlgTheta`,
  `adamAlgStep_eq_adamStep`, `adamAlgIterates_succ_eq_adamStep`.
- **Hybrid warm-up & convergence invariance**: `hybridIterates`, `tendsto_hybridIterates_iff`,
  `exists_stationary_tendsto_hybridIterates`, `exists_unique_minimizer_tendsto_hybridIterates`.

## Source correspondence

- Section 4.3, Eqs. (41)–(42) & per-sample gradient: `designRow`, `inner_designRow_eq`,
  `sampleObjective`, `sampleObjective_eq_explicit`, `sampleObjective_eq_inner`,
  `sum_sampleObjective_eq`, `sampleGrad`, `sampleGrad_eq_hingeLoss`,
  `hasGradientAt_sampleObjective`, `gradient_sampleObjective`, `sum_sampleGrad_eq`,
  `source_grad_sampleObjective_ne_grad`.
- Section 4.3, Algorithm 1 & Remark 3: `sgStep`, `sgIterates`, `minibatchSGStep`,
  `minibatchSGIterates`, `minibatchSGStep_singleton`, `minibatchSGIterates_singleton`.
- Section 4.3, Algorithm 2: `momentumStep`, `momentumIterates`, `momentumIterates_beta_zero_fst`.
- Section 4.3, Algorithm 3: `adamStepsize`, `adamStepsize_pos`, `adamAlgStep`, `adamAlgIterates`,
  `adamAlgTheta`, `adamAlgStep_eq_adamStep`, `adamAlgIterates_succ_eq_adamStep`.
- Section 4.3.1 & Remark 4: `hybridIterates`, `tendsto_hybridIterates_iff`,
  `exists_stationary_tendsto_hybridIterates`, `exists_unique_minimizer_tendsto_hybridIterates`.

## Mathematical notes

- Section 4.3 (unnumbered display after Eq. (42)): The scalar factor multiplying `L_k` in the
  per-sample gradient `∇ Φ_k(θ)` is `min (2 * (⟪L_k, θ⟫_ℝ - 1)) 0 = -2 * hingeLoss ⟪L_k, θ⟫_ℝ`
  rather than `max (2 * (⟪L_k, θ⟫_ℝ - 1)) 0` (`hasGradientAt_sampleObjective`,
  `source_grad_sampleObjective_ne_grad`).
-/

public section

open Matrix Optimization Set
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2308_16858

/-! ### Per-Sample Objective and Exact Fréchet Gradient -/

section SampleObjectiveAndGradient

/-- The `k`-th row `L_k ∈ EuclideanSpace ℝ (Fin (N + 1))` of the signed design matrix
`designMatrix x y`. -/
def designRow {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (k : Fin K) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 (designMatrix x y k)

/-- Definitional unfolding of `designRow`. -/
theorem designRow_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (k : Fin K) :
    designRow x y k = WithLp.toLp 2 (designMatrix x y k) := by rfl

@[simp, grind =]
theorem designRow_apply_castSucc {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (k : Fin K) (i : Fin N) :
    designRow x y k i.castSucc = y k * x k i := by
  simp [designRow_def]

@[simp, grind =]
theorem designRow_apply_last {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (k : Fin K) :
    designRow x y k (Fin.last N) = y k := by
  simp [designRow_def]

/-- Euclidean inner product `⟪designRow x y k, θ⟫_ℝ` equals the `k`-th coordinate of
`designMatrixCLM x y θ`. -/
theorem inner_designRow_eq {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (k : Fin K) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    ⟪designRow x y k, θ⟫_ℝ = designMatrixCLM x y θ k := by
  rw [designMatrixCLM_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
  rw [Fin.sum_univ_castSucc]
  simp only [designRow_apply_castSucc, designRow_apply_last, thetaBeta_def, thetaW_apply]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · ring

/-- Per-sample sparse-SVM objective
`Φ_k(θ) = sqHingeLoss (designMatrixCLM x y θ k) + extRegFunctional φ η θ`. -/
noncomputable def sampleObjective {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (k : Fin K)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  sqHingeLoss (designMatrixCLM x y θ k) + extRegFunctional φ η θ

/-- Definitional unfolding of `sampleObjective`. -/
theorem sampleObjective_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (k : Fin K) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    sampleObjective x y φ η k θ =
      sqHingeLoss (designMatrixCLM x y θ k) + extRegFunctional φ η θ := by rfl

/-- Row-inner-product representation
`sampleObjective x y φ η k θ = sqHingeLoss ⟪designRow x y k, θ⟫_ℝ + extRegFunctional φ η θ`. -/
theorem sampleObjective_eq_inner {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (k : Fin K)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    sampleObjective x y φ η k θ =
      sqHingeLoss ⟪designRow x y k, θ⟫_ℝ + extRegFunctional φ η θ := by
  rw [sampleObjective_def, inner_designRow_eq]

/-- Split `(w, β)` representation
`sampleObjective x y φ η k θ = sqHingeLoss (y k * (⟪w, x k⟫_ℝ + β)) + regFunctional φ η w`. -/
theorem sampleObjective_eq_explicit {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (k : Fin K)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    sampleObjective x y φ η k θ =
      sqHingeLoss (y k * (⟪thetaW θ, x k⟫_ℝ + thetaBeta θ)) +
        regFunctional φ η (thetaW θ) := by
  rw [sampleObjective_def, designMatrixCLM_apply, extRegFunctional_def]

/-- Summing `sampleObjective` over all `k : Fin K` yields `dataFidelity (designMatrixCLM x y θ)`
plus `K` copies of `extRegFunctional φ η θ`. -/
theorem sum_sampleObjective_eq {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    ∑ k : Fin K, sampleObjective x y φ η k θ =
      dataFidelity (designMatrixCLM x y θ) + (K : ℝ) * extRegFunctional φ η θ := by
  simp [sampleObjective_def, dataFidelity_def, Finset.sum_add_distrib]

/-- Empirical mean of `sampleObjective` across a nonempty dataset (`0 < K`). -/
theorem inv_card_mul_sum_sampleObjective_eq {K N : ℕ} (hK : 0 < K)
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    (1 / (K : ℝ)) * ∑ k : Fin K, sampleObjective x y φ η k θ =
      (1 / (K : ℝ)) * dataFidelity (designMatrixCLM x y θ) + extRegFunctional φ η θ := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [sum_sampleObjective_eq, mul_add, ← mul_assoc, one_div_mul_cancel hK0, one_mul]

/-- On a single-sample dataset (`K = 1`), `sampleObjective` coincides with `svmObjective`. -/
theorem sampleObjective_fin_one {N : ℕ} (x : Fin 1 → EuclideanSpace ℝ (Fin N))
    (y : Fin 1 → ℝ) (φ : ℝ → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    sampleObjective x y φ η 0 θ = svmObjective x y φ η θ := by
  have hsum := sum_sampleObjective_eq x y φ η θ
  simpa [svmObjective_def] using hsum

/-- When `φ` is convex on `ℝ` and `0 ≤ η`, `sampleObjective x y φ η k` is convex on
`EuclideanSpace ℝ (Fin (N + 1))`. -/
theorem convexOn_sampleObjective {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {η : ℝ} (hη : 0 ≤ η) (k : Fin K) :
    ConvexOn ℝ Set.univ (sampleObjective x y φ η k) := by
  have hloss : ConvexOn ℝ Set.univ
      (fun θ : EuclideanSpace ℝ (Fin (N + 1)) ↦ sqHingeLoss (designMatrixCLM x y θ k)) := by
    refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only
    rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    exact @convexOn_sqHingeLoss.2 (designMatrixCLM x y θ₁ k) trivial
      (designMatrixCLM x y θ₂ k) trivial a b ha hb hab
  exact hloss.add (convexOn_extRegFunctional hφ hη)

/-- Exact Fréchet gradient of `sampleObjective x y φ η k` at `θ`:
`(min (2 * (⟪designRow x y k, θ⟫_ℝ - 1)) 0) • designRow x y k + extRegGrad φ η θ`. -/
noncomputable def sampleGrad {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (k : Fin K) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  (min (2 * (⟪designRow x y k, θ⟫_ℝ - 1)) 0) • designRow x y k + extRegGrad φ η θ

/-- Definitional unfolding of `sampleGrad`. -/
theorem sampleGrad_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (k : Fin K) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    sampleGrad x y φ η k θ =
      (min (2 * (⟪designRow x y k, θ⟫_ℝ - 1)) 0) • designRow x y k + extRegGrad φ η θ := by rfl

/-- Representation of `sampleGrad` in terms of `hingeLoss`:
`(-2 * hingeLoss ⟪designRow x y k, θ⟫_ℝ) • designRow x y k + extRegGrad φ η θ`. -/
theorem sampleGrad_eq_hingeLoss {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (k : Fin K)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    sampleGrad x y φ η k θ =
      (-2 * hingeLoss ⟪designRow x y k, θ⟫_ℝ) • designRow x y k + extRegGrad φ η θ := by
  rw [sampleGrad_def, ← deriv_sqHingeLoss_eq_min, deriv_sqHingeLoss]

/-- Exact Fréchet gradient of `sampleObjective x y φ η k` whenever `φ` is differentiable on `ℝ`. -/
theorem hasGradientAt_sampleObjective {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (η : ℝ) (k : Fin K)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    HasGradientAt (sampleObjective x y φ η k) (sampleGrad x y φ η k θ) θ := by
  let u := designRow x y k
  let l : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) u
  have hd : HasDerivAt sqHingeLoss (min (2 * (⟪u, θ⟫_ℝ - 1)) 0) ⟪u, θ⟫_ℝ := by
    rw [← deriv_sqHingeLoss_eq_min, deriv_sqHingeLoss]
    exact hasDerivAt_sqHingeLoss ⟪u, θ⟫_ℝ
  have hloss : HasFDerivAt (fun ϑ : EuclideanSpace ℝ (Fin (N + 1)) ↦ sqHingeLoss ⟪u, ϑ⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1)))
        ((min (2 * (⟪u, θ⟫_ℝ - 1)) 0) • u)) θ := by
    rw [map_smul]
    exact hd.comp_hasFDerivAt θ l.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hloss.add
    (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_extRegFunctional hφ η θ)) using 1
  · ext ϑ
    exact sampleObjective_eq_inner x y φ η k ϑ
  · rw [sampleGrad_def, map_add]

/-- Explicit `gradient` identity for `sampleObjective x y φ η k`. -/
theorem gradient_sampleObjective {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (η : ℝ) (k : Fin K)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    gradient (sampleObjective x y φ η k) θ = sampleGrad x y φ η k θ := by
  exact (hasGradientAt_sampleObjective x y hφ η k θ).gradient

/-- Summing `sampleGrad` over all `k : Fin K` yields `Lᵀ (dataFidelityGrad (L θ))` plus `K`
copies of `extRegGrad φ η θ`. -/
theorem sum_sampleGrad_eq {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    ∑ k : Fin K, sampleGrad x y φ η k θ =
      ((designMatrix x y)ᵀ).toEuclideanLin.toContinuousLinearMap
        (dataFidelityGrad (designMatrixCLM x y θ)) + (K : ℝ) • extRegGrad φ η θ := by
  simp only [sampleGrad_def, inner_designRow_eq, ← dataFidelityGrad_apply, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ K (extRegGrad φ η θ)]
  congr 1
  ext j
  change (WithLp.ofLp (∑ k : Fin K, dataFidelityGrad (designMatrixCLM x y θ) k •
      designRow x y k)) j =
    (((designMatrix x y)ᵀ).toEuclideanLin (dataFidelityGrad (designMatrixCLM x y θ))) j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, designRow_def, WithLp.ofLp_toLp, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- On a single-sample dataset (`K = 1`), `sampleGrad` coincides with `svmGrad`. -/
theorem sampleGrad_fin_one {N : ℕ} (x : Fin 1 → EuclideanSpace ℝ (Fin N)) (y : Fin 1 → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    sampleGrad x y φ η 0 θ = svmGrad x y φ η θ := by
  have hsum := sum_sampleGrad_eq x y φ η θ
  simpa [svmGrad_def] using hsum

/-- Counterexample at `K = 1`, `N = 1`, `x = 0`, `y = fun _ ↦ 1`, `φ = 0`, `η = 0`, `θ = 0`:
the expression `(max (2 * (⟪designRow x y 0, θ⟫_ℝ - 1)) 0) • designRow x y 0 + extRegGrad φ η θ`
evaluates to `0`, whereas the true gradient `sampleGrad` has bias coordinate `-2` and `0` is not a
gradient of `sampleObjective` at `0`. -/
theorem source_grad_sampleObjective_ne_grad :
    (max (2 * (⟪designRow (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) (fun _ ↦ 1) 0,
        (0 : EuclideanSpace ℝ (Fin 2))⟫_ℝ - 1)) 0) •
        designRow (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) (fun _ ↦ 1) 0 +
      extRegGrad (0 : ℝ → ℝ) 0 (0 : EuclideanSpace ℝ (Fin 2)) = 0 ∧
    sampleGrad (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) (fun _ ↦ 1) (0 : ℝ → ℝ) 0 0 0
        (Fin.last 1) = -2 ∧
    ¬ HasGradientAt
        (sampleObjective (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) (fun _ ↦ 1) (0 : ℝ → ℝ) 0 0)
        0 0 := by
  have hext0 : extRegGrad (0 : ℝ → ℝ) 0 (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext j
    induction j using Fin.lastCases with
    | last => exact extRegGrad_apply_last (0 : ℝ → ℝ) 0 0
    | cast i =>
      rw [extRegGrad_apply_castSucc]
      simp
  have hbias : sampleGrad (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) (fun _ ↦ 1) (0 : ℝ → ℝ) 0 0 0
      (Fin.last 1) = -2 := by
    rw [sampleGrad_def, inner_zero_right, PiLp.add_apply, PiLp.smul_apply, designRow_apply_last,
      extRegGrad_apply_last]
    norm_num
  refine ⟨by simp [hext0], hbias, fun h0 ↦ ?_⟩
  have htrue := hasGradientAt_sampleObjective (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) (fun _ ↦ 1)
    isPotential_zero.differentiable 0 0 0
  have heq := htrue.unique h0
  have hlast := congr_fun (congr_arg WithLp.ofLp heq) (Fin.last 1)
  rw [hbias] at hlast
  norm_num at hlast

end SampleObjectiveAndGradient

/-! ### Stochastic Gradient and Minibatch Stochastic Gradient -/

section StochasticGradient

/-- Single constant-stepsize stochastic gradient (SG) update `θ - α • sampleGrad x y φ η k θ`
using sample index `k : Fin K`. -/
noncomputable def sgStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α : ℝ) (k : Fin K)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) : EuclideanSpace ℝ (Fin (N + 1)) :=
  θ - α • sampleGrad x y φ η k θ

/-- Definitional unfolding of `sgStep`. -/
theorem sgStep_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α : ℝ) (k : Fin K) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    sgStep x y φ η α k θ = θ - α • sampleGrad x y φ η k θ := by rfl

/-- Stochastic gradient iterate sequence from initial point `θ₀` along sample schedule
`κ : ℕ → Fin K`. -/
noncomputable def sgIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α : ℝ) (κ : ℕ → Fin K)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) : ℕ → EuclideanSpace ℝ (Fin (N + 1)) :=
  Nat.rec θ₀ (fun n θ ↦ sgStep x y φ η α (κ n) θ)

/-- Definitional unfolding of `sgIterates`. -/
theorem sgIterates_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α : ℝ) (κ : ℕ → Fin K) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    sgIterates x y φ η α κ θ₀ = Nat.rec θ₀ (fun n θ ↦ sgStep x y φ η α (κ n) θ) := by rfl

@[simp, grind =]
theorem sgIterates_zero {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α : ℝ) (κ : ℕ → Fin K) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    sgIterates x y φ η α κ θ₀ 0 = θ₀ := by rfl

@[simp, grind =]
theorem sgIterates_succ {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α : ℝ) (κ : ℕ → Fin K) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    sgIterates x y φ η α κ θ₀ (n + 1) =
      sgStep x y φ η α (κ n) (sgIterates x y φ η α κ θ₀ n) := by rfl

/-- Single minibatch stochastic gradient update over `B : Finset (Fin K)`:
`θ - (α / B.card) • ∑ i ∈ B, sampleGrad x y φ η i θ` (leaving `θ` unchanged when `B = ∅`). -/
noncomputable def minibatchSGStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α : ℝ) (B : Finset (Fin K))
    (θ : EuclideanSpace ℝ (Fin (N + 1))) : EuclideanSpace ℝ (Fin (N + 1)) :=
  θ - (α / (B.card : ℝ)) • ∑ i ∈ B, sampleGrad x y φ η i θ

/-- Definitional unfolding of `minibatchSGStep`. -/
theorem minibatchSGStep_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α : ℝ) (B : Finset (Fin K)) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    minibatchSGStep x y φ η α B θ =
      θ - (α / (B.card : ℝ)) • ∑ i ∈ B, sampleGrad x y φ η i θ := by rfl

@[simp, grind =]
theorem minibatchSGStep_empty {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    minibatchSGStep x y φ η α ∅ θ = θ := by
  simp [minibatchSGStep_def]

/-- Equivalent factored form `θ - α • ((B.card : ℝ)⁻¹ • ∑ i ∈ B, sampleGrad x y φ η i θ)`. -/
theorem minibatchSGStep_eq_inv_card_smul {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α : ℝ) (B : Finset (Fin K))
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    minibatchSGStep x y φ η α B θ =
      θ - α • ((B.card : ℝ)⁻¹ • ∑ i ∈ B, sampleGrad x y φ η i θ) := by
  rw [minibatchSGStep_def, div_eq_mul_inv, mul_smul]

/-- On a singleton minibatch `{k}`, `minibatchSGStep` reduces to `sgStep`. -/
theorem minibatchSGStep_singleton {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α : ℝ) (k : Fin K)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    minibatchSGStep x y φ η α {k} θ = sgStep x y φ η α k θ := by
  simp [minibatchSGStep_def, sgStep_def]

/-- Minibatch stochastic gradient iterate sequence from initial point `θ₀` along minibatch
schedule `ℬ : ℕ → Finset (Fin K)`. -/
noncomputable def minibatchSGIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α : ℝ) (ℬ : ℕ → Finset (Fin K))
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) : ℕ → EuclideanSpace ℝ (Fin (N + 1)) :=
  Nat.rec θ₀ (fun n θ ↦ minibatchSGStep x y φ η α (ℬ n) θ)

/-- Definitional unfolding of `minibatchSGIterates`. -/
theorem minibatchSGIterates_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α : ℝ) (ℬ : ℕ → Finset (Fin K))
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    minibatchSGIterates x y φ η α ℬ θ₀ =
      Nat.rec θ₀ (fun n θ ↦ minibatchSGStep x y φ η α (ℬ n) θ) := by rfl

@[simp, grind =]
theorem minibatchSGIterates_zero {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α : ℝ) (ℬ : ℕ → Finset (Fin K))
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    minibatchSGIterates x y φ η α ℬ θ₀ 0 = θ₀ := by rfl

@[simp, grind =]
theorem minibatchSGIterates_succ {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α : ℝ) (ℬ : ℕ → Finset (Fin K))
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    minibatchSGIterates x y φ η α ℬ θ₀ (n + 1) =
      minibatchSGStep x y φ η α (ℬ n) (minibatchSGIterates x y φ η α ℬ θ₀ n) := by rfl

/-- Along singleton minibatches `fun n ↦ {κ n}`, `minibatchSGIterates` equals `sgIterates`. -/
theorem minibatchSGIterates_singleton {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α : ℝ) (κ : ℕ → Fin K)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    minibatchSGIterates x y φ η α (fun n ↦ {κ n}) θ₀ = sgIterates x y φ η α κ θ₀ := by
  ext n : 1
  induction n with
  | zero => simp
  | succ n ih => simp [ih, minibatchSGStep_singleton]

end StochasticGradient

/-! ### Stochastic Heavy-Ball Momentum -/

section Momentum

/-- Single stochastic Momentum transition on a parameter-velocity pair
`p = (θ, m) : EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1))`:
updates `m' = β • m + sampleGrad x y φ η k θ` and `θ' = θ - α • m'`. -/
noncomputable def momentumStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α β : ℝ) (k : Fin K)
    (p : EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1))) :
    EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1)) :=
  let m' := β • p.2 + sampleGrad x y φ η k p.1
  (p.1 - α • m', m')

/-- Definitional unfolding of `momentumStep`. -/
theorem momentumStep_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α β : ℝ) (k : Fin K)
    (p : EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1))) :
    momentumStep x y φ η α β k p =
      (p.1 - α • (β • p.2 + sampleGrad x y φ η k p.1),
        β • p.2 + sampleGrad x y φ η k p.1) := by rfl

@[simp, grind =]
theorem momentumStep_fst {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α β : ℝ) (k : Fin K)
    (p : EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1))) :
    (momentumStep x y φ η α β k p).1 = p.1 - α • (β • p.2 + sampleGrad x y φ η k p.1) := by rfl

@[simp, grind =]
theorem momentumStep_snd {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α β : ℝ) (k : Fin K)
    (p : EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1))) :
    (momentumStep x y φ η α β k p).2 = β • p.2 + sampleGrad x y φ η k p.1 := by rfl

/-- Stochastic Momentum trajectory `(θ^{(n)}, m^{(n)})` initialized at `(θ₀, 0)` along sample
schedule `κ : ℕ → Fin K`. -/
noncomputable def momentumIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α β : ℝ) (κ : ℕ → Fin K)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    ℕ → EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1)) :=
  Nat.rec (θ₀, 0) (fun n p ↦ momentumStep x y φ η α β (κ n) p)

/-- Definitional unfolding of `momentumIterates`. -/
theorem momentumIterates_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α β : ℝ) (κ : ℕ → Fin K)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    momentumIterates x y φ η α β κ θ₀ =
      Nat.rec (θ₀, 0) (fun n p ↦ momentumStep x y φ η α β (κ n) p) := by rfl

@[simp, grind =]
theorem momentumIterates_zero {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α β : ℝ) (κ : ℕ → Fin K)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    momentumIterates x y φ η α β κ θ₀ 0 = (θ₀, 0) := by rfl

@[simp, grind =]
theorem momentumIterates_succ {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α β : ℝ) (κ : ℕ → Fin K)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    momentumIterates x y φ η α β κ θ₀ (n + 1) =
      momentumStep x y φ η α β (κ n) (momentumIterates x y φ η α β κ θ₀ n) := by rfl

/-- With zero momentum coefficient `β = 0`, the parameter component of `momentumIterates` reduces
identically to `sgIterates`. -/
theorem momentumIterates_beta_zero_fst {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α : ℝ) (κ : ℕ → Fin K)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    (momentumIterates x y φ η α 0 κ θ₀ n).1 = sgIterates x y φ η α κ θ₀ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, sgStep_def]

end Momentum

/-! ### Stochastic Adam and Exact Kingma–Ba Algebraic Equivalence -/

section AdamAlgorithm

/-- Bias-corrected effective Adam stepsize `α * Real.sqrt (1 - β₂ ^ n) / (1 - β₁ ^ n)` at step
`n : ℕ` (meaningful for `1 ≤ n` and `β₁, β₂ ∈ [0, 1)`). -/
noncomputable def adamStepsize (α β₁ β₂ : ℝ) (n : ℕ) : ℝ :=
  α * Real.sqrt (1 - β₂ ^ n) / (1 - β₁ ^ n)

/-- Definitional unfolding of `adamStepsize`. -/
theorem adamStepsize_def (α β₁ β₂ : ℝ) (n : ℕ) :
    adamStepsize α β₁ β₂ n = α * Real.sqrt (1 - β₂ ^ n) / (1 - β₁ ^ n) := by rfl

/-- Strict positivity of `adamStepsize α β₁ β₂ n` when `0 < α`, `β₁, β₂ ∈ [0, 1)`, and `n ≠ 0`. -/
theorem adamStepsize_pos {α β₁ β₂ : ℝ} (hα : 0 < α) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) {n : ℕ} (hn : n ≠ 0) :
    0 < adamStepsize α β₁ β₂ n := by
  rw [adamStepsize_def]
  have hb1 : 0 < 1 - β₁ ^ n := sub_pos.mpr (pow_lt_one₀ hβ₁0 hβ₁1 hn)
  have hb2 : 0 < 1 - β₂ ^ n := sub_pos.mpr (pow_lt_one₀ hβ₂0 hβ₂1 hn)
  exact div_pos (mul_pos hα (Real.sqrt_pos.mpr hb2)) hb1

/-- Single stochastic Adam transition on `Optimization.AdamState (Fin (N + 1))` using the
unnormalized moment accumulators and `adamStepsize` at `t = st.step + 1`. -/
noncomputable def adamAlgStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α β₁ β₂ εHat : ℝ) (k : Fin K)
    (st : Optimization.AdamState (Fin (N + 1))) :
    Optimization.AdamState (Fin (N + 1)) :=
  let t := st.step + 1
  let g : Fin (N + 1) → ℝ := WithLp.ofLp (sampleGrad x y φ η k (WithLp.toLp 2 st.params))
  let m : Fin (N + 1) → ℝ := fun i ↦ β₁ * st.firstMoment i + (1 - β₁) * g i
  let v : Fin (N + 1) → ℝ := fun i ↦ β₂ * st.secondMoment i + (1 - β₂) * (g i * g i)
  let αt := adamStepsize α β₁ β₂ t
  { step := t
    params := fun i ↦ st.params i - αt * (m i / (Real.sqrt (v i) + εHat))
    firstMoment := m
    secondMoment := v }

/-- Definitional unfolding of `adamAlgStep`. -/
theorem adamAlgStep_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α β₁ β₂ εHat : ℝ) (k : Fin K)
    (st : Optimization.AdamState (Fin (N + 1))) :
    adamAlgStep x y φ η α β₁ β₂ εHat k st =
      let t := st.step + 1
      let g : Fin (N + 1) → ℝ := WithLp.ofLp (sampleGrad x y φ η k (WithLp.toLp 2 st.params))
      let m : Fin (N + 1) → ℝ := fun i ↦ β₁ * st.firstMoment i + (1 - β₁) * g i
      let v : Fin (N + 1) → ℝ := fun i ↦ β₂ * st.secondMoment i + (1 - β₂) * (g i * g i)
      let αt := adamStepsize α β₁ β₂ t
      { step := t
        params := fun i ↦ st.params i - αt * (m i / (Real.sqrt (v i) + εHat))
        firstMoment := m
        secondMoment := v } := by rfl

@[simp, grind =]
theorem adamAlgStep_step {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α β₁ β₂ εHat : ℝ) (k : Fin K)
    (st : Optimization.AdamState (Fin (N + 1))) :
    (adamAlgStep x y φ η α β₁ β₂ εHat k st).step = st.step + 1 := by rfl

@[simp, grind =]
theorem adamAlgStep_firstMoment {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α β₁ β₂ εHat : ℝ) (k : Fin K)
    (st : Optimization.AdamState (Fin (N + 1))) (i : Fin (N + 1)) :
    (adamAlgStep x y φ η α β₁ β₂ εHat k st).firstMoment i =
      β₁ * st.firstMoment i +
        (1 - β₁) * sampleGrad x y φ η k (WithLp.toLp 2 st.params) i := by rfl

@[simp, grind =]
theorem adamAlgStep_secondMoment {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α β₁ β₂ εHat : ℝ) (k : Fin K)
    (st : Optimization.AdamState (Fin (N + 1))) (i : Fin (N + 1)) :
    (adamAlgStep x y φ η α β₁ β₂ εHat k st).secondMoment i =
      β₂ * st.secondMoment i +
        (1 - β₂) *
          (sampleGrad x y φ η k (WithLp.toLp 2 st.params) i *
            sampleGrad x y φ η k (WithLp.toLp 2 st.params) i) := by rfl

@[simp, grind =]
theorem adamAlgStep_params {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α β₁ β₂ εHat : ℝ) (k : Fin K)
    (st : Optimization.AdamState (Fin (N + 1))) (i : Fin (N + 1)) :
    (adamAlgStep x y φ η α β₁ β₂ εHat k st).params i =
      st.params i - adamStepsize α β₁ β₂ (st.step + 1) *
        ((adamAlgStep x y φ η α β₁ β₂ εHat k st).firstMoment i /
          (Real.sqrt ((adamAlgStep x y φ η α β₁ β₂ εHat k st).secondMoment i) + εHat)) := by rfl

/-- Stochastic Adam state trajectory initialized at `Optimization.AdamState.init (WithLp.ofLp θ₀)`
along sample schedule `κ : ℕ → Fin K`. -/
noncomputable def adamAlgIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α β₁ β₂ εHat : ℝ) (κ : ℕ → Fin K)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    ℕ → Optimization.AdamState (Fin (N + 1)) :=
  Nat.rec (Optimization.AdamState.init (WithLp.ofLp θ₀))
    (fun n st ↦ adamAlgStep x y φ η α β₁ β₂ εHat (κ n) st)

/-- Definitional unfolding of `adamAlgIterates`. -/
theorem adamAlgIterates_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α β₁ β₂ εHat : ℝ) (κ : ℕ → Fin K)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    adamAlgIterates x y φ η α β₁ β₂ εHat κ θ₀ =
      Nat.rec (Optimization.AdamState.init (WithLp.ofLp θ₀))
        (fun n st ↦ adamAlgStep x y φ η α β₁ β₂ εHat (κ n) st) := by rfl

@[simp, grind =]
theorem adamAlgIterates_zero {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α β₁ β₂ εHat : ℝ) (κ : ℕ → Fin K)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    adamAlgIterates x y φ η α β₁ β₂ εHat κ θ₀ 0 =
      Optimization.AdamState.init (WithLp.ofLp θ₀) := by rfl

@[simp, grind =]
theorem adamAlgIterates_succ {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α β₁ β₂ εHat : ℝ) (κ : ℕ → Fin K)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    adamAlgIterates x y φ η α β₁ β₂ εHat κ θ₀ (n + 1) =
      adamAlgStep x y φ η α β₁ β₂ εHat (κ n)
        (adamAlgIterates x y φ η α β₁ β₂ εHat κ θ₀ n) := by rfl

@[simp, grind =]
theorem adamAlgIterates_step {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α β₁ β₂ εHat : ℝ) (κ : ℕ → Fin K)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    (adamAlgIterates x y φ η α β₁ β₂ εHat κ θ₀ n).step = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Coordinatewise nonnegativity of the second-moment accumulator along `adamAlgIterates` when
`β₂ ∈ [0, 1]`. -/
theorem adamAlgIterates_secondMoment_nonneg {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α β₁ : ℝ) {β₂ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (εHat : ℝ) (κ : ℕ → Fin K) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ)
    (i : Fin (N + 1)) :
    0 ≤ (adamAlgIterates x y φ η α β₁ β₂ εHat κ θ₀ n).secondMoment i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [adamAlgIterates_succ, adamAlgStep_secondMoment]
    exact add_nonneg (mul_nonneg hβ₂0 ih)
      (mul_nonneg (sub_nonneg.mpr hβ₂1) (mul_self_nonneg _))

/-- Euclidean parameter trajectory `θ^{(n)} ∈ EuclideanSpace ℝ (Fin (N + 1))` extracted from
`adamAlgIterates`. -/
noncomputable def adamAlgTheta {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α β₁ β₂ εHat : ℝ) (κ : ℕ → Fin K)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 (adamAlgIterates x y φ η α β₁ β₂ εHat κ θ₀ n).params

/-- Definitional unfolding of `adamAlgTheta`. -/
theorem adamAlgTheta_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α β₁ β₂ εHat : ℝ) (κ : ℕ → Fin K)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    adamAlgTheta x y φ η α β₁ β₂ εHat κ θ₀ n =
      WithLp.toLp 2 (adamAlgIterates x y φ η α β₁ β₂ εHat κ θ₀ n).params := by rfl

@[simp, grind =]
theorem adamAlgTheta_zero {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α β₁ β₂ εHat : ℝ) (κ : ℕ → Fin K)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    adamAlgTheta x y φ η α β₁ β₂ εHat κ θ₀ 0 = θ₀ := by
  simp [adamAlgTheta_def]

/-- Exact Kingma–Ba algebraic equivalence: for `β₁, β₂ ∈ [0, 1)` and nonnegative `st.secondMoment`,
`adamAlgStep` with stabilization `εHat` is identically equal to canonical `Optimization.adamStep`
with bias-rescaled stabilization `eps = εHat / Real.sqrt (1 - β₂ ^ (st.step + 1))`. -/
theorem adamAlgStep_eq_adamStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α : ℝ) {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (εHat : ℝ) (k : Fin K)
    (st : Optimization.AdamState (Fin (N + 1))) (hv : ∀ i, 0 ≤ st.secondMoment i) :
    adamAlgStep x y φ η α β₁ β₂ εHat k st =
      Optimization.adamStep
        { lr := α
          beta1 := β₁
          beta2 := β₂
          eps := εHat / Real.sqrt (1 - β₂ ^ (st.step + 1)) }
        st (WithLp.ofLp (sampleGrad x y φ η k (WithLp.toLp 2 st.params))) := by
  ext i
  · rfl
  · rw [adamAlgStep_params, Optimization.adamStep_params]
    simp only [adamAlgStep_firstMoment, adamAlgStep_secondMoment, adamStepsize_def]
    set g := sampleGrad x y φ η k (WithLp.toLp 2 st.params) i
    set m := β₁ * st.firstMoment i + (1 - β₁) * g
    set v := β₂ * st.secondMoment i + (1 - β₂) * g ^ 2
    have hv_eq : β₂ * st.secondMoment i + (1 - β₂) * (g * g) = v := by
      simp [v, sq]
    rw [hv_eq]
    have hb1_ne : 1 - β₁ ^ (st.step + 1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hβ₁0 hβ₁1 (Nat.succ_ne_zero st.step))).ne'
    have hb2_pos : 0 < 1 - β₂ ^ (st.step + 1) :=
      sub_pos.mpr (pow_lt_one₀ hβ₂0 hβ₂1 (Nat.succ_ne_zero st.step))
    have hs_ne : Real.sqrt (1 - β₂ ^ (st.step + 1)) ≠ 0 := (Real.sqrt_pos.mpr hb2_pos).ne'
    have hv_nonneg : 0 ≤ v :=
      add_nonneg (mul_nonneg hβ₂0 (hv i)) (mul_nonneg (sub_nonneg.mpr hβ₂1.le) (sq_nonneg g))
    rw [Real.sqrt_div hv_nonneg (1 - β₂ ^ (st.step + 1)), ← add_div]
    by_cases hden : Real.sqrt v + εHat = 0
    · simp [hden]
    · congr 1
      field_simp [hb1_ne, hs_ne, hden]
  · rfl
  · rw [adamAlgStep_secondMoment, Optimization.adamStep_secondMoment]
    ring

/-- Trajectory-step corollary of `adamAlgStep_eq_adamStep`: along `adamAlgIterates` from
`Optimization.AdamState.init`, nonnegativity of `secondMoment` holds automatically at every step
`n : ℕ` whenever `β₁, β₂ ∈ [0, 1)`. -/
theorem adamAlgIterates_succ_eq_adamStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α : ℝ) {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (εHat : ℝ) (κ : ℕ → Fin K)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    adamAlgIterates x y φ η α β₁ β₂ εHat κ θ₀ (n + 1) =
      Optimization.adamStep
        { lr := α
          beta1 := β₁
          beta2 := β₂
          eps := εHat / Real.sqrt (1 - β₂ ^ (n + 1)) }
        (adamAlgIterates x y φ η α β₁ β₂ εHat κ θ₀ n)
        (WithLp.ofLp
          (sampleGrad x y φ η (κ n) (adamAlgTheta x y φ η α β₁ β₂ εHat κ θ₀ n))) := by
  rw [adamAlgIterates_succ,
    adamAlgStep_eq_adamStep x y φ η α hβ₁0 hβ₁1 hβ₂0 hβ₂1 εHat (κ n) _
      (adamAlgIterates_secondMoment_nonneg x y φ η α β₁ hβ₂0 hβ₂1.le εHat κ θ₀ n),
    adamAlgIterates_step, adamAlgTheta_def]

end AdamAlgorithm

/-! ### Hybrid Warm-Up Strategy and Asymptotic Convergence Invariance -/

section HybridApproach

/-- Hybrid optimization trajectory running a warm-up sequence `warmupIter` for `n < ι` and
switching at step `ι` to the deterministic trajectory `detIter (warmupIter ι) (n - ι)`. -/
def hybridIterates {E : Type*} (warmupIter : ℕ → E) (detIter : E → ℕ → E) (ι n : ℕ) : E :=
  if n < ι then warmupIter n else detIter (warmupIter ι) (n - ι)

/-- Definitional unfolding of `hybridIterates`. -/
theorem hybridIterates_def {E : Type*} (warmupIter : ℕ → E) (detIter : E → ℕ → E) (ι n : ℕ) :
    hybridIterates warmupIter detIter ι n =
      if n < ι then warmupIter n else detIter (warmupIter ι) (n - ι) := by rfl

/-- During the warm-up phase `n < ι`, `hybridIterates` agrees with `warmupIter n`. -/
theorem hybridIterates_of_lt {E : Type*} (warmupIter : ℕ → E) (detIter : E → ℕ → E) {ι n : ℕ}
    (hn : n < ι) :
    hybridIterates warmupIter detIter ι n = warmupIter n := by
  simp [hybridIterates_def, hn]

/-- After the warm-up phase (`ι ≤ n`), `hybridIterates` agrees with
`detIter (warmupIter ι) (n - ι)`. -/
theorem hybridIterates_of_le {E : Type*} (warmupIter : ℕ → E) (detIter : E → ℕ → E) {ι n : ℕ}
    (hn : ι ≤ n) :
    hybridIterates warmupIter detIter ι n = detIter (warmupIter ι) (n - ι) := by
  simp [hybridIterates_def, not_lt.mpr hn]

@[simp, grind =]
theorem hybridIterates_at_warmup {E : Type*} (warmupIter : ℕ → E) (detIter : E → ℕ → E) (ι : ℕ)
    (h0 : detIter (warmupIter ι) 0 = warmupIter ι) :
    hybridIterates warmupIter detIter ι ι = warmupIter ι := by
  simp [hybridIterates_def, h0]

@[simp, grind =]
theorem hybridIterates_add {E : Type*} (warmupIter : ℕ → E) (detIter : E → ℕ → E) (ι m : ℕ) :
    hybridIterates warmupIter detIter ι (ι + m) = detIter (warmupIter ι) m := by
  have h : ¬ ι + m < ι := by omega
  simp [hybridIterates_def, h]

/-- Asymptotic convergence invariance of the hybrid warm-up strategy: on any topological space `E`,
`hybridIterates warmupIter detIter ι` converges to `θ_star` if and only if the deterministic tail
`detIter (warmupIter ι)` initialized at `warmupIter ι` converges to `θ_star`. -/
theorem tendsto_hybridIterates_iff {E : Type*} [TopologicalSpace E] (warmupIter : ℕ → E)
    (detIter : E → ℕ → E) (ι : ℕ) (θ_star : E) :
    Filter.Tendsto (hybridIterates warmupIter detIter ι) Filter.atTop (nhds θ_star) ↔
      Filter.Tendsto (detIter (warmupIter ι)) Filter.atTop (nhds θ_star) := by
  rw [← Filter.tendsto_add_atTop_iff_nat ι]
  have hshift : (fun m ↦ hybridIterates warmupIter detIter ι (m + ι)) =
      detIter (warmupIter ι) := by
    ext m
    rw [Nat.add_comm, hybridIterates_add]
  rw [hshift]

/-- Stationary-point convergence transfer for hybrid training: if `detIter θ₀` converges from
every initial iterate `θ₀` to a stationary point of `svmObjective`, then for every warm-up
sequence `warmupIter` (including SG, minibatch SG, Momentum, or Adam) and every warm-up horizon
`ι : ℕ`, `hybridIterates warmupIter detIter ι` converges to a stationary point of `svmObjective`. -/
theorem exists_stationary_tendsto_hybridIterates {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ)
    (warmupIter : ℕ → EuclideanSpace ℝ (Fin (N + 1)))
    (detIter : EuclideanSpace ℝ (Fin (N + 1)) → ℕ → EuclideanSpace ℝ (Fin (N + 1)))
    (hdet : ∀ θ₀, ∃ θ_star,
      Filter.Tendsto (detIter θ₀) Filter.atTop (nhds θ_star) ∧ svmGrad x y φ η θ_star = 0)
    (ι : ℕ) :
    ∃ θ_star,
      Filter.Tendsto (hybridIterates warmupIter detIter ι) Filter.atTop (nhds θ_star) ∧
        svmGrad x y φ η θ_star = 0 := by
  obtain ⟨θ_star, hlim, hstat⟩ := hdet (warmupIter ι)
  exact ⟨θ_star, (tendsto_hybridIterates_iff warmupIter detIter ι θ_star).mpr hlim, hstat⟩

/-- Unique-minimizer convergence transfer for hybrid training: if `svmObjective` admits a unique
global minimizer `θ_star` to which `detIter θ₀` converges from every initial iterate `θ₀`, then
`hybridIterates warmupIter detIter ι` converges to `θ_star` for every warm-up sequence
`warmupIter` and warm-up horizon `ι : ℕ`. -/
theorem exists_unique_minimizer_tendsto_hybridIterates {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ)
    (warmupIter : ℕ → EuclideanSpace ℝ (Fin (N + 1)))
    (detIter : EuclideanSpace ℝ (Fin (N + 1)) → ℕ → EuclideanSpace ℝ (Fin (N + 1)))
    (hdet : ∃ θ_star, IsMinOn (svmObjective x y φ η) Set.univ θ_star ∧
      (∀ θ, IsMinOn (svmObjective x y φ η) Set.univ θ → θ = θ_star) ∧
      ∀ θ₀, Filter.Tendsto (detIter θ₀) Filter.atTop (nhds θ_star))
    (ι : ℕ) :
    ∃ θ_star, IsMinOn (svmObjective x y φ η) Set.univ θ_star ∧
      (∀ θ, IsMinOn (svmObjective x y φ η) Set.univ θ → θ = θ_star) ∧
      Filter.Tendsto (hybridIterates warmupIter detIter ι) Filter.atTop (nhds θ_star) := by
  obtain ⟨θ_star, hmin, huniq, hlim⟩ := hdet
  exact ⟨θ_star, hmin, huniq,
    (tendsto_hybridIterates_iff warmupIter detIter ι θ_star).mpr (hlim (warmupIter ι))⟩

end HybridApproach

end Papers.arxiv_2308_16858
