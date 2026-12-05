module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Aretz, Peng Chen, Denise Degen,
   Karen Veroy, "A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian
   Inverse Problems", arXiv:2301.12019, https://arxiv.org/abs/2301.12019. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Algebra.Order.Star.Real

/-!
# Problem Setting for Hyperparameterized Linear Bayesian Inverse Problems

This module formalizes the mathematical setup of Section 2 of
*A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian Inverse Problems*
(`arXiv:2301.12019`):

1. **Weighted inner products, norms, and spectral Rayleigh bounds**: `weightedInner` and
   `weightedNorm` induced by symmetric positive-definite matrices, Cholesky congruence and
   inverse-Cholesky identities, and the prior-precision Rayleigh lower bound in terms of the
   maximum prior eigenvalue.
2. **Prior Gaussian model and hyperparameterized forward map**: `priorInner`, `priorNorm`,
   `priorPdf`, hyperparameter-dependent bounded linear state maps `stateMap θ`, continuity modulus
   `stateBound`, and uniform boundedness `IsUniformlyBoundedForward` over a compact
   hyperparameter set.
3. **Sensor library, correlated noise model, and parameter-to-observable map**: continuous linear
   observation operators `obsOp`, noise covariance matrices `noiseCov` and `scaledNoiseCov`,
   data inner product `dataInner` and norm `dataNorm`, observation continuity constant
   `obsContinuity`, and parameter-to-observable map `paramToObsMap` with matrix representation
   `paramToObsMatrix`.
4. **Gaussian Bayesian posterior**: posterior precision `postPrecision`, posterior covariance
   `postCov`, posterior mean `postMean`, positive definiteness of the posterior covariance, exact
   completion-of-the-square identity, and Bayes' theorem posterior density identification.

## Main declarations

* `Papers.arxiv_2301_12019.weightedInner`, `Papers.arxiv_2301_12019.weightedNorm`
* `Papers.arxiv_2301_12019.priorInner`, `Papers.arxiv_2301_12019.priorNorm`,
  `Papers.arxiv_2301_12019.priorPdf`
* `Papers.arxiv_2301_12019.stateBound`, `Papers.arxiv_2301_12019.IsUniformlyBoundedForward`
* `Papers.arxiv_2301_12019.obsOp`, `Papers.arxiv_2301_12019.noiseCov`,
  `Papers.arxiv_2301_12019.scaledNoiseCov`, `Papers.arxiv_2301_12019.dataInner`,
  `Papers.arxiv_2301_12019.dataNorm`, `Papers.arxiv_2301_12019.obsContinuity`
* `Papers.arxiv_2301_12019.paramToObsMap`, `Papers.arxiv_2301_12019.paramToObsMatrix`,
  `Papers.arxiv_2301_12019.likelihood`
* `Papers.arxiv_2301_12019.postPrecision`, `Papers.arxiv_2301_12019.postCov`,
  `Papers.arxiv_2301_12019.postMean`, `Papers.arxiv_2301_12019.posDef_postPrecision`,
  `Papers.arxiv_2301_12019.posDef_postCov`,
  `Papers.arxiv_2301_12019.posterior_completion_of_square`,
  `Papers.arxiv_2301_12019.posteriorPdf_eq_gaussian`

## Source correspondence

* Section 2, equations `\eqref{def:Bayes:myetasup}`,
  `\eqref{eq:Bayes:priornorm}`, `\eqref{eq:Bayes:noisemodel}`, `\eqref{def:Bayes:mynoiseCov}`,
  `\eqref{eq:Bayes:datanorm}`, `\eqref{def:Bayes:obscont}`, `\eqref{def:Bayes:myparatoobsmap}`,
  `\eqref{eq:posterior}`, `\eqref{eq:posteriormean}`, and `\eqref{eq:posteriorCov}`.

## Formalization Notes

* In `20_problem.tex` (line 43), `\mypriorinner{\myu}{\myv}` is written
  `\myu^T \mypriorCovInv \tilde{\myu}` instead of `\myu^T \mypriorCovInv \myv`.
* In `20_problem.tex` (line 100), the Gaussian likelihood normalization writes
  `\sqrt{2^K \det \Sigma_L}` without `\pi \sigma^2` inside the `K`-th power, and line 113 writes
  `Z(\theta)` over `\mathbb{R}^p` with `d\mu_{\mathrm{pr}}` whereas line 108 omits
  `\sqrt{(2\pi)^M \det \Sigma_{\mathrm{pr}}}`. `likelihood` and `posteriorPdf_eq_gaussian` use the
  normalized Gaussian densities.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2301_12019

/-! ### 1. Matrix-Weighted Inner Products, Norms, and Spectral Rayleigh Bounds -/

section WeightedInner

variable {n : ℕ}

/-- Symmetric bilinear inner product `<u, v>_M := uᵀ M v` induced by a matrix `M`. -/
def weightedInner (M : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) : ℝ :=
  u ⬝ᵥ (M *ᵥ v)

/-- Unfolding lemma for `weightedInner`. -/
theorem weightedInner_def (M : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    weightedInner M u v = u ⬝ᵥ (M *ᵥ v) := rfl

/-- Evaluation lemma for `weightedInner`. -/
@[grind =]
theorem weightedInner_apply (M : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    weightedInner M u v = u ⬝ᵥ (M *ᵥ v) := rfl

/-- Weighted norm `‖u‖_M := √(uᵀ M u)` induced by a matrix `M`. -/
noncomputable def weightedNorm (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : ℝ :=
  Real.sqrt (weightedInner M u u)

/-- Unfolding lemma for `weightedNorm`. -/
theorem weightedNorm_def (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    weightedNorm M u = Real.sqrt (weightedInner M u u) := rfl

/-- Evaluation lemma for `weightedNorm`. -/
@[grind =]
theorem weightedNorm_apply (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    weightedNorm M u = Real.sqrt (u ⬝ᵥ (M *ᵥ u)) := rfl

theorem weightedInner_comm {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (u v : Fin n → ℝ) : weightedInner M u v = weightedInner M v u := by
  have hsym : Mᵀ = M := by simpa using hM.eq
  simp only [weightedInner_apply, dotProduct_comm u, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hsym]

@[simp]
theorem weightedInner_zero_left (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    weightedInner M 0 v = 0 := by
  simp [weightedInner_apply]

@[simp]
theorem weightedInner_zero_right (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    weightedInner M u 0 = 0 := by
  simp [weightedInner_apply]

theorem weightedInner_add_left (M : Matrix (Fin n) (Fin n) ℝ) (u₁ u₂ v : Fin n → ℝ) :
    weightedInner M (u₁ + u₂) v = weightedInner M u₁ v + weightedInner M u₂ v := by
  simp [weightedInner_apply, add_dotProduct]

theorem weightedInner_add_right (M : Matrix (Fin n) (Fin n) ℝ) (u v₁ v₂ : Fin n → ℝ) :
    weightedInner M u (v₁ + v₂) = weightedInner M u v₁ + weightedInner M u v₂ := by
  simp [weightedInner_apply, Matrix.mulVec_add, dotProduct_add]

theorem weightedInner_sub_left (M : Matrix (Fin n) (Fin n) ℝ) (u₁ u₂ v : Fin n → ℝ) :
    weightedInner M (u₁ - u₂) v = weightedInner M u₁ v - weightedInner M u₂ v := by
  simp [weightedInner_apply, sub_dotProduct]

theorem weightedInner_sub_right (M : Matrix (Fin n) (Fin n) ℝ) (u v₁ v₂ : Fin n → ℝ) :
    weightedInner M u (v₁ - v₂) = weightedInner M u v₁ - weightedInner M u v₂ := by
  simp [weightedInner_apply, Matrix.mulVec_sub, dotProduct_sub]

theorem weightedInner_smul_left (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (u v : Fin n → ℝ) :
    weightedInner M (c • u) v = c * weightedInner M u v := by
  simp [weightedInner_apply, smul_dotProduct]

theorem weightedInner_smul_right (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (u v : Fin n → ℝ) :
    weightedInner M u (c • v) = c * weightedInner M u v := by
  simp [weightedInner_apply, Matrix.mulVec_smul, dotProduct_smul]

theorem weightedInner_self_nonneg {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (u : Fin n → ℝ) : 0 ≤ weightedInner M u u := by
  simpa [weightedInner_def] using hM.re_dotProduct_nonneg u

theorem weightedInner_self_pos {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {u : Fin n → ℝ} (hu : u ≠ 0) : 0 < weightedInner M u u := by
  simpa [weightedInner_def] using hM.dotProduct_mulVec_pos hu

theorem weightedNorm_nonneg (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    0 ≤ weightedNorm M u :=
  Real.sqrt_nonneg _

@[simp]
theorem weightedNorm_zero (M : Matrix (Fin n) (Fin n) ℝ) : weightedNorm M 0 = 0 := by
  simp [weightedNorm_apply]

theorem sq_weightedNorm {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (u : Fin n → ℝ) :
    weightedNorm M u ^ 2 = weightedInner M u u :=
  Real.sq_sqrt (weightedInner_self_nonneg hM u)

theorem weightedNorm_pos {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {u : Fin n → ℝ} (hu : u ≠ 0) : 0 < weightedNorm M u :=
  Real.sqrt_pos.mpr (weightedInner_self_pos hM hu)

@[simp]
theorem weightedNorm_eq_zero_iff {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {u : Fin n → ℝ} : weightedNorm M u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ weightedNorm_zero M⟩
  by_contra hu
  exact (weightedNorm_pos hM hu).ne' h

theorem weightedNorm_smul (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (u : Fin n → ℝ) :
    weightedNorm M (c • u) = |c| * weightedNorm M u := by
  rw [weightedNorm_def, weightedInner_smul_left, weightedInner_smul_right,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, weightedNorm_def]

theorem weightedNorm_neg (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    weightedNorm M (-u) = weightedNorm M u := by
  simpa using weightedNorm_smul M (-1) u

/-- Cauchy--Schwarz inequality for positive-definite weighted inner products. -/
theorem weightedInner_le_weightedNorm_mul {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (u v : Fin n → ℝ) : weightedInner M u v ≤ weightedNorm M u * weightedNorm M v := by
  have hcs := hM.star_dotProduct_mulVec_mul_le u v
  simp only [star_trivial, ← sq] at hcs
  have hsq : weightedInner M u v ^ 2 ≤ (weightedNorm M u * weightedNorm M v) ^ 2 := by
    rw [mul_pow, sq_weightedNorm hM.posSemidef u, sq_weightedNorm hM.posSemidef v]
    exact hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (weightedNorm_nonneg M u) (weightedNorm_nonneg M v))

/-- Triangle inequality for positive-definite weighted norms. -/
theorem weightedNorm_add_le {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (u v : Fin n → ℝ) : weightedNorm M (u + v) ≤ weightedNorm M u + weightedNorm M v := by
  have hnonneg : 0 ≤ weightedNorm M u + weightedNorm M v :=
    add_nonneg (weightedNorm_nonneg M u) (weightedNorm_nonneg M v)
  refine le_of_sq_le_sq ?_ hnonneg
  rw [sq_weightedNorm hM.posSemidef (u + v), weightedInner_add_left, weightedInner_add_right,
    weightedInner_add_right, weightedInner_comm hM.1 v u]
  have hcs := weightedInner_le_weightedNorm_mul hM u v
  have hsqU := sq_weightedNorm hM.posSemidef u
  have hsqV := sq_weightedNorm hM.posSemidef v
  nlinarith

/-- Reverse triangle inequality for positive-definite weighted norms. -/
theorem abs_weightedNorm_sub_le {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (u v : Fin n → ℝ) : |weightedNorm M u - weightedNorm M v| ≤ weightedNorm M (u - v) := by
  have h1 : weightedNorm M u ≤ weightedNorm M (u - v) + weightedNorm M v := by
    simpa [sub_add_cancel] using weightedNorm_add_le hM (u - v) v
  have hneg : weightedNorm M (v - u) = weightedNorm M (u - v) := by
    simpa [neg_sub] using weightedNorm_neg M (u - v)
  have h2 : weightedNorm M v ≤ weightedNorm M (u - v) + weightedNorm M u := by
    rw [← hneg]
    simpa [sub_add_cancel] using weightedNorm_add_le hM (v - u) u
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Gram congruence identity for `weightedInner (Bᵀ * B)`. -/
theorem weightedInner_transpose_mul_self {m : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (u v : Fin n → ℝ) :
    weightedInner (Bᵀ * B) u v = (B *ᵥ u) ⬝ᵥ (B *ᵥ v) := by
  simp only [weightedInner_apply, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- Inverse-Cholesky identity: if `C * Cᵀ = S`, then
`weightedInner S⁻¹ d₁ d₂ = (C⁻¹ *ᵥ d₁) ⬝ᵥ (C⁻¹ *ᵥ d₂)`. -/
theorem weightedInner_inv_eq_of_mul_transpose {C S : Matrix (Fin n) (Fin n) ℝ}
    (hfac : C * Cᵀ = S) (d₁ d₂ : Fin n → ℝ) :
    weightedInner S⁻¹ d₁ d₂ = (C⁻¹ *ᵥ d₁) ⬝ᵥ (C⁻¹ *ᵥ d₂) := by
  have hSinv : S⁻¹ = (C⁻¹)ᵀ * C⁻¹ := by
    rw [← hfac, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  rw [hSinv, weightedInner_transpose_mul_self]

/-- Rayleigh lower bound for `S⁻¹`: for `S` positive definite on `Fin (m + 1)`,
`(λ_max(S))⁻¹ * (u ⬝ᵥ u) ≤ weightedInner S⁻¹ u u`. -/
theorem inv_maxEigenvalue_mul_dotProduct_le_weightedInner_inv {m : ℕ}
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef) (u : Fin (m + 1) → ℝ) :
    (hS.1.eigenvalues₀ 0)⁻¹ * (u ⬝ᵥ u) ≤ weightedInner S⁻¹ u u := by
  let w := hS.1.eigenvectorBasis
  let x : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 u
  have hxnorm : ‖x‖ ^ 2 = u ⬝ᵥ u := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, dotProduct, sq]
  let T : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    Matrix.toEuclideanLin S⁻¹
  have hTeig : ∀ i : Fin (m + 1), T (w i) = (hS.1.eigenvalues i)⁻¹ • w i := by
    intro i
    apply WithLp.ofLp_injective 2
    have hmul : S *ᵥ ⇑(w i) = hS.1.eigenvalues i • ⇑(w i) := hS.1.mulVec_eigenvectorBasis i
    have h1 : S⁻¹ *ᵥ (S *ᵥ ⇑(w i)) = hS.1.eigenvalues i • (S⁻¹ *ᵥ ⇑(w i)) := by
      rw [hmul, Matrix.mulVec_smul]
    have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (Ne.isUnit hS.det_pos.ne')
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h1
    have hpos : hS.1.eigenvalues i ≠ 0 := (hS.eigenvalues_pos i).ne'
    have h2 : S⁻¹ *ᵥ ⇑(w i) = (hS.1.eigenvalues i)⁻¹ • ⇑(w i) := by
      calc S⁻¹ *ᵥ ⇑(w i)
          = (hS.1.eigenvalues i)⁻¹ • (hS.1.eigenvalues i • (S⁻¹ *ᵥ ⇑(w i))) := by
              rw [smul_smul, inv_mul_cancel₀ hpos, one_smul]
        _ = (hS.1.eigenvalues i)⁻¹ • ⇑(w i) := by rw [← h1]
    simpa [T, Matrix.toLpLin_apply] using h2
  have hdiag : ⟪T x, x⟫_ℝ = ∑ i : Fin (m + 1), (hS.1.eigenvalues i)⁻¹ * ‖w.repr x i‖ ^ 2 := by
    rw [← w.repr.inner_map_map (T x) x, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmap : T x = ∑ j : Fin (m + 1), w.repr x j • T (w j) := by
      conv_lhs => rw [← w.sum_repr x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
    have hcoord : w.repr (T x) i = (hS.1.eigenvalues i)⁻¹ * w.repr x i := by
      rw [hmap, map_sum]
      simp [hTeig, Pi.single_apply, mul_comm]
    rw [hcoord, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    ring
  have hinner_eq : weightedInner S⁻¹ u u = ⟪T x, x⟫_ℝ := by
    simp [weightedInner_apply, T, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, x]
  have hlamMax_pos : 0 < hS.1.eigenvalues₀ 0 := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
    simpa [Matrix.IsHermitian.eigenvalues, e] using hS.eigenvalues_pos (e 0)
  have hbound : ∑ i : Fin (m + 1), (hS.1.eigenvalues₀ 0)⁻¹ * ‖w.repr x i‖ ^ 2 ≤
      ∑ i : Fin (m + 1), (hS.1.eigenvalues i)⁻¹ * ‖w.repr x i‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hle : hS.1.eigenvalues i ≤ hS.1.eigenvalues₀ 0 :=
      hS.1.eigenvalues₀_antitone (Fin.zero_le _)
    exact inv_anti₀ (hS.eigenvalues_pos i) hle
  have hparseval : ∑ i : Fin (m + 1), ‖w.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa [w.repr_apply_apply] using w.sum_sq_norm_inner_right x
  rw [hinner_eq, hdiag, ← hxnorm, ← hparseval, Finset.mul_sum]
  exact hbound

end WeightedInner

/-! ### 2. Prior Gaussian Model and Hyperparameterized Forward State Map -/

section PriorAndForward

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {p M : ℕ}

/-- Prior precision inner product `<u, v>_{Σ_pr⁻¹} := uᵀ Σ_pr⁻¹ v`. -/
noncomputable def priorInner (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (u v : Fin M → ℝ) : ℝ :=
  weightedInner SigmaPr⁻¹ u v

theorem priorInner_def (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (u v : Fin M → ℝ) :
    priorInner SigmaPr u v = weightedInner SigmaPr⁻¹ u v := rfl

@[grind =]
theorem priorInner_apply (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (u v : Fin M → ℝ) :
    priorInner SigmaPr u v = u ⬝ᵥ (SigmaPr⁻¹ *ᵥ v) := rfl

/-- Prior precision norm `‖u‖_{Σ_pr⁻¹} := √(uᵀ Σ_pr⁻¹ u)`. -/
noncomputable def priorNorm (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (u : Fin M → ℝ) : ℝ :=
  weightedNorm SigmaPr⁻¹ u

theorem priorNorm_def (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (u : Fin M → ℝ) :
    priorNorm SigmaPr u = weightedNorm SigmaPr⁻¹ u := rfl

@[grind =]
theorem priorNorm_apply (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (u : Fin M → ℝ) :
    priorNorm SigmaPr u = Real.sqrt (u ⬝ᵥ (SigmaPr⁻¹ *ᵥ u)) := rfl

theorem priorNorm_nonneg (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (u : Fin M → ℝ) :
    0 ≤ priorNorm SigmaPr u :=
  weightedNorm_nonneg SigmaPr⁻¹ u

@[simp]
theorem priorNorm_zero (SigmaPr : Matrix (Fin M) (Fin M) ℝ) : priorNorm SigmaPr 0 = 0 :=
  weightedNorm_zero SigmaPr⁻¹

theorem priorNorm_pos {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hS : SigmaPr.PosDef)
    {u : Fin M → ℝ} (hu : u ≠ 0) : 0 < priorNorm SigmaPr u :=
  weightedNorm_pos hS.inv hu

@[simp]
theorem priorNorm_eq_zero_iff {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hS : SigmaPr.PosDef)
    {u : Fin M → ℝ} : priorNorm SigmaPr u = 0 ↔ u = 0 :=
  weightedNorm_eq_zero_iff hS.inv

theorem sq_priorNorm {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hS : SigmaPr.PosDef)
    (u : Fin M → ℝ) : priorNorm SigmaPr u ^ 2 = priorInner SigmaPr u u :=
  sq_weightedNorm hS.inv.posSemidef u

theorem priorNorm_smul (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (c : ℝ) (u : Fin M → ℝ) :
    priorNorm SigmaPr (c • u) = |c| * priorNorm SigmaPr u :=
  weightedNorm_smul SigmaPr⁻¹ c u

theorem inv_maxEigenvalue_mul_dotProduct_le_sq_priorNorm {m : ℕ}
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : SigmaPr.PosDef)
    (u : Fin (m + 1) → ℝ) :
    (hS.1.eigenvalues₀ 0)⁻¹ * (u ⬝ᵥ u) ≤ priorNorm SigmaPr u ^ 2 := by
  rw [sq_priorNorm hS u, priorInner_def]
  exact inv_maxEigenvalue_mul_dotProduct_le_weightedInner_inv hS u

/-- Gaussian prior probability density function `π_pr(u)` on `ℝ^M`. -/
noncomputable def priorPdf (uPr : Fin M → ℝ) (SigmaPr : Matrix (Fin M) (Fin M) ℝ)
    (u : Fin M → ℝ) : ℝ :=
  (Real.sqrt ((2 * Real.pi) ^ M * SigmaPr.det))⁻¹ *
    Real.exp (-(1 / 2 : ℝ) * priorNorm SigmaPr (u - uPr) ^ 2)

theorem priorPdf_def (uPr : Fin M → ℝ) (SigmaPr : Matrix (Fin M) (Fin M) ℝ)
    (u : Fin M → ℝ) :
    priorPdf uPr SigmaPr u = (Real.sqrt ((2 * Real.pi) ^ M * SigmaPr.det))⁻¹ *
      Real.exp (-(1 / 2 : ℝ) * priorNorm SigmaPr (u - uPr) ^ 2) := rfl

theorem priorPdf_pos (uPr : Fin M → ℝ) {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hS : SigmaPr.PosDef) (u : Fin M → ℝ) : 0 < priorPdf uPr SigmaPr u := by
  rw [priorPdf_def]
  refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by positivity) hS.det_pos)))
    (Real.exp_pos _)

/-- Continuity modulus `η̄(θ) := sup_{u ≠ 0} ‖x_θ(u)‖_X / ‖u‖_{Σ_pr⁻¹}` of the hyperparameterized
linear forward state map `u ↦ x_θ(u)`. -/
noncomputable def stateBound (SigmaPr : Matrix (Fin M) (Fin M) ℝ)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ u : Fin M → ℝ, u ≠ 0 ∧ r = ‖stateMap θ u‖ / priorNorm SigmaPr u}

theorem stateBound_def (SigmaPr : Matrix (Fin M) (Fin M) ℝ)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    stateBound SigmaPr stateMap θ =
      sSup {r : ℝ | ∃ u : Fin M → ℝ, u ≠ 0 ∧ r = ‖stateMap θ u‖ / priorNorm SigmaPr u} := rfl

private lemma bddAbove_stateBound_set {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hS : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    BddAbove {r : ℝ | ∃ u : Fin M → ℝ, u ≠ 0 ∧ r = ‖stateMap θ u‖ / priorNorm SigmaPr u} := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨0, ?_⟩
    rintro r ⟨u, hu, _⟩
    exact False.elim (hu (Subsingleton.elim u 0))
  · obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, (Nat.succ_pred_eq_of_pos hM).symm⟩
    have hlamMax_pos : 0 < hS.1.eigenvalues₀ 0 := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
      simpa [Matrix.IsHermitian.eigenvalues, e] using hS.eigenvalues_pos (e 0)
    refine ⟨‖stateMap θ‖ * Real.sqrt ((m + 1 : ℝ) * hS.1.eigenvalues₀ 0), ?_⟩
    rintro r ⟨u, hu, rfl⟩
    have hpr_pos : 0 < priorNorm SigmaPr u := priorNorm_pos hS hu
    rw [div_le_iff₀ hpr_pos]
    have h1 : ‖stateMap θ u‖ ≤ ‖stateMap θ‖ * ‖u‖ := (stateMap θ).le_opNorm u
    have h2 : ‖u‖ ^ 2 ≤ (m + 1 : ℝ) * (u ⬝ᵥ u) := by
      rw [Pi.norm_def]
      have hmax : ((Finset.univ.sup (fun i : Fin (m + 1) ↦ ‖u i‖₊) : NNReal) : ℝ) ^ 2 ≤
          ∑ i : Fin (m + 1), u i ^ 2 := by
        rcases Finset.univ_nonempty (α := Fin (m + 1)) with ⟨i₀, hi₀⟩
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, hi₀⟩
          (fun i : Fin (m + 1) ↦ ‖u i‖₊)
        rw [hj, coe_nnNorm, Real.norm_eq_abs, sq_abs]
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i)) (Finset.mem_univ j)
      have hsum_le : ∑ i : Fin (m + 1), u i ^ 2 ≤ (m + 1 : ℝ) * (u ⬝ᵥ u) := by
        have heq : ∑ i : Fin (m + 1), u i ^ 2 = u ⬝ᵥ u := by
          simp [dotProduct, sq]
        have hdot_nonneg : 0 ≤ u ⬝ᵥ u := by
          rw [← heq]
          exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)
        rw [heq]
        exact le_mul_of_one_le_left hdot_nonneg (by norm_num)
      exact hmax.trans hsum_le
    have h3 : (hS.1.eigenvalues₀ 0)⁻¹ * (u ⬝ᵥ u) ≤ priorNorm SigmaPr u ^ 2 :=
      inv_maxEigenvalue_mul_dotProduct_le_sq_priorNorm hS u
    have h4 : ‖u‖ ^ 2 ≤ ((m + 1 : ℝ) * hS.1.eigenvalues₀ 0) * priorNorm SigmaPr u ^ 2 := by
      calc ‖u‖ ^ 2 ≤ (m + 1 : ℝ) * (u ⬝ᵥ u) := h2
        _ = ((m + 1 : ℝ) * hS.1.eigenvalues₀ 0) * ((hS.1.eigenvalues₀ 0)⁻¹ * (u ⬝ᵥ u)) := by
              field_simp [hlamMax_pos.ne']
        _ ≤ ((m + 1 : ℝ) * hS.1.eigenvalues₀ 0) * priorNorm SigmaPr u ^ 2 :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : ‖u‖ ≤ Real.sqrt ((m + 1 : ℝ) * hS.1.eigenvalues₀ 0) * priorNorm SigmaPr u := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact h4
    calc ‖stateMap θ u‖ ≤ ‖stateMap θ‖ * ‖u‖ := h1
      _ ≤ ‖stateMap θ‖ * (Real.sqrt ((m + 1 : ℝ) * hS.1.eigenvalues₀ 0) *
            priorNorm SigmaPr u) :=
            mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
      _ = ‖stateMap θ‖ * Real.sqrt ((m + 1 : ℝ) * hS.1.eigenvalues₀ 0) *
            priorNorm SigmaPr u := by
            ring

theorem stateBound_nonneg (SigmaPr : Matrix (Fin M) (Fin M) ℝ)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    0 ≤ stateBound SigmaPr stateMap θ := by
  rw [stateBound_def]
  exact Real.sSup_nonneg fun r ⟨u, _, hr⟩ ↦ hr ▸ div_nonneg (norm_nonneg _) (priorNorm_nonneg _ _)

/-- Pointwise state norm bound `‖x_θ(u)‖_X ≤ η̄(θ) ‖u‖_{Σ_pr⁻¹}` for all `u`. -/
theorem norm_stateMap_le_stateBound_mul {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hS : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) (u : Fin M → ℝ) :
    ‖stateMap θ u‖ ≤ stateBound SigmaPr stateMap θ * priorNorm SigmaPr u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hpos : 0 < priorNorm SigmaPr u := priorNorm_pos hS hu
    rw [← div_le_iff₀ hpos, stateBound_def]
    exact le_csSup (bddAbove_stateBound_set hS stateMap θ) ⟨u, hu, rfl⟩

/-- Uniform continuity condition on the hyperparameterized forward model over `P`:
`∃ ηBar > 0, ∀ θ ∈ P, η̄(θ) < ηBar`. -/
def IsUniformlyBoundedForward (SigmaPr : Matrix (Fin M) (Fin M) ℝ)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (P : Set (Fin p → ℝ)) : Prop :=
  ∃ ηBar > 0, ∀ θ ∈ P, stateBound SigmaPr stateMap θ < ηBar

theorem isUniformlyBoundedForward_def (SigmaPr : Matrix (Fin M) (Fin M) ℝ)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (P : Set (Fin p → ℝ)) :
    IsUniformlyBoundedForward SigmaPr stateMap P =
      (∃ ηBar > 0, ∀ θ ∈ P, stateBound SigmaPr stateMap θ < ηBar) := rfl

end PriorAndForward

/-! ### 3. Sensor Library, Correlated Noise Covariance, and Observation Operator -/

section SensorsAndNoise

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {K M p : ℕ}

/-- Linear continuous observation operator `L x := [ℓ₁(x), ..., ℓ_K(x)]ᵀ` built from a family
`ℓ : Fin K → StrongDual ℝ X` of sensors. -/
def obsOp (ℓ : Fin K → StrongDual ℝ X) : X →L[ℝ] (Fin K → ℝ) where
  toFun x i := ℓ i x
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  cont := continuous_pi fun i ↦ (ℓ i).continuous

theorem obsOp_def (ℓ : Fin K → StrongDual ℝ X) :
    obsOp ℓ = ContinuousLinearMap.pi ℓ := by
  ext x i
  rfl

@[simp, grind =]
theorem obsOp_apply (ℓ : Fin K → StrongDual ℝ X) (x : X) (i : Fin K) :
    obsOp ℓ x i = ℓ i x := rfl

/-- Noise covariance matrix `Σ_L ∈ ℝ^{K × K}` with entries `(Σ_L)_{i, j} = cov(ℓ_i, ℓ_j)`. -/
def noiseCov (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ) (ℓ : Fin K → StrongDual ℝ X) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ cov (ℓ i) (ℓ j)

theorem noiseCov_def (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ)
    (ℓ : Fin K → StrongDual ℝ X) :
    noiseCov cov ℓ = Matrix.of fun i j ↦ cov (ℓ i) (ℓ j) := rfl

@[simp, grind =]
theorem noiseCov_apply (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ)
    (ℓ : Fin K → StrongDual ℝ X) (i j : Fin K) :
    noiseCov cov ℓ i j = cov (ℓ i) (ℓ j) := rfl

theorem isSymm_noiseCov {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin K → StrongDual ℝ X) :
    (noiseCov cov ℓ).IsSymm := by
  ext i j
  simp [hcov (ℓ j) (ℓ i)]

/-- Scaled noise covariance matrix `σ² Σ_L`. -/
def scaledNoiseCov (σSq : ℝ) (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ)
    (ℓ : Fin K → StrongDual ℝ X) : Matrix (Fin K) (Fin K) ℝ :=
  σSq • noiseCov cov ℓ

theorem scaledNoiseCov_def (σSq : ℝ) (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ)
    (ℓ : Fin K → StrongDual ℝ X) :
    scaledNoiseCov σSq cov ℓ = σSq • noiseCov cov ℓ := rfl

@[simp, grind =]
theorem scaledNoiseCov_apply (σSq : ℝ) (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ)
    (ℓ : Fin K → StrongDual ℝ X) (i j : Fin K) :
    scaledNoiseCov σSq cov ℓ i j = σSq * cov (ℓ i) (ℓ j) := rfl

/-- Observation-dependent data inner product `<d, d̃>_{Σ_L⁻¹} := dᵀ Σ_L⁻¹ d̃`. -/
noncomputable def dataInner (SigmaL : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : Fin K → ℝ) : ℝ :=
  weightedInner SigmaL⁻¹ d₁ d₂

theorem dataInner_def (SigmaL : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : Fin K → ℝ) :
    dataInner SigmaL d₁ d₂ = weightedInner SigmaL⁻¹ d₁ d₂ := rfl

@[grind =]
theorem dataInner_apply (SigmaL : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : Fin K → ℝ) :
    dataInner SigmaL d₁ d₂ = d₁ ⬝ᵥ (SigmaL⁻¹ *ᵥ d₂) := rfl

/-- Observation-dependent data norm `‖d‖_{Σ_L⁻¹} := √(dᵀ Σ_L⁻¹ d)`. -/
noncomputable def dataNorm (SigmaL : Matrix (Fin K) (Fin K) ℝ) (d : Fin K → ℝ) : ℝ :=
  weightedNorm SigmaL⁻¹ d

theorem dataNorm_def (SigmaL : Matrix (Fin K) (Fin K) ℝ) (d : Fin K → ℝ) :
    dataNorm SigmaL d = weightedNorm SigmaL⁻¹ d := rfl

@[grind =]
theorem dataNorm_apply (SigmaL : Matrix (Fin K) (Fin K) ℝ) (d : Fin K → ℝ) :
    dataNorm SigmaL d = Real.sqrt (d ⬝ᵥ (SigmaL⁻¹ *ᵥ d)) := rfl

theorem dataNorm_nonneg (SigmaL : Matrix (Fin K) (Fin K) ℝ) (d : Fin K → ℝ) :
    0 ≤ dataNorm SigmaL d :=
  weightedNorm_nonneg SigmaL⁻¹ d

@[simp]
theorem dataNorm_zero (SigmaL : Matrix (Fin K) (Fin K) ℝ) : dataNorm SigmaL 0 = 0 :=
  weightedNorm_zero SigmaL⁻¹

theorem sq_dataNorm {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hS : SigmaL.PosDef) (d : Fin K → ℝ) :
    dataNorm SigmaL d ^ 2 = dataInner SigmaL d d :=
  sq_weightedNorm hS.inv.posSemidef d

theorem dataNorm_smul (SigmaL : Matrix (Fin K) (Fin K) ℝ) (c : ℝ) (d : Fin K → ℝ) :
    dataNorm SigmaL (c • d) = |c| * dataNorm SigmaL d :=
  weightedNorm_smul SigmaL⁻¹ c d

theorem dataNorm_add_le {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hS : SigmaL.PosDef)
    (d₁ d₂ : Fin K → ℝ) : dataNorm SigmaL (d₁ + d₂) ≤ dataNorm SigmaL d₁ + dataNorm SigmaL d₂ :=
  weightedNorm_add_le hS.inv d₁ d₂

theorem abs_dataNorm_sub_le {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hS : SigmaL.PosDef)
    (d₁ d₂ : Fin K → ℝ) : |dataNorm SigmaL d₁ - dataNorm SigmaL d₂| ≤ dataNorm SigmaL (d₁ - d₂) :=
  abs_weightedNorm_sub_le hS.inv d₁ d₂

/-- Observation continuity constant `γ_L := sup_{‖x‖_X = 1} ‖L x‖_{Σ_L⁻¹}`. -/
noncomputable def obsContinuity (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (obs : X →L[ℝ] (Fin K → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ x : X, ‖x‖ = 1 ∧ r = dataNorm SigmaL (obs x)}

theorem obsContinuity_def (SigmaL : Matrix (Fin K) (Fin K) ℝ) (obs : X →L[ℝ] (Fin K → ℝ)) :
    obsContinuity SigmaL obs = sSup {r : ℝ | ∃ x : X, ‖x‖ = 1 ∧ r = dataNorm SigmaL (obs x)} := rfl

private lemma bddAbove_obsContinuity_set {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hS : SigmaL.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ)) :
    BddAbove {r : ℝ | ∃ x : X, ‖x‖ = 1 ∧ r = dataNorm SigmaL (obs x)} := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine ⟨0, ?_⟩
    rintro r ⟨x, _, rfl⟩
    rw [Subsingleton.elim (obs x) 0, dataNorm_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, (Nat.succ_pred_eq_of_pos hK).symm⟩
    have hlamMin_pos : 0 < (hS.inv).1.eigenvalues₀ 0 := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (k + 1))))
      simpa [Matrix.IsHermitian.eigenvalues, e] using hS.inv.eigenvalues_pos (e 0)
    refine ⟨Real.sqrt ((k + 1 : ℝ) * (hS.inv).1.eigenvalues₀ 0) * ‖obs‖, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    have hquad : dataNorm SigmaL (obs x) ^ 2 ≤
        ((k + 1 : ℝ) * (hS.inv).1.eigenvalues₀ 0) * ‖obs x‖ ^ 2 := by
      rw [sq_dataNorm hS, dataInner_def]
      let w := (hS.inv).1.eigenvectorBasis
      let y : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (obs x)
      have hynorm : ‖y‖ ^ 2 = obs x ⬝ᵥ obs x := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [y, dotProduct, sq]
      have hdiag : weightedInner SigmaL⁻¹ (obs x) (obs x) =
          ∑ i : Fin (k + 1), (hS.inv).1.eigenvalues i * ‖w.repr y i‖ ^ 2 := by
        let T := Matrix.toEuclideanLin SigmaL⁻¹
        have hTeig : ∀ i : Fin (k + 1), T (w i) = (hS.inv).1.eigenvalues i • w i := by
          intro i
          apply WithLp.ofLp_injective 2
          simpa [T, Matrix.toLpLin_apply] using (hS.inv).1.mulVec_eigenvectorBasis i
        have hinner : weightedInner SigmaL⁻¹ (obs x) (obs x) = ⟪T y, y⟫_ℝ := by
          simp [weightedInner_apply, T, Matrix.toLpLin_apply,
            EuclideanSpace.inner_eq_star_dotProduct, y]
        rw [hinner, ← w.repr.inner_map_map (T y) y, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmap : T y = ∑ j : Fin (k + 1), w.repr y j • T (w j) := by
          conv_lhs => rw [← w.sum_repr y]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
        have hcoord : w.repr (T y) i = (hS.inv).1.eigenvalues i * w.repr y i := by
          rw [hmap, map_sum]
          simp [hTeig, Pi.single_apply, mul_comm]
        rw [hcoord, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
        ring
      have hsum_le : ∑ i : Fin (k + 1), (hS.inv).1.eigenvalues i * ‖w.repr y i‖ ^ 2 ≤
          (hS.inv).1.eigenvalues₀ 0 * (obs x ⬝ᵥ obs x) := by
        have hparseval : ∑ i : Fin (k + 1), ‖w.repr y i‖ ^ 2 = obs x ⬝ᵥ obs x := by
          rw [← hynorm]
          simpa [w.repr_apply_apply] using w.sum_sq_norm_inner_right y
        rw [← hparseval, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right ((hS.inv).1.eigenvalues₀_antitone (Fin.zero_le _))
          (sq_nonneg _)
      have hdot_le : obs x ⬝ᵥ obs x ≤ (k + 1 : ℝ) * ‖obs x‖ ^ 2 := by
        have h1 : obs x ⬝ᵥ obs x = ∑ i : Fin (k + 1), obs x i ^ 2 := by
          simp [dotProduct, sq]
        have h2 : ∑ i : Fin (k + 1), obs x i ^ 2 ≤ ∑ _ : Fin (k + 1), ‖obs x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs (obs x i)]
          exact sq_le_sq' (abs_nonneg _ |>.trans' (neg_nonpos.mpr (norm_nonneg _)))
            (norm_le_pi_norm (obs x) i)
        simpa [h1] using h2
      rw [hdiag]
      calc ∑ i : Fin (k + 1), (hS.inv).1.eigenvalues i * ‖w.repr y i‖ ^ 2
          ≤ (hS.inv).1.eigenvalues₀ 0 * (obs x ⬝ᵥ obs x) := hsum_le
        _ ≤ (hS.inv).1.eigenvalues₀ 0 * ((k + 1 : ℝ) * ‖obs x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hdot_le hlamMin_pos.le
        _ = ((k + 1 : ℝ) * (hS.inv).1.eigenvalues₀ 0) * ‖obs x‖ ^ 2 := by ring
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc dataNorm SigmaL (obs x) ^ 2
        ≤ ((k + 1 : ℝ) * (hS.inv).1.eigenvalues₀ 0) * ‖obs x‖ ^ 2 := hquad
      _ ≤ ((k + 1 : ℝ) * (hS.inv).1.eigenvalues₀ 0) * (‖obs‖ * ‖x‖) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact sq_le_sq' (neg_nonpos.mpr (by positivity) |>.trans (norm_nonneg _))
              (obs.le_opNorm x)
      _ = ((k + 1 : ℝ) * (hS.inv).1.eigenvalues₀ 0) * ‖obs‖ ^ 2 := by
            rw [hx, mul_one]

theorem obsContinuity_nonneg (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (obs : X →L[ℝ] (Fin K → ℝ)) : 0 ≤ obsContinuity SigmaL obs := by
  rw [obsContinuity_def]
  exact Real.sSup_nonneg fun r ⟨x, _, hr⟩ ↦ hr ▸ dataNorm_nonneg SigmaL (obs x)

/-- Observation norm bound `‖L x‖_{Σ_L⁻¹} ≤ γ_L ‖x‖_X` valid for all `x ∈ X`. -/
theorem dataNorm_obs_le_obsContinuity_mul {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hS : SigmaL.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ)) (x : X) :
    dataNorm SigmaL (obs x) ≤ obsContinuity SigmaL obs * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : X := ‖x‖⁻¹ • x with hu_def
    have hunorm : ‖u‖ = 1 := by
      rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
    have hmem : dataNorm SigmaL (obs u) ≤ obsContinuity SigmaL obs := by
      rw [obsContinuity_def]
      exact le_csSup (bddAbove_obsContinuity_set hS obs) ⟨u, hunorm, rfl⟩
    have hscale : dataNorm SigmaL (obs x) = ‖x‖ * dataNorm SigmaL (obs u) := by
      have hx_eq : x = ‖x‖ • u := by
        rw [hu_def, smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
      conv_lhs => rw [hx_eq, map_smul, dataNorm_smul, abs_of_pos hxpos]
    rw [hscale, mul_comm]
    exact mul_le_mul_of_nonneg_right hmem hxpos.le

/-- Equivalence of the unit-sphere and ratio definitions of `obsContinuity` for nontrivial `X`. -/
theorem obsContinuity_eq_sSup_div_norm [Nontrivial X] {SigmaL : Matrix (Fin K) (Fin K) ℝ}
    (hS : SigmaL.PosDef) (obs : X →L[ℝ] (Fin K → ℝ)) :
    obsContinuity SigmaL obs =
      sSup {r : ℝ | ∃ x : X, x ≠ 0 ∧ r = dataNorm SigmaL (obs x) / ‖x‖} := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hnonempty : {r : ℝ | ∃ x : X, x ≠ 0 ∧ r = dataNorm SigmaL (obs x) / ‖x‖}.Nonempty :=
    ⟨dataNorm SigmaL (obs x₀) / ‖x₀‖, x₀, hx₀, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ x : X, x ≠ 0 ∧ r = dataNorm SigmaL (obs x) / ‖x‖} := by
    refine ⟨obsContinuity SigmaL obs, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mpr (dataNorm_obs_le_obsContinuity_mul hS obs x)
  apply le_antisymm
  · rw [obsContinuity_def]
    refine Real.sSup_le (fun r ⟨x, hx1, hr⟩ ↦ ?_) (Real.sSup_nonneg fun r ⟨x, _, hr⟩ ↦
      hr ▸ div_nonneg (dataNorm_nonneg _ _) (norm_nonneg _))
    have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx1
    have hdiv : r = dataNorm SigmaL (obs x) / ‖x‖ := by rw [hr, hx1, div_one]
    exact hdiv ▸ le_csSup hbdd ⟨x, hx0, rfl⟩
  · refine csSup_le hnonempty ?_
    rintro r ⟨x, hx, rfl⟩
    exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mpr (dataNorm_obs_le_obsContinuity_mul hS obs x)

/-- Parameter-to-observable map `G_{L, θ}(u) := L(x_θ(u))`. -/
def paramToObsMap (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    (Fin M → ℝ) →L[ℝ] (Fin K → ℝ) :=
  obs.comp (stateMap θ)

theorem paramToObsMap_def (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    paramToObsMap obs stateMap θ = obs.comp (stateMap θ) := rfl

@[simp, grind =]
theorem paramToObsMap_apply (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) (u : Fin M → ℝ) :
    paramToObsMap obs stateMap θ u = obs (stateMap θ u) := rfl

/-- Matrix representation `G_{L, θ} ∈ ℝ^{K × M}` of `paramToObsMap` in the standard bases. -/
noncomputable def paramToObsMatrix (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    Matrix (Fin K) (Fin M) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin M)) (Pi.basisFun ℝ (Fin K))
    (paramToObsMap obs stateMap θ : (Fin M → ℝ) →ₗ[ℝ] (Fin K → ℝ))

theorem paramToObsMatrix_def (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    paramToObsMatrix obs stateMap θ =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin M)) (Pi.basisFun ℝ (Fin K))
        (paramToObsMap obs stateMap θ : (Fin M → ℝ) →ₗ[ℝ] (Fin K → ℝ)) := rfl

@[simp]
theorem paramToObsMatrix_mulVec (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) (u : Fin M → ℝ) :
    paramToObsMatrix obs stateMap θ *ᵥ u = paramToObsMap obs stateMap θ u := by
  rw [paramToObsMatrix_def]
  exact LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ (Fin M)) (Pi.basisFun ℝ (Fin K))
    (paramToObsMap obs stateMap θ : (Fin M → ℝ) →ₗ[ℝ] (Fin K → ℝ)) u

/-- Normalized Gaussian likelihood `Φ_L(d | u, θ)` under noise covariance `σ² Σ_L`. -/
noncomputable def likelihood (σSq : ℝ) (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (G : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] (Fin K → ℝ)) (θ : Fin p → ℝ)
    (d : Fin K → ℝ) (u : Fin M → ℝ) : ℝ :=
  (Real.sqrt ((2 * Real.pi * σSq) ^ K * SigmaL.det))⁻¹ *
    Real.exp (-(1 / (2 * σSq)) * dataNorm SigmaL (d - G θ u) ^ 2)

theorem likelihood_def (σSq : ℝ) (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (G : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] (Fin K → ℝ)) (θ : Fin p → ℝ)
    (d : Fin K → ℝ) (u : Fin M → ℝ) :
    likelihood σSq SigmaL G θ d u = (Real.sqrt ((2 * Real.pi * σSq) ^ K * SigmaL.det))⁻¹ *
      Real.exp (-(1 / (2 * σSq)) * dataNorm SigmaL (d - G θ u) ^ 2) := rfl

end SensorsAndNoise

/-! ### 4. Bayesian Posterior Precision, Covariance, Mean, and Bayes' Theorem -/

section Posterior

variable {K M : ℕ}

/-- Posterior precision matrix `(Σ_post^{L, θ})⁻¹ := σ⁻² G_{L, θ}ᵀ Σ_L⁻¹ G_{L, θ} + Σ_pr⁻¹`. -/
noncomputable def postPrecision (σSq : ℝ) (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (Gmat : Matrix (Fin K) (Fin M) ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  (1 / σSq) • (Gmatᵀ * SigmaL⁻¹ * Gmat) + SigmaPr⁻¹

theorem postPrecision_def (σSq : ℝ) (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (Gmat : Matrix (Fin K) (Fin M) ℝ) :
    postPrecision σSq SigmaL SigmaPr Gmat =
      (1 / σSq) • (Gmatᵀ * SigmaL⁻¹ * Gmat) + SigmaPr⁻¹ := rfl

/-- Posterior covariance matrix `Σ_post^{L, θ} := (σ⁻² G_{L, θ}ᵀ Σ_L⁻¹ G_{L, θ} + Σ_pr⁻¹)⁻¹`. -/
noncomputable def postCov (σSq : ℝ) (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (Gmat : Matrix (Fin K) (Fin M) ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  (postPrecision σSq SigmaL SigmaPr Gmat)⁻¹

theorem postCov_def (σSq : ℝ) (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (Gmat : Matrix (Fin K) (Fin M) ℝ) :
    postCov σSq SigmaL SigmaPr Gmat = (postPrecision σSq SigmaL SigmaPr Gmat)⁻¹ := rfl

/-- Posterior mean `u_post^{L, θ}(d) := Σ_post^{L, θ} (σ⁻² G_{L, θ}ᵀ Σ_L⁻¹ d + Σ_pr⁻¹ u_pr)`. -/
noncomputable def postMean (σSq : ℝ) (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (uPr : Fin M → ℝ)
    (Gmat : Matrix (Fin K) (Fin M) ℝ) (d : Fin K → ℝ) : Fin M → ℝ :=
  postCov σSq SigmaL SigmaPr Gmat *ᵥ
    ((1 / σSq) • (Gmatᵀ *ᵥ (SigmaL⁻¹ *ᵥ d)) + SigmaPr⁻¹ *ᵥ uPr)

theorem postMean_def (σSq : ℝ) (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (uPr : Fin M → ℝ)
    (Gmat : Matrix (Fin K) (Fin M) ℝ) (d : Fin K → ℝ) :
    postMean σSq SigmaL SigmaPr uPr Gmat d =
      postCov σSq SigmaL SigmaPr Gmat *ᵥ
        ((1 / σSq) • (Gmatᵀ *ᵥ (SigmaL⁻¹ *ᵥ d)) + SigmaPr⁻¹ *ᵥ uPr) := rfl

/-- Positive definiteness of the posterior precision matrix. -/
theorem posDef_postPrecision {σSq : ℝ} (hσ : 0 < σSq)
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (Gmat : Matrix (Fin K) (Fin M) ℝ) :
    (postPrecision σSq SigmaL SigmaPr Gmat).PosDef := by
  rw [postPrecision_def]
  have hgram : (Gmatᵀ * SigmaL⁻¹ * Gmat).PosSemidef := by
    have h1 : (Gmatᴴ * SigmaL⁻¹ * Gmat).PosSemidef :=
      hSigmaL.inv.posSemidef.conjTranspose_mul_mul_same Gmat
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  exact Matrix.PosDef.posSemidef_add (hgram.smul (by positivity)) hSigmaPr.inv

/-- Positive definiteness of the posterior covariance matrix `Σ_post^{L, θ}`. -/
theorem posDef_postCov {σSq : ℝ} (hσ : 0 < σSq)
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (Gmat : Matrix (Fin K) (Fin M) ℝ) :
    (postCov σSq SigmaL SigmaPr Gmat).PosDef :=
  (posDef_postPrecision hσ hSigmaL hSigmaPr Gmat).inv

@[simp]
theorem postCov_inv {σSq : ℝ} (hσ : 0 < σSq)
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (Gmat : Matrix (Fin K) (Fin M) ℝ) :
    (postCov σSq SigmaL SigmaPr Gmat)⁻¹ = postPrecision σSq SigmaL SigmaPr Gmat := by
  have hP := posDef_postPrecision hσ hSigmaL hSigmaPr Gmat
  let _ := hP.isUnit.invertible
  rw [postCov_def, Matrix.inv_inv_of_invertible]

theorem postPrecision_mulVec_postMean {σSq : ℝ} (hσ : 0 < σSq)
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (uPr : Fin M → ℝ) (Gmat : Matrix (Fin K) (Fin M) ℝ) (d : Fin K → ℝ) :
    postPrecision σSq SigmaL SigmaPr Gmat *ᵥ postMean σSq SigmaL SigmaPr uPr Gmat d =
      (1 / σSq) • (Gmatᵀ *ᵥ (SigmaL⁻¹ *ᵥ d)) + SigmaPr⁻¹ *ᵥ uPr := by
  have hP := posDef_postPrecision hσ hSigmaL hSigmaPr Gmat
  rw [postMean_def, postCov_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (Ne.isUnit hP.det_pos.ne'), Matrix.one_mulVec]

/-- Exact completion of the square for the negative log-posterior quadratic form. -/
theorem posterior_completion_of_square {σSq : ℝ} (hσ : 0 < σSq)
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (uPr : Fin M → ℝ) (Gmat : Matrix (Fin K) (Fin M) ℝ) (d : Fin K → ℝ) (u : Fin M → ℝ) :
    (1 / σSq) * dataNorm SigmaL (Gmat *ᵥ u - d) ^ 2 + priorNorm SigmaPr (u - uPr) ^ 2 =
      priorNorm (postCov σSq SigmaL SigmaPr Gmat)
          (u - postMean σSq SigmaL SigmaPr uPr Gmat d) ^ 2 +
        ((1 / σSq) * dataNorm SigmaL d ^ 2 + priorNorm SigmaPr uPr ^ 2 -
          weightedInner (postPrecision σSq SigmaL SigmaPr Gmat)
            (postMean σSq SigmaL SigmaPr uPr Gmat d)
            (postMean σSq SigmaL SigmaPr uPr Gmat d)) := by
  set P := postPrecision σSq SigmaL SigmaPr Gmat
  set uPost := postMean σSq SigmaL SigmaPr uPr Gmat d
  have hP : P.PosDef := posDef_postPrecision hσ hSigmaL hSigmaPr Gmat
  have hP_symm : Pᵀ = P := by simpa using hP.1.eq
  have hSigmaL_symm : (SigmaL⁻¹)ᵀ = SigmaL⁻¹ := by simpa using hSigmaL.inv.1.eq
  have hSigmaPr_symm : (SigmaPr⁻¹)ᵀ = SigmaPr⁻¹ := by simpa using hSigmaPr.inv.1.eq
  rw [sq_dataNorm hSigmaL, sq_dataNorm hSigmaL, sq_priorNorm hSigmaPr, sq_priorNorm hSigmaPr,
    sq_priorNorm (posDef_postCov hσ hSigmaL hSigmaPr Gmat)]
  simp only [dataInner_apply, priorInner_apply, weightedInner_apply]
  rw [postCov_inv hσ hSigmaL hSigmaPr Gmat]
  have h_data_exp :
      (Gmat *ᵥ u - d) ⬝ᵥ (SigmaL⁻¹ *ᵥ (Gmat *ᵥ u - d)) =
        u ⬝ᵥ ((Gmatᵀ * SigmaL⁻¹ * Gmat) *ᵥ u) -
          2 * (u ⬝ᵥ (Gmatᵀ *ᵥ (SigmaL⁻¹ *ᵥ d))) + d ⬝ᵥ (SigmaL⁻¹ *ᵥ d) := by
    have hcross : d ⬝ᵥ (SigmaL⁻¹ *ᵥ (Gmat *ᵥ u)) = u ⬝ᵥ (Gmatᵀ *ᵥ (SigmaL⁻¹ *ᵥ d)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSigmaL_symm,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have hcross2 : (Gmat *ᵥ u) ⬝ᵥ (SigmaL⁻¹ *ᵥ d) = u ⬝ᵥ (Gmatᵀ *ᵥ (SigmaL⁻¹ *ᵥ d)) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have hquad : (Gmat *ᵥ u) ⬝ᵥ (SigmaL⁻¹ *ᵥ (Gmat *ᵥ u)) =
        u ⬝ᵥ ((Gmatᵀ * SigmaL⁻¹ * Gmat) *ᵥ u) := by
      symm
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
    linarith
  have h_prior_exp :
      (u - uPr) ⬝ᵥ (SigmaPr⁻¹ *ᵥ (u - uPr)) =
        u ⬝ᵥ (SigmaPr⁻¹ *ᵥ u) - 2 * (u ⬝ᵥ (SigmaPr⁻¹ *ᵥ uPr)) +
          uPr ⬝ᵥ (SigmaPr⁻¹ *ᵥ uPr) := by
    have hcross : uPr ⬝ᵥ (SigmaPr⁻¹ *ᵥ u) = u ⬝ᵥ (SigmaPr⁻¹ *ᵥ uPr) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSigmaPr_symm, dotProduct_comm]
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
    linarith
  have h_post_exp :
      (u - uPost) ⬝ᵥ (P *ᵥ (u - uPost)) =
        u ⬝ᵥ (P *ᵥ u) - 2 * (u ⬝ᵥ (P *ᵥ uPost)) + uPost ⬝ᵥ (P *ᵥ uPost) := by
    have hcross : uPost ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ uPost) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP_symm, dotProduct_comm]
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
    linarith
  have h_P_quad :
      u ⬝ᵥ (P *ᵥ u) =
        (1 / σSq) * (u ⬝ᵥ ((Gmatᵀ * SigmaL⁻¹ * Gmat) *ᵥ u)) + u ⬝ᵥ (SigmaPr⁻¹ *ᵥ u) := by
    simp only [P, postPrecision_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h_P_lin :
      u ⬝ᵥ (P *ᵥ uPost) =
        (1 / σSq) * (u ⬝ᵥ (Gmatᵀ *ᵥ (SigmaL⁻¹ *ᵥ d))) + u ⬝ᵥ (SigmaPr⁻¹ *ᵥ uPr) := by
    rw [postPrecision_mulVec_postMean hσ hSigmaL hSigmaPr uPr Gmat d]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [h_data_exp, h_prior_exp, h_post_exp, h_P_quad, h_P_lin]
  ring

/-- Exact Bayes' theorem ratio: `priorPdf uPr SigmaPr u * likelihood σSq SigmaL G θ d u` equals a
`u`-independent normalizing constant times `priorPdf uPost SigmaPost u`. -/
theorem posteriorPdf_eq_gaussian {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {p : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (uPr : Fin M → ℝ) (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ)
    (d : Fin K → ℝ) (u : Fin M → ℝ) :
    let G := paramToObsMap obs stateMap
    let Gmat := paramToObsMatrix obs stateMap θ
    let SigmaPost := postCov σSq SigmaL SigmaPr Gmat
    let uPost := postMean σSq SigmaL SigmaPr uPr Gmat d
    let Cnorm := (Real.sqrt ((2 * Real.pi * σSq) ^ K * SigmaL.det))⁻¹ *
      (Real.sqrt ((2 * Real.pi) ^ M * SigmaPr.det))⁻¹ *
      Real.sqrt ((2 * Real.pi) ^ M * SigmaPost.det) *
      Real.exp (-(1 / 2 : ℝ) * ((1 / σSq) * dataNorm SigmaL d ^ 2 +
        priorNorm SigmaPr uPr ^ 2 -
        weightedInner (postPrecision σSq SigmaL SigmaPr Gmat) uPost uPost))
    priorPdf uPr SigmaPr u * likelihood σSq SigmaL G θ d u =
      Cnorm * priorPdf uPost SigmaPost u := by
  intro G Gmat SigmaPost uPost Cnorm
  have hSigmaPost : SigmaPost.PosDef := posDef_postCov hσ hSigmaL hSigmaPr Gmat
  have hsqrt_pos : 0 < Real.sqrt ((2 * Real.pi) ^ M * SigmaPost.det) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) hSigmaPost.det_pos)
  have hGu : G θ u = Gmat *ᵥ u := (paramToObsMatrix_mulVec obs stateMap θ u).symm
  have hnorm_symm : dataNorm SigmaL (d - G θ u) = dataNorm SigmaL (Gmat *ᵥ u - d) := by
    rw [hGu]
    simpa [dataNorm_def, neg_sub] using weightedNorm_neg SigmaL⁻¹ (Gmat *ᵥ u - d)
  have hcs := posterior_completion_of_square hσ hSigmaL hSigmaPr uPr Gmat d u
  have hexp_eq :
      -(1 / 2 : ℝ) * priorNorm SigmaPr (u - uPr) ^ 2 +
        (-(1 / (2 * σSq)) * dataNorm SigmaL (d - G θ u) ^ 2) =
      -(1 / 2 : ℝ) * ((1 / σSq) * dataNorm SigmaL d ^ 2 + priorNorm SigmaPr uPr ^ 2 -
        weightedInner (postPrecision σSq SigmaL SigmaPr Gmat) uPost uPost) +
        (-(1 / 2 : ℝ) * priorNorm SigmaPost (u - uPost) ^ 2) := by
    rw [hnorm_symm]
    have hhalf : -(1 / (2 * σSq)) * dataNorm SigmaL (Gmat *ᵥ u - d) ^ 2 =
        -(1 / 2 : ℝ) * ((1 / σSq) * dataNorm SigmaL (Gmat *ᵥ u - d) ^ 2) := by ring
    rw [hhalf]
    linarith [hcs]
  have hexp_prod :
      Real.exp (-(1 / 2 : ℝ) * priorNorm SigmaPr (u - uPr) ^ 2) *
        Real.exp (-(1 / (2 * σSq)) * dataNorm SigmaL (d - G θ u) ^ 2) =
      Real.exp (-(1 / 2 : ℝ) * ((1 / σSq) * dataNorm SigmaL d ^ 2 + priorNorm SigmaPr uPr ^ 2 -
        weightedInner (postPrecision σSq SigmaL SigmaPr Gmat) uPost uPost)) *
        Real.exp (-(1 / 2 : ℝ) * priorNorm SigmaPost (u - uPost) ^ 2) := by
    rw [← Real.exp_add, hexp_eq, Real.exp_add]
  have hcancel : Real.sqrt ((2 * Real.pi) ^ M * SigmaPost.det) *
      (Real.sqrt ((2 * Real.pi) ^ M * SigmaPost.det))⁻¹ = 1 :=
    mul_inv_cancel₀ hsqrt_pos.ne'
  simp only [priorPdf_def, likelihood_def, Cnorm]
  set a := (Real.sqrt ((2 * Real.pi * σSq) ^ K * SigmaL.det))⁻¹
  set b := (Real.sqrt ((2 * Real.pi) ^ M * SigmaPr.det))⁻¹
  set s := Real.sqrt ((2 * Real.pi) ^ M * SigmaPost.det)
  set eA := Real.exp (-(1 / 2 : ℝ) * priorNorm SigmaPr (u - uPr) ^ 2)
  set eB := Real.exp (-(1 / (2 * σSq)) * dataNorm SigmaL (d - G θ u) ^ 2)
  set eC := Real.exp (-(1 / 2 : ℝ) * ((1 / σSq) * dataNorm SigmaL d ^ 2 +
    priorNorm SigmaPr uPr ^ 2 -
    weightedInner (postPrecision σSq SigmaL SigmaPr Gmat) uPost uPost))
  set eD := Real.exp (-(1 / 2 : ℝ) * priorNorm SigmaPost (u - uPost) ^ 2)
  calc b * eA * (a * eB) = a * b * (eA * eB) := by ring
    _ = a * b * (eC * eD) := by rw [hexp_prod]
    _ = a * b * 1 * eC * eD := by ring
    _ = a * b * (s * s⁻¹) * eC * eD := by rw [hcancel]
    _ = a * b * s * eC * (s⁻¹ * eD) := by ring

end Posterior

end Papers.arxiv_2301_12019
