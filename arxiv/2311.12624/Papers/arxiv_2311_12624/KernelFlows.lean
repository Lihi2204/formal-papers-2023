module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boumediene Hamzi, Marcus Hutter, Houman
   Owhadi, "Bridging Algorithmic Information Theory and Machine Learning: A New Approach to
   Kernel Learning", arXiv:2311.12624 (v1), https://arxiv.org/abs/2311.12624, DOI:
   https://doi.org/10.13140/RG.2.2.36344.01285 10.1016/j.physd.2024.134153. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.Statistics.Bayesian.OrdinaryKriging
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2311_12624.KernelExamples
public import Papers.arxiv_2311_12624.OptimalRecovery
public import Papers.arxiv_2311_12624.ReproducingKernels
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Kernel Flows and Gaussian Processes (Section 2)

Formalization of Section 2 (lines 123–206) of Boumediene Hamzi, Marcus
Hutter, and Houman Owhadi, *"Bridging Algorithmic Information Theory and Machine Learning: A New
Approach to Kernel Learning"* (`arXiv:2311.12624v1`), building on the optimal recovery minimax game
and classical representer theorem formalized in `Papers.arxiv_2311_12624.OptimalRecovery`:

1. **Kernel Flows relative error $\rho$ and nested-subset Pythagoras**:
   - Kernel Flows loss `kernelFlowsRelError`, nested-subset orthogonality
     (`inner_sub_interpolant_subset`), Pythagorean identity (`norm_sq_interpolant_pythagoras`),
     and norm-ratio / quadratic-form identities (`kernelFlowsRelError_eq_one_sub_norm_sq`,
     `kernelFlowsRelError_eq_one_sub_quadForm`).
2. **Pointwise Kriging variance, power function, and local error estimate**:
   - Kriging variance `krigingVariance`, bridges to `ProbabilityTheory.simpleKrigingVar`
     (`krigingVariance_eq_simpleKrigingVar`) and `RKHS.powerFunction`
     (`sqrt_krigingVariance_eq_powerFunction`), residual kernel-section norm identity
     (`krigingVariance_eq_norm_sq_sub`), and pointwise error bounds
     (`kriging_pointwise_error_bound`).
3. **Multivariate Gaussian conditioning, Schur complement, and log-likelihood ratio**:
   - Multivariate normal log-density `mvnLogDensity` and conditional log-density
     `mvnCondLogDensity`, bridges to `TauCeti.Probability.multivariateGaussianPDFReal`,
     `EuclideanSpace.gaussianCondMean`, and `Matrix.gaussianCondCov`
     (`mvnLogDensity_eq_log_multivariateGaussianPDFReal`,
     `mvnCondLogDensity_eq_log_multivariateGaussianPDFReal`), block quadratic-form
     Schur-complement decomposition (`quadForm_fromBlocks_eq_add_schurComplement`), chain rule
     (`mvnLogDensity_fromBlocks_eq_add`), and exact mode-normalized log-likelihood ratio identity
     for Kernel Flows (`kernelFlowsRelError_eq_logLikelihoodRatio`).
4. **Section 2 Gaussian process posterior mean erratum disproof and repair**:
   - Counterexample `section2_gp_mean_counterexample` showing that a centered Gaussian process
     conditioned on observations does not have posterior mean `K(x, x)`.
   - Repaired posterior mean and variance characterization `section2_gp_posterior_repaired`.

## Source correspondence

* `main_accepted_29032024_arxiv.tex`:
  - Minimax game, quadratic operator
    representation, and classical representer theorem (Eq. (4),
    lines 126–155): formalized in `Papers.arxiv_2311_12624.OptimalRecovery`.
  - Kernel Flows relative error $\rho$ (lines 157–171, 195): `kernelFlowsRelError`,
    `inner_sub_interpolant_subset`, `norm_sq_interpolant_pythagoras`,
    `kernelFlowsRelError_eq_one_sub_norm_sq`, `kernelFlowsRelError_eq_one_sub_quadForm`.
  - Pointwise Kriging variance and error estimate
    (Eq. (7), lines 172–175): `krigingVariance`,
    `krigingVariance_eq_simpleKrigingVar`, `sqrt_krigingVariance_eq_powerFunction`,
    `krigingVariance_eq_norm_sq_sub`, `kriging_pointwise_error_bound`.
  - Gaussian conditioning and log-likelihood ratio (lines 193–206): `mvnLogDensity`,
    `mvnCondLogDensity`, `mvnLogDensity_eq_log_multivariateGaussianPDFReal`,
    `mvnCondLogDensity_eq_log_multivariateGaussianPDFReal`,
    `quadForm_fromBlocks_eq_add_schurComplement`, `mvnLogDensity_neg_two_mul`,
    `mvnLogDensity_fromBlocks_eq_add`, `kernelFlowsRelError_eq_logLikelihoodRatio`.
  - GP posterior mean erratum and repair (line 191): `section2_gp_mean_counterexample`,
    `section2_gp_posterior_repaired`.

## Formalization Notes

* **Section 2 (line 191)**: Claims the conditional Gaussian process given observations $Y^f$ at
  $X^f$ has mean $K(x, x)$. For a centered Gaussian process $\xi \sim \mathcal{GP}(0, K)$, the
  posterior mean is instead the Kriging interpolant $K(x, X^f) K(X^f, X^f)^{-1} Y^f$. Disproved
  on `EuclideanSpace ℝ (Fin 1)` with `gaussianKernel 1` by `section2_gp_mean_counterexample` and
  repaired in `section2_gp_posterior_repaired`.
-/

public section

open InnerProductSpace Submodule
open scoped Matrix Real RealInnerProductSpace

namespace Papers.arxiv_2311_12624

/-! ### 1. Kernel Flows Relative Error and Nested-Subset Pythagoras -/

section KernelFlowsLoss

/-- Kernel Flows relative error `ρ = ‖vF - vS‖² / ‖vF‖²`. -/
@[expose, nolint defsWithUnderscore] noncomputable def kernelFlowsRelError
    {H : Type*} [NormedAddCommGroup H]
    (vF vS : H) : ℝ :=
  ‖vF - vS‖ ^ 2 / ‖vF‖ ^ 2

/-- Unfolding equation for `kernelFlowsRelError`. -/
theorem kernelFlowsRelError_def {H : Type*} [NormedAddCommGroup H] (vF vS : H) :
    kernelFlowsRelError vF vS = ‖vF - vS‖ ^ 2 / ‖vF‖ ^ 2 := rfl

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FunLike H X ℝ] {K : X → X → ℝ}

/-- Nested-subset orthogonality: for a subsample embedding `ι : Fin M ↪ Fin N` (including the
half-dataset case `N = 2 * M`), `⟪vF - vS, vS⟫_ℝ = 0`. -/
theorem inner_sub_interpolant_subset {N M : ℕ} (hH : IsClassicalRKHS H K)
    (x : Fin N → X) (y : Fin N → ℝ) (hdetF : IsUnit (kernelGram K x).det)
    (ι : Fin M ↪ Fin N) (hdetS : IsUnit (kernelGram K (x ∘ ι)).det) :
    ⟪rkhsInterpolant hH x y - rkhsInterpolant hH (x ∘ ι) (y ∘ ι),
      rkhsInterpolant hH (x ∘ ι) (y ∘ ι)⟫_ℝ = 0 := by
  have hvS_mem : rkhsInterpolant hH (x ∘ ι) (y ∘ ι) ∈
      Submodule.span ℝ (Set.range fun k : Fin M ↦ classicalKerFun hH ((x ∘ ι) k)) := by
    rw [rkhsInterpolant_def]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact inner_sub_rkhsInterpolant_eq_zero hH (x ∘ ι) (y ∘ ι) hdetS
    (rkhsInterpolant hH x y) (fun k ↦ rkhsInterpolant_eq_at_node hH x y hdetF (ι k))
    _ hvS_mem

/-- Nested-subset Pythagorean identity: `‖vF‖² = ‖vF - vS‖² + ‖vS‖²`. -/
theorem norm_sq_interpolant_pythagoras {N M : ℕ} (hH : IsClassicalRKHS H K)
    (x : Fin N → X) (y : Fin N → ℝ) (hdetF : IsUnit (kernelGram K x).det)
    (ι : Fin M ↪ Fin N) (hdetS : IsUnit (kernelGram K (x ∘ ι)).det) :
    ‖rkhsInterpolant hH x y‖ ^ 2 =
      ‖rkhsInterpolant hH x y - rkhsInterpolant hH (x ∘ ι) (y ∘ ι)‖ ^ 2 +
        ‖rkhsInterpolant hH (x ∘ ι) (y ∘ ι)‖ ^ 2 :=
  norm_sq_eq_sub_add_rkhsInterpolant hH (x ∘ ι) (y ∘ ι) hdetS
    (rkhsInterpolant hH x y) (fun k ↦ rkhsInterpolant_eq_at_node hH x y hdetF (ι k))

/-- Norm-ratio identity and `[0, 1]` bounds for the Kernel Flows relative error `ρ`. -/
theorem kernelFlowsRelError_eq_one_sub_norm_sq {N M : ℕ} (hH : IsClassicalRKHS H K)
    (x : Fin N → X) (y : Fin N → ℝ) (hdetF : IsUnit (kernelGram K x).det)
    (ι : Fin M ↪ Fin N) (hdetS : IsUnit (kernelGram K (x ∘ ι)).det)
    (hvF : rkhsInterpolant hH x y ≠ 0) :
    kernelFlowsRelError (rkhsInterpolant hH x y) (rkhsInterpolant hH (x ∘ ι) (y ∘ ι)) =
      1 - ‖rkhsInterpolant hH (x ∘ ι) (y ∘ ι)‖ ^ 2 / ‖rkhsInterpolant hH x y‖ ^ 2 ∧
    0 ≤ kernelFlowsRelError (rkhsInterpolant hH x y) (rkhsInterpolant hH (x ∘ ι) (y ∘ ι)) ∧
    kernelFlowsRelError (rkhsInterpolant hH x y) (rkhsInterpolant hH (x ∘ ι) (y ∘ ι)) ≤ 1 := by
  set vF := rkhsInterpolant hH x y
  set vS := rkhsInterpolant hH (x ∘ ι) (y ∘ ι)
  have hpyth := norm_sq_interpolant_pythagoras hH x y hdetF ι hdetS
  have hvF_pos : 0 < ‖vF‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvF)
  have hdiff : ‖vF - vS‖ ^ 2 = ‖vF‖ ^ 2 - ‖vS‖ ^ 2 := by linarith
  have heq : kernelFlowsRelError vF vS = 1 - ‖vS‖ ^ 2 / ‖vF‖ ^ 2 := by
    rw [kernelFlowsRelError_def, hdiff, sub_div, div_self hvF_pos.ne']
  have hnonneg : 0 ≤ kernelFlowsRelError vF vS := by
    rw [kernelFlowsRelError_def]
    positivity
  have hle_one : kernelFlowsRelError vF vS ≤ 1 := by
    rw [heq]
    have hq_nn : 0 ≤ ‖vS‖ ^ 2 / ‖vF‖ ^ 2 := by positivity
    linarith
  exact ⟨heq, hnonneg, hle_one⟩

/-- Quadratic-form identity for the Kernel Flows relative error `ρ` in terms of the full and
subset inverse Gram matrices. -/
theorem kernelFlowsRelError_eq_one_sub_quadForm {N M : ℕ} (hH : IsClassicalRKHS H K)
    (x : Fin N → X) (y : Fin N → ℝ) (hdetF : IsUnit (kernelGram K x).det)
    (ι : Fin M ↪ Fin N) (hdetS : IsUnit (kernelGram K (x ∘ ι)).det)
    (hq : y ⬝ᵥ ((kernelGram K x)⁻¹ *ᵥ y) ≠ 0) :
    kernelFlowsRelError (rkhsInterpolant hH x y) (rkhsInterpolant hH (x ∘ ι) (y ∘ ι)) =
      1 - ((y ∘ ι) ⬝ᵥ ((kernelGram K (x ∘ ι))⁻¹ *ᵥ (y ∘ ι))) /
        (y ⬝ᵥ ((kernelGram K x)⁻¹ *ᵥ y)) := by
  have hnormF := rkhsInterpolant_norm_sq hH x y hdetF
  have hnormS := rkhsInterpolant_norm_sq hH (x ∘ ι) (y ∘ ι) hdetS
  have hvF : rkhsInterpolant hH x y ≠ 0 := by
    intro h0
    rw [h0, norm_zero, sq, mul_zero] at hnormF
    exact hq hnormF.symm
  rw [(kernelFlowsRelError_eq_one_sub_norm_sq hH x y hdetF ι hdetS hvF).1, hnormF, hnormS]

end KernelFlowsLoss

/-! ### 2. Pointwise Kriging Variance, Power Function, and Local Error Estimate -/

section KrigingVarianceAndError

/-- Pointwise Kriging variance `σ²(x) = K(x, x) - K(x, X^f) K(X^f, X^f)⁻¹ K(X^f, x)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def krigingVariance
    {X : Type*} {N : ℕ} (K : X → X → ℝ)
    (xF : Fin N → X) (x : X) : ℝ :=
  K x x - (fun i ↦ K x (xF i)) ⬝ᵥ ((kernelGram K xF)⁻¹ *ᵥ (fun i ↦ K (xF i) x))

/-- Unfolding equation for `krigingVariance`. -/
theorem krigingVariance_def {X : Type*} {N : ℕ} (K : X → X → ℝ) (xF : Fin N → X) (x : X) :
    krigingVariance K xF x =
      K x x - (fun i ↦ K x (xF i)) ⬝ᵥ ((kernelGram K xF)⁻¹ *ᵥ (fun i ↦ K (xF i) x)) := rfl

/-- When `K` is symmetric and `K x x = 1` (correlation kernel), `krigingVariance K xF x` coincides
directly with `ProbabilityTheory.simpleKrigingVar (kernelGram K xF) (fun i ↦ K x (xF i)) 1`. -/
theorem krigingVariance_eq_simpleKrigingVar_of_diag_one {X : Type*} {N : ℕ}
    (K : X → X → ℝ) (hsymm : ∀ a b : X, K a b = K b a)
    (xF : Fin N → X) (x : X) (hxx : K x x = 1) :
    krigingVariance K xF x =
      ProbabilityTheory.simpleKrigingVar (kernelGram K xF) (fun i ↦ K x (xF i)) 1 := by
  rw [krigingVariance_def, ProbabilityTheory.simpleKrigingVar_def, hxx, one_mul]
  have hcol : (fun i : Fin N ↦ K (xF i) x) = fun i : Fin N ↦ K x (xF i) :=
    funext fun i ↦ hsymm (xF i) x
  rw [hcol]

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FunLike H X ℝ] {K : X → X → ℝ}

/-- General bridge between `krigingVariance K xF x` and `ProbabilityTheory.simpleKrigingVar`:
for any classical RKHS kernel `K`, `krigingVariance K xF x` equals
`ProbabilityTheory.simpleKrigingVar (kernelGram K xF) ((√(K x x))⁻¹ • fun i ↦ K x (xF i)) (K x x)`.
-/
theorem krigingVariance_eq_simpleKrigingVar {N : ℕ} (hH : IsClassicalRKHS H K)
    (xF : Fin N → X) (x : X) :
    krigingVariance K xF x =
      ProbabilityTheory.simpleKrigingVar (kernelGram K xF)
        ((Real.sqrt (K x x))⁻¹ • fun i ↦ K x (xF i)) (K x x) := by
  have hdiag_nn : 0 ≤ K x x := by
    rw [← inner_classicalKerFun hH x x, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  rw [krigingVariance_def, ProbabilityTheory.simpleKrigingVar_def]
  rcases hdiag_nn.eq_or_lt with h0 | hpos
  · have hker0 : classicalKerFun hH x = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq,
        inner_classicalKerFun hH x x, ← h0]
    have hvec0 : (fun i : Fin N ↦ K x (xF i)) = 0 := by
      ext i
      rw [← inner_classicalKerFun hH x (xF i), hker0, inner_zero_left, Pi.zero_apply]
    rw [← h0, hvec0, zero_dotProduct, sub_zero, zero_mul]
  · have hcol_symm : (fun i : Fin N ↦ K (xF i) x) = fun i : Fin N ↦ K x (xF i) :=
      funext fun i ↦ reproducingKernel_symm hH (xF i) x
    rw [hcol_symm, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hmul : K x x * ((Real.sqrt (K x x))⁻¹ * (Real.sqrt (K x x))⁻¹) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hdiag_nn, mul_inv_cancel₀ hpos.ne']
    have hquad : K x x * (1 - (Real.sqrt (K x x))⁻¹ * ((Real.sqrt (K x x))⁻¹ *
        ((fun i ↦ K x (xF i)) ⬝ᵥ ((kernelGram K xF)⁻¹ *ᵥ (fun i ↦ K x (xF i)))))) =
        K x x - (K x x * ((Real.sqrt (K x x))⁻¹ * (Real.sqrt (K x x))⁻¹)) *
          ((fun i ↦ K x (xF i)) ⬝ᵥ ((kernelGram K xF)⁻¹ *ᵥ (fun i ↦ K x (xF i)))) := by
      ring
    rw [hquad, hmul, one_mul]

/-- Residual kernel-section norm identity: when `kernelGram K xF` is invertible,
`krigingVariance K xF x = ‖classicalKerFun hH x - kProj‖ ^ 2 ≥ 0`, where
`kProj = rkhsInterpolant hH xF (fun i ↦ K (xF i) x)`. -/
theorem krigingVariance_eq_norm_sq_sub {N : ℕ} (hH : IsClassicalRKHS H K)
    (xF : Fin N → X) (hdet : IsUnit (kernelGram K xF).det) (x : X) :
    krigingVariance K xF x =
      ‖classicalKerFun hH x - rkhsInterpolant hH xF (fun i ↦ K (xF i) x)‖ ^ 2 ∧
    0 ≤ krigingVariance K xF x := by
  set kProj := rkhsInterpolant hH xF (fun i ↦ K (xF i) x)
  have hinterp : ∀ i : Fin N, classicalKerFun hH x (xF i) = K (xF i) x := fun i ↦ by
    rw [classicalKerFun_apply, reproducingKernel_symm hH]
  have hpyth := norm_sq_eq_sub_add_rkhsInterpolant hH xF (fun i ↦ K (xF i) x) hdet
    (classicalKerFun hH x) hinterp
  have hnorm_x : ‖classicalKerFun hH x‖ ^ 2 = K x x := by
    rw [← real_inner_self_eq_norm_sq, inner_classicalKerFun hH x x]
  have hnorm_proj : ‖kProj‖ ^ 2 =
      (fun i ↦ K x (xF i)) ⬝ᵥ ((kernelGram K xF)⁻¹ *ᵥ (fun i ↦ K (xF i) x)) := by
    rw [rkhsInterpolant_norm_sq hH xF (fun i ↦ K (xF i) x) hdet]
    congr 1
    ext i
    exact reproducingKernel_symm hH (xF i) x
  have heq : krigingVariance K xF x = ‖classicalKerFun hH x - kProj‖ ^ 2 := by
    rw [krigingVariance_def, ← hnorm_x, ← hnorm_proj]
    linarith
  exact ⟨heq, heq ▸ sq_nonneg _⟩

/-- Bridge between `Real.sqrt (krigingVariance K xF x)` and `RKHS.powerFunction`: for any
classical RKHS `H` with kernel `K` and invertible nodal Gram matrix `kernelGram K xF`, the square
root of the Kriging variance at `x` coincides with the RKHS power function of the induced Mathlib
`RKHS ℝ H X ℝ` structure. -/
theorem sqrt_krigingVariance_eq_powerFunction {N : ℕ} (hH : IsClassicalRKHS H K)
    (xF : Fin N → X) (hdet : IsUnit (kernelGram K xF).det) (x : X) :
    ∃ (inst : RKHS ℝ H X ℝ),
      (∀ (f : H) (z : X),
        @DFunLike.coe H X (fun _ ↦ ℝ) (@RKHS.instFunLike ℝ H X ℝ _ _ _ _ _ inst) f z = f z) ∧
      (∀ a b : X, @RKHS.kernel ℝ _ X ℝ _ _ H _ _ inst _ _ a b 1 = K a b) ∧
      Real.sqrt (krigingVariance K xF x) =
        @RKHS.powerFunction X H _ _ _ inst (Fin N) _ xF x := by
  obtain ⟨inst, hcoe, hker⟩ := exists_rkhs_of_isClassicalRKHS hH
  have hkerFun (z : X) :
      @RKHS.kerFun ℝ _ X ℝ _ _ H _ _ inst _ _ z 1 = classicalKerFun hH z := by
    refine ext_inner_right ℝ fun f ↦ ?_
    rw [@RKHS.kerFun_inner ℝ _ X ℝ _ _ H _ _ inst _ _ z 1 f]
    simp only [RCLike.inner_apply', RCLike.conj_to_real, one_mul, inner_classicalKerFun_left]
    exact hcoe f z
  set kProj := rkhsInterpolant hH xF (fun i ↦ K (xF i) x)
  have hsqrt : Real.sqrt (krigingVariance K xF x) = ‖classicalKerFun hH x - kProj‖ := by
    rw [(krigingVariance_eq_norm_sq_sub hH xF hdet x).1, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨inst, hcoe, hker, ?_⟩
  rw [hsqrt, @RKHS.powerFunction_def X H _ _ _ inst (Fin N) _ xF x]
  simp_rw [hkerFun]
  let S := Set.range fun u : Fin N → ℝ ↦
    ‖classicalKerFun hH x - ∑ j : Fin N, u j • classicalKerFun hH (xF j)‖
  let u₀ : Fin N → ℝ := fun j ↦ ∑ i : Fin N, K (xF i) x * (kernelGram K xF)⁻¹ i j
  have hu₀_eq : ∑ j : Fin N, u₀ j • classicalKerFun hH (xF j) = kProj := by
    dsimp only [u₀, kProj]
    rw [rkhsInterpolant_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_smul]
  have hmem : ‖classicalKerFun hH x - kProj‖ ∈ S := ⟨u₀, by dsimp only; rw [hu₀_eq]⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
  refine le_antisymm ?_ (csInf_le hbdd hmem)
  refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨u, rfl⟩
  set w := ∑ j : Fin N, u j • classicalKerFun hH (xF j)
  have hkProj_mem : kProj ∈
      Submodule.span ℝ (Set.range fun j : Fin N ↦ classicalKerFun hH (xF j)) := by
    dsimp only [kProj]
    rw [rkhsInterpolant_def]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hw_mem : w ∈
      Submodule.span ℝ (Set.range fun j : Fin N ↦ classicalKerFun hH (xF j)) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hinterp : ∀ i : Fin N, classicalKerFun hH x (xF i) = K (xF i) x := fun i ↦ by
    rw [classicalKerFun_apply, reproducingKernel_symm hH]
  have horth : ⟪classicalKerFun hH x - kProj, kProj - w⟫_ℝ = 0 :=
    inner_sub_rkhsInterpolant_eq_zero hH xF (fun i ↦ K (xF i) x) hdet
      (classicalKerFun hH x) hinterp (kProj - w) (Submodule.sub_mem _ hkProj_mem hw_mem)
  have hdecomp : classicalKerFun hH x - w = (classicalKerFun hH x - kProj) + (kProj - w) := by
    abel
  have hpyth : ‖classicalKerFun hH x - w‖ ^ 2 =
      ‖classicalKerFun hH x - kProj‖ ^ 2 + ‖kProj - w‖ ^ 2 := by
    nth_rw 1 [hdecomp]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hsq : ‖classicalKerFun hH x - kProj‖ ^ 2 ≤ ‖classicalKerFun hH x - w‖ ^ 2 := by
    linarith [sq_nonneg ‖kProj - w‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Pointwise Kriging error estimate: for any `u ∈ H` interpolating `y` at `xF`,
`|u x - v*(x)| ≤ σ(x) ‖u - v*‖` and `|u x - v*(x)| ≤ σ(x) ‖u‖`. -/
theorem kriging_pointwise_error_bound {N : ℕ} (hH : IsClassicalRKHS H K)
    (xF : Fin N → X) (hdet : IsUnit (kernelGram K xF).det) (u : H)
    (y : Fin N → ℝ) (hu : ∀ i : Fin N, u (xF i) = y i) (x : X) :
    |u x - rkhsInterpolant hH xF y x| ≤
      Real.sqrt (krigingVariance K xF x) * ‖u - rkhsInterpolant hH xF y‖ ∧
    |u x - rkhsInterpolant hH xF y x| ≤
      Real.sqrt (krigingVariance K xF x) * ‖u‖ := by
  set vF := rkhsInterpolant hH xF y
  set kProj := rkhsInterpolant hH xF (fun i ↦ K (xF i) x)
  have hkProj_mem : kProj ∈
      Submodule.span ℝ (Set.range fun i : Fin N ↦ classicalKerFun hH (xF i)) := by
    dsimp only [kProj]
    rw [rkhsInterpolant_def]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have horth : ⟪u - vF, kProj⟫_ℝ = 0 :=
    inner_sub_rkhsInterpolant_eq_zero hH xF y hdet u hu kProj hkProj_mem
  have hrepr : u x - vF x = ⟪u - vF, classicalKerFun hH x - kProj⟫_ℝ := by
    rw [inner_sub_right, horth, sub_zero, inner_sub_left,
      inner_classicalKerFun_right, inner_classicalKerFun_right]
  have hvar := (krigingVariance_eq_norm_sq_sub hH xF hdet x).1
  have hsqrt : ‖classicalKerFun hH x - kProj‖ = Real.sqrt (krigingVariance K xF x) := by
    rw [hvar, Real.sqrt_sq (norm_nonneg _)]
  have hb1 : |u x - vF x| ≤ Real.sqrt (krigingVariance K xF x) * ‖u - vF‖ := by
    rw [hrepr, ← hsqrt, mul_comm]
    exact abs_real_inner_le_norm (u - vF) (classicalKerFun hH x - kProj)
  have hpyth := norm_sq_eq_sub_add_rkhsInterpolant hH xF y hdet u hu
  have hdiff_le : ‖u - vF‖ ≤ ‖u‖ := by
    have hsq : ‖u - vF‖ ^ 2 ≤ ‖u‖ ^ 2 := by linarith [sq_nonneg ‖vF‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hb2 : |u x - vF x| ≤ Real.sqrt (krigingVariance K xF x) * ‖u‖ :=
    hb1.trans (mul_le_mul_of_nonneg_left hdiff_le (Real.sqrt_nonneg _))
  exact ⟨hb1, hb2⟩

end KrigingVarianceAndError

/-! ### 3. Multivariate Gaussian Conditioning, Schur Complement, and Log-Likelihood Ratio -/

section GaussianConditioning

/-- Multivariate centered Gaussian log-density
`log p(y) = -(d / 2) log(2π) - (1 / 2) log det(C) - (1 / 2) yᵀ C⁻¹ y`. -/
@[expose, nolint defsWithUnderscore] noncomputable def mvnLogDensity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (y : ι → ℝ) : ℝ :=
  -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) - 1 / 2 * Real.log C.det -
    1 / 2 * (y ⬝ᵥ (C⁻¹ *ᵥ y))

/-- Unfolding equation for `mvnLogDensity`. -/
theorem mvnLogDensity_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (y : ι → ℝ) :
    mvnLogDensity C y =
      -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) - 1 / 2 * Real.log C.det -
        1 / 2 * (y ⬝ᵥ (C⁻¹ *ᵥ y)) := rfl

/-- Scaling by `-2` extracts the quadratic form plus log-determinant normalization terms. -/
theorem mvnLogDensity_neg_two_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (y : ι → ℝ) :
    -2 * mvnLogDensity C y =
      y ⬝ᵥ (C⁻¹ *ᵥ y) + (Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log C.det := by
  rw [mvnLogDensity_def]
  ring

/-- Conditional Gaussian log-density `log p(y_w | y_v)` with conditional mean
`μ_{w|v} = C_vwᵀ C_vv⁻¹ y_v` and Schur-complement covariance `S = C_ww - C_vwᵀ C_vv⁻¹ C_vw`. -/
@[expose, nolint defsWithUnderscore] noncomputable def mvnCondLogDensity {m k : ℕ}
    (C_vv : Matrix (Fin m) (Fin m) ℝ) (C_vw : Matrix (Fin m) (Fin k) ℝ)
    (C_ww : Matrix (Fin k) (Fin k) ℝ) (y_v : Fin m → ℝ) (y_w : Fin k → ℝ) : ℝ :=
  mvnLogDensity (C_ww - C_vwᵀ * C_vv⁻¹ * C_vw) (y_w - C_vwᵀ *ᵥ (C_vv⁻¹ *ᵥ y_v))

/-- Unfolding equation for `mvnCondLogDensity`. -/
theorem mvnCondLogDensity_def {m k : ℕ}
    (C_vv : Matrix (Fin m) (Fin m) ℝ) (C_vw : Matrix (Fin m) (Fin k) ℝ)
    (C_ww : Matrix (Fin k) (Fin k) ℝ) (y_v : Fin m → ℝ) (y_w : Fin k → ℝ) :
    mvnCondLogDensity C_vv C_vw C_ww y_v y_w =
      mvnLogDensity (C_ww - C_vwᵀ * C_vv⁻¹ * C_vw)
        (y_w - C_vwᵀ *ᵥ (C_vv⁻¹ *ᵥ y_v)) := rfl

private lemma posDef_topLeft_of_fromBlocks {m k : ℕ}
    {C_vv : Matrix (Fin m) (Fin m) ℝ} {C_vw : Matrix (Fin m) (Fin k) ℝ}
    {C_ww : Matrix (Fin k) (Fin k) ℝ}
    (hC : (Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww).PosDef) :
    C_vv.PosDef := by
  have hsub := hC.submatrix Sum.inl_injective
  have heq : (Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww).submatrix Sum.inl Sum.inl = C_vv := by
    ext i j
    rfl
  rwa [heq] at hsub

private lemma posDef_botRight_of_fromBlocks {m k : ℕ}
    {C_vv : Matrix (Fin m) (Fin m) ℝ} {C_vw : Matrix (Fin m) (Fin k) ℝ}
    {C_ww : Matrix (Fin k) (Fin k) ℝ}
    (hC : (Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww).PosDef) :
    C_ww.PosDef := by
  have hsub := hC.submatrix Sum.inr_injective
  have heq : (Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww).submatrix Sum.inr Sum.inr = C_ww := by
    ext i j
    rfl
  rwa [heq] at hsub

private lemma posDef_schurComplement_of_fromBlocks {m k : ℕ}
    {C_vv : Matrix (Fin m) (Fin m) ℝ} {C_vw : Matrix (Fin m) (Fin k) ℝ}
    {C_ww : Matrix (Fin k) (Fin k) ℝ}
    (hC : (Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww).PosDef) :
    (C_ww - C_vwᵀ * C_vv⁻¹ * C_vw).PosDef := by
  have hC_vv := posDef_topLeft_of_fromBlocks hC
  have hC_ww := posDef_botRight_of_fromBlocks hC
  have hconj : (C_vwᵀ * C_vv⁻¹ * C_vw).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_mul C_vw hC_vv.inv.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hC_ww.isHermitian.sub hconj) fun w hw ↦ ?_
  have : Invertible C_vv := hC_vv.isUnit.invertible
  let u : Fin m ⊕ Fin k → ℝ := Sum.elim (-((C_vv⁻¹ * C_vw) *ᵥ w)) w
  have hu : u ≠ 0 := fun h0 ↦ hw (funext fun j ↦ congrFun h0 (Sum.inr j))
  have hpos : 0 < u ⬝ᵥ (Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww *ᵥ u) := by
    simpa using hC.dotProduct_mulVec_pos hu
  have hschur := Matrix.schur_complement_eq₁₁ C_vw C_ww (-((C_vv⁻¹ * C_vw) *ᵥ w)) w
    hC_vv.isHermitian
  simp only [star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial, neg_add_cancel,
    Matrix.zero_vecMul, zero_dotProduct, zero_add, ← Matrix.dotProduct_mulVec] at hschur
  rwa [hschur] at hpos

/-- Bridge between `mvnLogDensity` and `TauCeti.Probability.multivariateGaussianPDFReal`: for
any positive-definite covariance matrix `C : Matrix ι ι ℝ` and vector `y : ι → ℝ`,
`mvnLogDensity C y` equals
`Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 C (WithLp.toLp 2 y))`. -/
theorem mvnLogDensity_eq_log_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosDef) (y : ι → ℝ) :
    mvnLogDensity C y =
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 C (WithLp.toLp 2 y)) := by
  rw [mvnLogDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdet : 0 < C.det := hC.det_pos
  have h1 : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := Real.rpow_pos_of_pos hpi _
  have h2 : 0 < C.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdet _
  have hquad :
      ⟪WithLp.toLp 2 y - 0, C⁻¹.toEuclideanLin (WithLp.toLp 2 y - 0)⟫_ℝ = y ⬝ᵥ (C⁻¹ *ᵥ y) := by
    rw [sub_zero, PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (C⁻¹ *ᵥ y) i * y i = y i * (C⁻¹ *ᵥ y) i
    ring
  rw [hquad, Real.log_mul (mul_pos h1 h2).ne' (Real.exp_pos _).ne',
    Real.log_mul h1.ne' h2.ne', Real.log_rpow hpi, Real.log_rpow hdet, Real.log_exp]
  ring

/-- Bridge between `mvnCondLogDensity` and `TauCeti.Probability`'s conditional Gaussian
parameters `EuclideanSpace.gaussianCondMean` and `Matrix.gaussianCondCov`: when the joint
covariance block matrix `Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww` is positive definite,
`mvnCondLogDensity C_vv C_vw C_ww y_v y_w` equals the log of
`TauCeti.Probability.multivariateGaussianPDFReal` evaluated at `WithLp.toLp 2 y_w` with mean
`(0 : EuclideanSpace ℝ (Fin k ⊕ Fin m)).gaussianCondMean S_joint (WithLp.toLp 2 y_v)` and
covariance `S_joint.gaussianCondCov`, where `S_joint = Matrix.fromBlocks C_ww C_vwᵀ C_vw C_vv`. -/
theorem mvnCondLogDensity_eq_log_multivariateGaussianPDFReal {m k : ℕ}
    (C_vv : Matrix (Fin m) (Fin m) ℝ) (C_vw : Matrix (Fin m) (Fin k) ℝ)
    (C_ww : Matrix (Fin k) (Fin k) ℝ)
    (hC : (Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww).PosDef)
    (y_v : Fin m → ℝ) (y_w : Fin k → ℝ) :
    let S_joint : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
      Matrix.fromBlocks C_ww C_vwᵀ C_vw C_vv
    mvnCondLogDensity C_vv C_vw C_ww y_v y_w =
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        ((0 : EuclideanSpace ℝ (Fin k ⊕ Fin m)).gaussianCondMean S_joint (WithLp.toLp 2 y_v))
        S_joint.gaussianCondCov (WithLp.toLp 2 y_w)) := by
  dsimp only
  have hC_vv : C_vv.PosDef := posDef_topLeft_of_fromBlocks hC
  have hS : (C_ww - C_vwᵀ * C_vv⁻¹ * C_vw).PosDef := posDef_schurComplement_of_fromBlocks hC
  set S_joint : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
    Matrix.fromBlocks C_ww C_vwᵀ C_vw C_vv
  have hS11 : S_joint.submatrix Sum.inl Sum.inl = C_ww := by ext i j; rfl
  have hS12 : S_joint.submatrix Sum.inl Sum.inr = C_vwᵀ := by ext i j; rfl
  have hS21 : S_joint.submatrix Sum.inr Sum.inl = C_vw := by ext i j; rfl
  have hS22 : S_joint.submatrix Sum.inr Sum.inr = C_vv := by ext i j; rfl
  have hC22_pd : (S_joint.submatrix Sum.inr Sum.inr).PosDef := hS22.symm ▸ hC_vv
  have hcov : S_joint.gaussianCondCov = C_ww - C_vwᵀ * C_vv⁻¹ * C_vw := by
    rw [Matrix.gaussianCondCov_of_posDef hC22_pd, hS11, hS12, hS21, hS22]
  have hmean :
      (0 : EuclideanSpace ℝ (Fin k ⊕ Fin m)).gaussianCondMean S_joint (WithLp.toLp 2 y_v) =
        WithLp.toLp 2 (C_vwᵀ *ᵥ (C_vv⁻¹ *ᵥ y_v)) := by
    rw [EuclideanSpace.gaussianCondMean_of_posDef _ hC22_pd]
    ext j
    simp [hS12, hS22, Matrix.mulVec_mulVec]
  rw [mvnCondLogDensity_def, mvnLogDensity_eq_log_multivariateGaussianPDFReal hS,
    TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def, hcov, hmean]
  dsimp only
  have hdiff :
      WithLp.toLp 2 y_w - WithLp.toLp 2 (C_vwᵀ *ᵥ (C_vv⁻¹ *ᵥ y_v)) =
        WithLp.toLp 2 (y_w - C_vwᵀ *ᵥ (C_vv⁻¹ *ᵥ y_v)) - 0 := by
    rw [sub_zero]
    ext j
    rfl
  rw [hdiff]

private lemma posDef_det_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : IsUnit A.det :=
  IsUnit.mk0 _ hA.det_pos.ne'

/-- Block quadratic-form Schur-complement decomposition: for any positive definite block matrix
`C = fromBlocks C_vv C_vw C_vwᵀ C_ww`, `[y_v; y_w]ᵀ C⁻¹ [y_v; y_w]` decomposes as
`y_vᵀ C_vv⁻¹ y_v + (y_w - C_vwᵀ C_vv⁻¹ y_v)ᵀ S⁻¹ (y_w - C_vwᵀ C_vv⁻¹ y_v)`
where `S = C_ww - C_vwᵀ C_vv⁻¹ C_vw`. -/
theorem quadForm_fromBlocks_eq_add_schurComplement {m k : ℕ}
    (C_vv : Matrix (Fin m) (Fin m) ℝ) (C_vw : Matrix (Fin m) (Fin k) ℝ)
    (C_ww : Matrix (Fin k) (Fin k) ℝ)
    (hC : (Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww).PosDef)
    (y_v : Fin m → ℝ) (y_w : Fin k → ℝ) :
    Sum.elim y_v y_w ⬝ᵥ
        ((Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww)⁻¹ *ᵥ Sum.elim y_v y_w) =
      y_v ⬝ᵥ (C_vv⁻¹ *ᵥ y_v) +
        (y_w - C_vwᵀ *ᵥ (C_vv⁻¹ *ᵥ y_v)) ⬝ᵥ
          ((C_ww - C_vwᵀ * C_vv⁻¹ * C_vw)⁻¹ *ᵥ (y_w - C_vwᵀ *ᵥ (C_vv⁻¹ *ᵥ y_v))) := by
  have hC_vv := posDef_topLeft_of_fromBlocks hC
  have hS := posDef_schurComplement_of_fromBlocks hC
  have : Invertible C_vv := hC_vv.isUnit.invertible
  set C := Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww
  set S := C_ww - C_vwᵀ * C_vv⁻¹ * C_vw
  set z : Fin m ⊕ Fin k → ℝ := C⁻¹ *ᵥ Sum.elim y_v y_w
  have hCz : C *ᵥ z = Sum.elim y_v y_w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (posDef_det_isUnit hC), Matrix.one_mulVec]
  set z_v : Fin m → ℝ := z ∘ Sum.inl
  set z_w : Fin k → ℝ := z ∘ Sum.inr
  have hz_elim : Sum.elim z_v z_w = z := Sum.elim_comp_inl_inr z
  have hblocks : Sum.elim y_v y_w =
      Sum.elim (C_vv *ᵥ z_v + C_vw *ᵥ z_w) (C_vwᵀ *ᵥ z_v + C_ww *ᵥ z_w) := by
    rw [← hCz, ← hz_elim, Matrix.fromBlocks_mulVec]
    rfl
  have hz1 : C_vv *ᵥ z_v + C_vw *ᵥ z_w = y_v :=
    funext fun i ↦ (congrFun hblocks (Sum.inl i)).symm
  have hz2 : C_vwᵀ *ᵥ z_v + C_ww *ᵥ z_w = y_w :=
    funext fun j ↦ (congrFun hblocks (Sum.inr j)).symm
  have hzv_sum : z_v + (C_vv⁻¹ * C_vw) *ᵥ z_w = C_vv⁻¹ *ᵥ y_v := by
    have h1 := congrArg (C_vv⁻¹ *ᵥ ·) hz1
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (posDef_det_isUnit hC_vv), Matrix.one_mulVec,
      Matrix.mulVec_mulVec] at h1
    exact h1
  have hzv_eq : z_v = C_vv⁻¹ *ᵥ y_v - (C_vv⁻¹ * C_vw) *ᵥ z_w :=
    eq_sub_of_add_eq hzv_sum
  have hSzw : S *ᵥ z_w = y_w - C_vwᵀ *ᵥ (C_vv⁻¹ *ᵥ y_v) := by
    have h2 := hz2
    rw [hzv_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h2
    dsimp only [S]
    rw [Matrix.sub_mulVec, Matrix.mul_assoc, ← h2, Matrix.mulVec_mulVec]
    abel
  have hzw_eq : z_w = S⁻¹ *ᵥ (y_w - C_vwᵀ *ᵥ (C_vv⁻¹ *ᵥ y_v)) := by
    have h3 := congrArg (S⁻¹ *ᵥ ·) hSzw
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (posDef_det_isUnit hS),
      Matrix.one_mulVec] at h3
  have hschur := Matrix.schur_complement_eq₁₁ C_vw C_ww z_v z_w hC_vv.isHermitian
  simp only [star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.dotProduct_mulVec] at hschur
  have hterm1 : (z_v + (C_vv⁻¹ * C_vw) *ᵥ z_w) ⬝ᵥ
      (C_vv *ᵥ (z_v + (C_vv⁻¹ * C_vw) *ᵥ z_w)) = y_v ⬝ᵥ (C_vv⁻¹ *ᵥ y_v) := by
    rw [hzv_sum, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (posDef_det_isUnit hC_vv),
      Matrix.one_mulVec, dotProduct_comm]
  have hterm2 : z_w ⬝ᵥ (S *ᵥ z_w) =
      (y_w - C_vwᵀ *ᵥ (C_vv⁻¹ *ᵥ y_v)) ⬝ᵥ (S⁻¹ *ᵥ (y_w - C_vwᵀ *ᵥ (C_vv⁻¹ *ᵥ y_v))) := by
    rw [hSzw, hzw_eq, dotProduct_comm]
  calc Sum.elim y_v y_w ⬝ᵥ (C⁻¹ *ᵥ Sum.elim y_v y_w)
      = (C *ᵥ z) ⬝ᵥ z := by rw [hCz]
    _ = Sum.elim z_v z_w ⬝ᵥ (C *ᵥ Sum.elim z_v z_w) := by rw [hz_elim, dotProduct_comm]
    _ = (z_v + (C_vv⁻¹ * C_vw) *ᵥ z_w) ⬝ᵥ (C_vv *ᵥ (z_v + (C_vv⁻¹ * C_vw) *ᵥ z_w)) +
          z_w ⬝ᵥ (S *ᵥ z_w) := hschur
    _ = y_v ⬝ᵥ (C_vv⁻¹ *ᵥ y_v) +
          (y_w - C_vwᵀ *ᵥ (C_vv⁻¹ *ᵥ y_v)) ⬝ᵥ
            (S⁻¹ *ᵥ (y_w - C_vwᵀ *ᵥ (C_vv⁻¹ *ᵥ y_v))) := by
        rw [hterm1, hterm2]

/-- Gaussian log-density chain rule
`log p(ξ_u = y_u) = log p(ξ_v = y_v) + log p(ξ_w = y_w | ξ_v = y_v)`. -/
theorem mvnLogDensity_fromBlocks_eq_add {m k : ℕ}
    (C_vv : Matrix (Fin m) (Fin m) ℝ) (C_vw : Matrix (Fin m) (Fin k) ℝ)
    (C_ww : Matrix (Fin k) (Fin k) ℝ)
    (hC : (Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww).PosDef)
    (y_v : Fin m → ℝ) (y_w : Fin k → ℝ) :
    mvnLogDensity (Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww) (Sum.elim y_v y_w) =
      mvnLogDensity C_vv y_v + mvnCondLogDensity C_vv C_vw C_ww y_v y_w := by
  have hC_vv := posDef_topLeft_of_fromBlocks hC
  have hS := posDef_schurComplement_of_fromBlocks hC
  have : Invertible C_vv := hC_vv.isUnit.invertible
  set S := C_ww - C_vwᵀ * C_vv⁻¹ * C_vw
  have hdet : (Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww).det = C_vv.det * S.det := by
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  have hlog : Real.log (Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww).det =
      Real.log C_vv.det + Real.log S.det := by
    rw [hdet, Real.log_mul hC_vv.det_pos.ne' hS.det_pos.ne']
  have hquad := quadForm_fromBlocks_eq_add_schurComplement C_vv C_vw C_ww hC y_v y_w
  rw [mvnLogDensity_def, mvnCondLogDensity_def, mvnLogDensity_def, mvnLogDensity_def,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hlog, hquad]
  push_cast
  ring

/-- Mode-normalized Gaussian log-likelihood ratio identity for Kernel Flows:
for any positive-definite full Gram matrix `kernelGram K x` and subsample embedding
`ι : Fin M ↪ Fin N`, the Kernel Flows loss `ρ = ‖vF - vS‖² / ‖vF‖²` equals the ratio of
mode-normalized conditional log-likelihood to mode-normalized full log-likelihood. -/
theorem kernelFlowsRelError_eq_logLikelihoodRatio {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FunLike H X ℝ]
    {K : X → X → ℝ} (hH : IsClassicalRKHS H K)
    {N M : ℕ} (x : Fin N → X) (y : Fin N → ℝ) (hCF : (kernelGram K x).PosDef)
    (ι : Fin M ↪ Fin N) (hvF : rkhsInterpolant hH x y ≠ 0) :
    let K_rem := Fintype.card {j : Fin N // j ∉ Set.range ι}
    let e_rem : Fin K_rem ≃ {j : Fin N // j ∉ Set.range ι} := (Fintype.equivFin _).symm
    let x_w : Fin K_rem → X := fun j ↦ x (e_rem j).1
    let y_w : Fin K_rem → ℝ := fun j ↦ y (e_rem j).1
    let C_vv := kernelGram K (x ∘ ι)
    let C_vw : Matrix (Fin M) (Fin K_rem) ℝ := Matrix.of fun i j ↦ K ((x ∘ ι) i) (x_w j)
    let C_ww := kernelGram K x_w
    let μ_cond : Fin K_rem → ℝ := C_vwᵀ *ᵥ (C_vv⁻¹ *ᵥ (y ∘ ι))
    mvnLogDensity (kernelGram K x) y =
        mvnLogDensity C_vv (y ∘ ι) + mvnCondLogDensity C_vv C_vw C_ww (y ∘ ι) y_w ∧
    -2 * (mvnCondLogDensity C_vv C_vw C_ww (y ∘ ι) y_w -
        mvnCondLogDensity C_vv C_vw C_ww (y ∘ ι) μ_cond) =
        ‖rkhsInterpolant hH x y - rkhsInterpolant hH (x ∘ ι) (y ∘ ι)‖ ^ 2 ∧
    -2 * (mvnLogDensity (kernelGram K x) y - mvnLogDensity (kernelGram K x) 0) =
        ‖rkhsInterpolant hH x y‖ ^ 2 ∧
    kernelFlowsRelError (rkhsInterpolant hH x y) (rkhsInterpolant hH (x ∘ ι) (y ∘ ι)) =
        (mvnCondLogDensity C_vv C_vw C_ww (y ∘ ι) y_w -
          mvnCondLogDensity C_vv C_vw C_ww (y ∘ ι) μ_cond) /
        (mvnLogDensity (kernelGram K x) y - mvnLogDensity (kernelGram K x) 0) ∧
    kernelFlowsRelError (rkhsInterpolant hH x y) (rkhsInterpolant hH (x ∘ ι) (y ∘ ι)) =
        1 - (mvnLogDensity C_vv (y ∘ ι) - mvnLogDensity C_vv 0) /
          (mvnLogDensity (kernelGram K x) y - mvnLogDensity (kernelGram K x) 0) := by
  classical
  dsimp only
  set K_rem := Fintype.card {j : Fin N // j ∉ Set.range ι}
  set e_rem : Fin K_rem ≃ {j : Fin N // j ∉ Set.range ι} := (Fintype.equivFin _).symm
  set x_w : Fin K_rem → X := fun j ↦ x (e_rem j).1
  set y_w : Fin K_rem → ℝ := fun j ↦ y (e_rem j).1
  set C_vv := kernelGram K (x ∘ ι)
  set C_vw : Matrix (Fin M) (Fin K_rem) ℝ := Matrix.of fun i j ↦ K ((x ∘ ι) i) (x_w j)
  set C_ww := kernelGram K x_w
  set μ_cond : Fin K_rem → ℝ := C_vwᵀ *ᵥ (C_vv⁻¹ *ᵥ (y ∘ ι))
  let e : Fin M ⊕ Fin K_rem ≃ Fin N :=
    (Equiv.sumCongr (Equiv.ofInjective ι ι.injective) e_rem).trans
      (Equiv.Set.sumCompl (Set.range ι))
  have he_inl : ∀ i : Fin M, e (Sum.inl i) = ι i := fun _ ↦ rfl
  have he_inr : ∀ j : Fin K_rem, e (Sum.inr j) = (e_rem j).1 := fun _ ↦ rfl
  have hsub_eq : (kernelGram K x).submatrix e e = Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww := by
    ext a b
    rcases a with i | j <;> rcases b with i' | j'
    · simp only [Matrix.submatrix_apply, he_inl, kernelGram_apply, Matrix.fromBlocks_apply₁₁,
        C_vv, Function.comp_apply]
    · simp only [Matrix.submatrix_apply, he_inl, he_inr, kernelGram_apply,
        Matrix.fromBlocks_apply₁₂, C_vw, Matrix.of_apply, Function.comp_apply, x_w]
    · simp only [Matrix.submatrix_apply, he_inr, he_inl, kernelGram_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, C_vw, Matrix.of_apply,
        Function.comp_apply, x_w]
      exact reproducingKernel_symm hH _ _
    · simp only [Matrix.submatrix_apply, he_inr, kernelGram_apply, Matrix.fromBlocks_apply₂₂,
        C_ww, x_w]
  have hC_blocks : (Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww).PosDef := by
    rw [← hsub_eq]
    exact hCF.submatrix e.injective
  have hC_vv : C_vv.PosDef := posDef_topLeft_of_fromBlocks hC_blocks
  have hy_elim : y ∘ e = Sum.elim (y ∘ ι) y_w := by
    ext a
    rcases a with i | j
    · simp [he_inl]
    · simp [he_inr, y_w]
  have hdet_eq : (kernelGram K x).det = (Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww).det := by
    rw [← hsub_eq, Matrix.det_submatrix_equiv_self]
  have hquad_eq : y ⬝ᵥ ((kernelGram K x)⁻¹ *ᵥ y) =
      Sum.elim (y ∘ ι) y_w ⬝ᵥ
        ((Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww)⁻¹ *ᵥ Sum.elim (y ∘ ι) y_w) := by
    rw [← hsub_eq, Matrix.inv_submatrix_equiv, ← hy_elim]
    symm
    have hinner : ∀ a : Fin M ⊕ Fin K_rem,
        (∑ b : Fin M ⊕ Fin K_rem, (kernelGram K x)⁻¹ (e a) (e b) * y (e b)) =
          ∑ j : Fin N, (kernelGram K x)⁻¹ (e a) j * y j :=
      fun a ↦ Equiv.sum_comp e (fun j ↦ (kernelGram K x)⁻¹ (e a) j * y j)
    calc (y ∘ e) ⬝ᵥ (((kernelGram K x)⁻¹.submatrix e e) *ᵥ (y ∘ e))
        = ∑ a : Fin M ⊕ Fin K_rem, y (e a) *
            ∑ b : Fin M ⊕ Fin K_rem, (kernelGram K x)⁻¹ (e a) (e b) * y (e b) := by
          simp [dotProduct, Matrix.mulVec]
      _ = ∑ a : Fin M ⊕ Fin K_rem, y (e a) * ∑ j : Fin N, (kernelGram K x)⁻¹ (e a) j * y j := by
          simp_rw [hinner]
      _ = ∑ i : Fin N, y i * ∑ j : Fin N, (kernelGram K x)⁻¹ i j * y j :=
          Equiv.sum_comp e (fun i ↦ y i * ∑ j : Fin N, (kernelGram K x)⁻¹ i j * y j)
      _ = y ⬝ᵥ ((kernelGram K x)⁻¹ *ᵥ y) := by simp [dotProduct, Matrix.mulVec]
  have hlog_eq : mvnLogDensity (kernelGram K x) y =
      mvnLogDensity (Matrix.fromBlocks C_vv C_vw C_vwᵀ C_ww) (Sum.elim (y ∘ ι) y_w) := by
    have hcard : Fintype.card (Fin N) = Fintype.card (Fin M ⊕ Fin K_rem) :=
      Fintype.card_congr e.symm
    rw [mvnLogDensity_def, mvnLogDensity_def, hcard, hdet_eq, hquad_eq]
  have hchain : mvnLogDensity (kernelGram K x) y =
      mvnLogDensity C_vv (y ∘ ι) + mvnCondLogDensity C_vv C_vw C_ww (y ∘ ι) y_w :=
    hlog_eq.trans (mvnLogDensity_fromBlocks_eq_add C_vv C_vw C_ww hC_blocks (y ∘ ι) y_w)
  have hnormF_sq : ‖rkhsInterpolant hH x y‖ ^ 2 = y ⬝ᵥ ((kernelGram K x)⁻¹ *ᵥ y) :=
    rkhsInterpolant_norm_sq hH x y (posDef_det_isUnit hCF)
  have hnormS_sq : ‖rkhsInterpolant hH (x ∘ ι) (y ∘ ι)‖ ^ 2 =
      (y ∘ ι) ⬝ᵥ (C_vv⁻¹ *ᵥ (y ∘ ι)) :=
    rkhsInterpolant_norm_sq hH (x ∘ ι) (y ∘ ι) (posDef_det_isUnit hC_vv)
  have hpyth := norm_sq_interpolant_pythagoras hH x y (posDef_det_isUnit hCF) ι
    (posDef_det_isUnit hC_vv)
  have hdiff_sq : ‖rkhsInterpolant hH x y - rkhsInterpolant hH (x ∘ ι) (y ∘ ι)‖ ^ 2 =
      y ⬝ᵥ ((kernelGram K x)⁻¹ *ᵥ y) - (y ∘ ι) ⬝ᵥ (C_vv⁻¹ *ᵥ (y ∘ ι)) := by
    linarith
  set S := C_ww - C_vwᵀ * C_vv⁻¹ * C_vw
  have hschur_quad : (y_w - μ_cond) ⬝ᵥ (S⁻¹ *ᵥ (y_w - μ_cond)) =
      y ⬝ᵥ ((kernelGram K x)⁻¹ *ᵥ y) - (y ∘ ι) ⬝ᵥ (C_vv⁻¹ *ᵥ (y ∘ ι)) := by
    have hqf := quadForm_fromBlocks_eq_add_schurComplement C_vv C_vw C_ww hC_blocks (y ∘ ι) y_w
    rw [← hquad_eq] at hqf
    linarith
  have hcond_norm : -2 * (mvnCondLogDensity C_vv C_vw C_ww (y ∘ ι) y_w -
      mvnCondLogDensity C_vv C_vw C_ww (y ∘ ι) μ_cond) =
      ‖rkhsInterpolant hH x y - rkhsInterpolant hH (x ∘ ι) (y ∘ ι)‖ ^ 2 := by
    rw [mvnCondLogDensity_def, mvnCondLogDensity_def, mvnLogDensity_def, mvnLogDensity_def,
      sub_self, Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero, Fintype.card_fin]
    have halg : -2 * ((-(K_rem : ℝ) / 2 * Real.log (2 * Real.pi) - 1 / 2 * Real.log S.det -
        1 / 2 * ((y_w - μ_cond) ⬝ᵥ (S⁻¹ *ᵥ (y_w - μ_cond)))) -
        (-(K_rem : ℝ) / 2 * Real.log (2 * Real.pi) - 1 / 2 * Real.log S.det)) =
        (y_w - μ_cond) ⬝ᵥ (S⁻¹ *ᵥ (y_w - μ_cond)) := by ring
    rw [halg, hschur_quad, hdiff_sq]
  have hfull_norm : -2 * (mvnLogDensity (kernelGram K x) y - mvnLogDensity (kernelGram K x) 0) =
      ‖rkhsInterpolant hH x y‖ ^ 2 := by
    rw [mvnLogDensity_def, mvnLogDensity_def, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
      sub_zero, Fintype.card_fin]
    have halg : -2 * ((-(N : ℝ) / 2 * Real.log (2 * Real.pi) -
        1 / 2 * Real.log (kernelGram K x).det - 1 / 2 * (y ⬝ᵥ ((kernelGram K x)⁻¹ *ᵥ y))) -
        (-(N : ℝ) / 2 * Real.log (2 * Real.pi) - 1 / 2 * Real.log (kernelGram K x).det)) =
        y ⬝ᵥ ((kernelGram K x)⁻¹ *ᵥ y) := by ring
    rw [halg, hnormF_sq]
  have hsub_norm : -2 * (mvnLogDensity C_vv (y ∘ ι) - mvnLogDensity C_vv 0) =
      ‖rkhsInterpolant hH (x ∘ ι) (y ∘ ι)‖ ^ 2 := by
    rw [mvnLogDensity_def, mvnLogDensity_def, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
      sub_zero, Fintype.card_fin]
    have halg : -2 * ((-(M : ℝ) / 2 * Real.log (2 * Real.pi) - 1 / 2 * Real.log C_vv.det -
        1 / 2 * ((y ∘ ι) ⬝ᵥ (C_vv⁻¹ *ᵥ (y ∘ ι)))) -
        (-(M : ℝ) / 2 * Real.log (2 * Real.pi) - 1 / 2 * Real.log C_vv.det)) =
        (y ∘ ι) ⬝ᵥ (C_vv⁻¹ *ᵥ (y ∘ ι)) := by ring
    rw [halg, hnormS_sq]
  have hvF_pos : 0 < ‖rkhsInterpolant hH x y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvF)
  have hden_ne : mvnLogDensity (kernelGram K x) y - mvnLogDensity (kernelGram K x) 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfull_norm
    linarith
  have hratio1 : kernelFlowsRelError (rkhsInterpolant hH x y)
      (rkhsInterpolant hH (x ∘ ι) (y ∘ ι)) =
      (mvnCondLogDensity C_vv C_vw C_ww (y ∘ ι) y_w -
        mvnCondLogDensity C_vv C_vw C_ww (y ∘ ι) μ_cond) /
      (mvnLogDensity (kernelGram K x) y - mvnLogDensity (kernelGram K x) 0) := by
    rw [kernelFlowsRelError_def, ← hcond_norm, ← hfull_norm]
    field_simp
  have hratio2 : kernelFlowsRelError (rkhsInterpolant hH x y)
      (rkhsInterpolant hH (x ∘ ι) (y ∘ ι)) =
      1 - (mvnLogDensity C_vv (y ∘ ι) - mvnLogDensity C_vv 0) /
        (mvnLogDensity (kernelGram K x) y - mvnLogDensity (kernelGram K x) 0) := by
    rw [(kernelFlowsRelError_eq_one_sub_norm_sq hH x y (posDef_det_isUnit hCF) ι
      (posDef_det_isUnit hC_vv) hvF).1, ← hsub_norm, ← hfull_norm]
    congr 1
    field_simp
  exact ⟨hchain, hcond_norm, hfull_norm, hratio1, hratio2⟩

end GaussianConditioning

/-! ### 4. Section 2 Gaussian Process Posterior Mean Erratum Disproof and Repair -/

section GaussianProcessErratum

/-- Gaussian process posterior mean counterexample: for the Gaussian kernel
`K = gaussianKernel (n := 1) 1` on `EuclideanSpace ℝ (Fin 1)` with observation node `xF 0 = 0` and
value `yF 0 = 2`, the centered GP posterior mean is `2 ≠ 1 = K 0 0`. -/
theorem section2_gp_mean_counterexample :
    ProbabilityTheory.simpleKrigingMean
        (kernelGram (gaussianKernel 1) (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))))
        (fun i ↦ gaussianKernel 1 (0 : EuclideanSpace ℝ (Fin 1))
          ((fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) i))
        (fun _ : Fin 1 ↦ 2) 0 = 2 ∧
    ProbabilityTheory.simpleKrigingMean
        (kernelGram (gaussianKernel 1) (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))))
        (fun i ↦ gaussianKernel 1 (0 : EuclideanSpace ℝ (Fin 1))
          ((fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) i))
        (fun _ : Fin 1 ↦ 2) 0 ≠
      gaussianKernel 1 (0 : EuclideanSpace ℝ (Fin 1)) 0 := by
  set K := gaussianKernel (n := 1) 1
  set xF : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  set yF : Fin 1 → ℝ := fun _ ↦ 2
  have hK00 : K 0 0 = 1 := by
    simp [K, gaussianKernel_apply]
  have hG : kernelGram K xF = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [kernelGram_apply, xF, hK00]
  have hmean :
      ProbabilityTheory.simpleKrigingMean (kernelGram K xF) (fun i ↦ K 0 (xF i)) yF 0 = 2 := by
    rw [ProbabilityTheory.simpleKrigingMean_def, hG, inv_one, Matrix.one_mulVec]
    simp [dotProduct, xF, yF, hK00]
  refine ⟨hmean, ?_⟩
  rw [hmean, hK00]
  norm_num

/-- Repaired Gaussian process posterior characterization: for any kernel `K` with
`IsClassicalRKHS H K` and invertible nodal Gram matrix `kernelGram K xF`, the centered GP
conditional mean given `yF` equals the RKHS interpolant `rkhsInterpolant hH xF yF x`, the
conditional variance equals `krigingVariance K xF x ≥ 0`, and `krigingVariance K xF x > 0`
whenever the `(N + 1) × (N + 1)` bordered Gram matrix is positive definite. -/
theorem section2_gp_posterior_repaired {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FunLike H X ℝ]
    {K : X → X → ℝ} (hH : IsClassicalRKHS H K)
    {N : ℕ} (xF : Fin N → X) (hdet : IsUnit (kernelGram K xF).det)
    (yF : Fin N → ℝ) (x : X) :
    ProbabilityTheory.simpleKrigingMean (kernelGram K xF) (fun i ↦ K x (xF i)) yF 0 =
      rkhsInterpolant hH xF yF x ∧
    ProbabilityTheory.simpleKrigingVar (kernelGram K xF)
      ((Real.sqrt (K x x))⁻¹ • fun i ↦ K x (xF i)) (K x x) = krigingVariance K xF x ∧
    0 ≤ krigingVariance K xF x ∧
    ((Matrix.fromBlocks (kernelGram K xF)
      (Matrix.replicateCol (Fin 1) (fun i ↦ K (xF i) x))
      (Matrix.replicateRow (Fin 1) (fun i ↦ K x (xF i)))
      (Matrix.of fun _ _ : Fin 1 ↦ K x x)).PosDef →
      0 < krigingVariance K xF x) := by
  have hmean :
      ProbabilityTheory.simpleKrigingMean (kernelGram K xF) (fun i ↦ K x (xF i)) yF 0 =
        rkhsInterpolant hH xF yF x := by
    rw [ProbabilityTheory.simpleKrigingMean_def, rkhsInterpolant_apply, zero_add, zero_smul,
      sub_zero]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [reproducingKernel_symm hH x (xF j), mul_assoc]
  have hvar := krigingVariance_eq_simpleKrigingVar hH xF x
  have hvar_nn := (krigingVariance_eq_norm_sq_sub hH xF hdet x).2
  have hvar_pos :
      (Matrix.fromBlocks (kernelGram K xF)
        (Matrix.replicateCol (Fin 1) (fun i ↦ K (xF i) x))
        (Matrix.replicateRow (Fin 1) (fun i ↦ K x (xF i)))
        (Matrix.of fun _ _ : Fin 1 ↦ K x x)).PosDef →
      0 < krigingVariance K xF x := by
    intro hB
    set B : Matrix (Fin N) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) (fun i ↦ K (xF i) x)
    have hBT : Bᵀ = Matrix.replicateRow (Fin 1) (fun i ↦ K x (xF i)) := by
      ext j i
      simp [B, reproducingKernel_symm hH (xF i) x]
    rw [← hBT] at hB
    have hS := posDef_schurComplement_of_fromBlocks hB
    have hdiag := hS.diag_pos (i := (0 : Fin 1))
    have hdiag_eq :
        ((Matrix.of fun _ _ : Fin 1 ↦ K x x) - Bᵀ * (kernelGram K xF)⁻¹ * B) 0 0 =
          krigingVariance K xF x := by
      rw [krigingVariance_def]
      simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, hBT,
        Matrix.replicateRow_apply, Matrix.replicateCol_apply, B, dotProduct, Matrix.mulVec]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rwa [hdiag_eq] at hdiag
  exact ⟨hmean, hvar.symm, hvar_nn, hvar_pos⟩

end GaussianProcessErratum

end Papers.arxiv_2311_12624
