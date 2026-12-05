module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. C. M. Rocha, P. Kerfriden, F. P. van
   der Meer, "Machine learning of evolving physics-based material models for multiscale solid
   mechanics", arXiv:2301.13547 (v1), https://arxiv.org/abs/2301.13547. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2301_13547.HybridArchitecture

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neural Network Parameter Encoder, Gaussian MLE Loss, and Backpropagation Through Time

Formalization of Section 3.3 (`\label{SEmlps}`, lines 404–433) and Section 4.1 (SELU architecture,
line 561) of Rocha, Kerfriden, and van der Meer (`arXiv:2301.13547v1`), built over
`PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed`,
`Mathlib.Analysis.SpecialFunctions.Sigmoid`, and
`Papers.arxiv_2301_13547.HybridArchitecture`:

1. **Sigmoid-bounded physical parameter decoder (`Papers.arxiv_2301_13547.boundedParam`,
   `Papers.arxiv_2301_13547.evalBoundedEncoder`)**:
   - Eq. (`\label{EQbounds}`, line 430):
     $\theta_i = \theta_i^{\mathrm{low}} +
     \sigma(z_i)(\theta_i^{\mathrm{upp}} - \theta_i^{\mathrm{low}})$,
     using Mathlib's `Real.sigmoid`.
   - Strict open-interval physical bounds
     $\theta_i^{\mathrm{low}} < \theta_i < \theta_i^{\mathrm{upp}}$ whenever
     $\theta_i^{\mathrm{low}} < \theta_i^{\mathrm{upp}}$ (guaranteeing strictly positive Young's
     modulus, yield stress, and $0 < \nu < 1/2$ unconditionally for all network weights),
   - Smoothness (`ContDiff ℝ ⊤`), strict monotonicity, global Lipschitz continuity
     (`abs_boundedParam_sub_le`), and surjectivity onto
     $\prod_i (\theta_i^{\mathrm{low}}, \theta_i^{\mathrm{upp}})$,
   - Scaled Exponential Linear Unit (`Papers.arxiv_2301_13547.selu`, Section 4.1, line 561), its
     continuity and global Lipschitz bound (`abs_selu_sub_le`), and full feedforward
     `NeuralNetwork.ANN` realization with sigmoid output scaling and global Lipschitz bound
     (`exists_lipschitz_evalBoundedEncoder`, supporting Section 4.5 step-size lag bounds).
2. **Isotropic Gaussian observation likelihood and squared-error loss
   (`Papers.arxiv_2301_13547.gaussianDensity`, `Papers.arxiv_2301_13547.squaredLoss`,
   `Papers.arxiv_2301_13547.gaussianLogLikelihood`)**:
   - Eqs. (408)–(409) and (`\label{EQloss}`, line 413):
     $L = \frac{1}{2} \sum_{n=1}^N
     \|\boldsymbol{\sigma}_n - \widehat{\boldsymbol{\sigma}}(\boldsymbol{\varepsilon}_n,
     \mathbf{w})\|^2$,
   - Isotropic $d$-dimensional Gaussian density
     $p(\boldsymbol{\sigma}_n \mid \widehat{\boldsymbol{\sigma}}_n, \beta) =
     \left(\frac{\beta}{2\pi}\right)^{d/2} \exp\!\left(-\frac{\beta}{2}
     \|\boldsymbol{\sigma}_n - \widehat{\boldsymbol{\sigma}}_n\|^2\right)$ and exact product
     log-likelihood derivation (`log_prod_gaussianDensity_eq`):
     $\ell(\mathbf{w}, \beta) =
     \frac{N d}{2} \log \beta - \frac{N d}{2} \log(2\pi) - \beta L(\mathbf{w})$,
   - **Equivalence of MLE and least-squares**: for fixed $\beta > 0$, maximizing
     $\ell(\mathbf{w}, \beta)$ over $\mathbf{w}$ is strictly equivalent to minimizing
     $L(\mathbf{w})$,
   - **Precision vs. variance discrepancy (Note on line 416)**: for fixed $L > 0$, the unique
     global maximizer of $\ell(\mathbf{w}, \beta)$ over $\beta \in (0, \infty)$ is
     $\beta^* = \frac{N d}{2 L}$ (reducing in 1D $d = 1$ to $\beta^* = \frac{N}{2 L}$), which is
     the *precision* (inverse variance) in $\mathcal{N}(0, \beta^{-1} \mathbf{I})$, whereas the
     maximum-likelihood noise variance is $(\beta^*)^{-1} = \frac{2 L}{N d}$ (with compiling
     counterexample showing $N / (2 L) \ne 2 L / N$, documented in `README.md`).
3. **Exact Backpropagation Through Time (`Papers.arxiv_2301_13547.stateTransitionProd`,
   `Papers.arxiv_2301_13547.hasFDerivAt_unrollStress_bptt`)**:
   - Eq. (419) (lines 419–425): proves the exact Fréchet chain-rule formula on arbitrary normed
     spaces `W, Param, State, Stress` (with inner-product `Stress`) for the step-$t$ squared-loss
     gradient $\mathrm{D}_{\mathbf{w}} L_t(\mathbf{w})$ through the unrolled recurrent material
     state $\boldsymbol{\alpha}_1, \dots, \boldsymbol{\alpha}_t$, decomposing into:
     1. Direct instantaneous parameter sensitivity
        $\frac{\partial \widehat{\boldsymbol{\sigma}}_t}{\partial \boldsymbol{\theta}_t}
        \frac{\partial \boldsymbol{\theta}_t}{\partial \mathbf{w}}$,
     2. Same-step state sensitivity
        $\frac{\partial \widehat{\boldsymbol{\sigma}}_t}{\partial \boldsymbol{\alpha}_t}
        \frac{\partial \boldsymbol{\alpha}_t}{\partial \boldsymbol{\theta}_t}
        \frac{\partial \boldsymbol{\theta}_t}{\partial \mathbf{w}}$,
     3. Historical state-transition sum
        $\frac{\partial \widehat{\boldsymbol{\sigma}}_t}{\partial \boldsymbol{\alpha}_t}
        \sum_{\bar{t}=0}^{t-1} (\prod_{\tilde{t}=\bar{t}+1}^{t}
        \frac{\partial \boldsymbol{\alpha}_{\tilde{t}}}{\partial \boldsymbol{\alpha}_{\tilde{t}-1}})
        \frac{\partial \boldsymbol{\alpha}_{\bar{t}}}{\partial \boldsymbol{\theta}_{\bar{t}}}
        \frac{\partial \boldsymbol{\theta}_{\bar{t}}}{\partial \mathbf{w}}$.

## Main declarations

- `Papers.arxiv_2301_13547.boundedParam`, `Papers.arxiv_2301_13547.boundedParam_mem_Ioo`,
  `Papers.arxiv_2301_13547.boundedParamVec`, `Papers.arxiv_2301_13547.range_boundedParam`,
  `Papers.arxiv_2301_13547.abs_boundedParam_sub_le`,
  `Papers.arxiv_2301_13547.selu`, `Papers.arxiv_2301_13547.continuous_selu`,
  `Papers.arxiv_2301_13547.abs_selu_sub_le`,
  `Papers.arxiv_2301_13547.evalBoundedEncoder`,
  `Papers.arxiv_2301_13547.evalBoundedEncoder_mem_Ioo`,
  `Papers.arxiv_2301_13547.exists_lipschitz_evalBoundedEncoder`,
  `Papers.arxiv_2301_13547.IsPaperFNNEncoderArch`.
- `Papers.arxiv_2301_13547.stepSquaredLoss`, `Papers.arxiv_2301_13547.squaredLoss`,
  `Papers.arxiv_2301_13547.gaussianDensity`, `Papers.arxiv_2301_13547.gaussianDensity_pos`,
  `Papers.arxiv_2301_13547.gaussianLogLikelihood`,
  `Papers.arxiv_2301_13547.log_prod_gaussianDensity_eq`,
  `Papers.arxiv_2301_13547.gaussianLogLikelihood_le_iff_squaredLoss_ge`,
  `Papers.arxiv_2301_13547.mlePrecision`, `Papers.arxiv_2301_13547.mleVariance`,
  `Papers.arxiv_2301_13547.isMaxOn_gaussianLogLikelihood_mlePrecision`,
  `Papers.arxiv_2301_13547.erratum_mle_precision_ne_variance`.
- `Papers.arxiv_2301_13547.stateTransitionProd`, `Papers.arxiv_2301_13547.bpttStateDeriv`,
  `Papers.arxiv_2301_13547.bpttStressDeriv`,
  `Papers.arxiv_2301_13547.hasFDerivAt_unrollState_bptt`,
  `Papers.arxiv_2301_13547.hasFDerivAt_unrollStress_bptt`,
  `Papers.arxiv_2301_13547.hasFDerivAt_stepSquaredLoss_bptt`,
  `Papers.arxiv_2301_13547.exists_stepSquaredLoss_bptt_witness`.

## Source correspondence

- `paper.tex`:
  - Subsection 3.3 (`\label{SEmlps}`, lines 404–433): Eq. (408), Eq. (409),
    precision/misfit formula (line 416), BPTT gradient identity (Eq. (419), lines 419–425),
    `\label{EQbounds}`.
  - Subsection 4.1 (line 561): 5-hidden-layer width-50 SELU FNN encoder architecture.

## Formalization Notes

- Subsection 3.3, line 416 (`arXiv:2301.13547v1`): after stating the observation model
  $\boldsymbol{\sigma} = \widehat{\boldsymbol{\sigma}}(\boldsymbol{\varepsilon}, \mathbf{w}) + \xi$
  with $\xi \sim \mathcal{N}(\xi \mid \mathbf{0}, \beta^{-1} \mathbf{I})$ (Eq. (408)), the text
  states that the variance of the noise explaining data misfit is $\beta = N / 2 L$.
  In $\mathcal{N}(\mathbf{0}, \beta^{-1} \mathbf{I})$, $\beta$ is the precision (inverse variance),
  not the variance $\sigma_\xi^2 = \beta^{-1}$; moreover, for $d$-component stress vectors the
  exact maximum-likelihood precision is $\beta^* = \frac{N d}{2 L}$ (agreeing with $\frac{N}{2 L}$
  for scalar $d = 1$ components) and the MLE variance is $(\beta^*)^{-1} = \frac{2 L}{N d}$.
  Verified by `Papers.arxiv_2301_13547.isMaxOn_gaussianLogLikelihood_mlePrecision` and
  counterexample `Papers.arxiv_2301_13547.erratum_mle_precision_ne_variance`.
-/

@[expose] public section

namespace Papers.arxiv_2301_13547

open NeuralNetwork Real
open scoped InnerProductSpace

/-! ### 1. Sigmoid Parameter Scaling and SELU FNN Encoders -/

section BoundedEncoder

/-- Sigmoid-scaled scalar material parameter (`\label{EQbounds}`, line 430):
$\theta = \theta^{\mathrm{low}} + \sigma(z) (\theta^{\mathrm{upp}} - \theta^{\mathrm{low}})$
where $\sigma = \mathrm{Real.sigmoid}$. -/
noncomputable def boundedParam (low upp z : ℝ) : ℝ :=
  low + Real.sigmoid z * (upp - low)

theorem boundedParam_def (low upp z : ℝ) :
    boundedParam low upp z = low + Real.sigmoid z * (upp - low) := rfl

@[simp]
theorem boundedParam_same (c z : ℝ) : boundedParam c c z = c := by simp [boundedParam_def]

theorem boundedParam_zero_logit (low upp : ℝ) :
    boundedParam low upp 0 = (low + upp) / 2 := by rw [boundedParam_def, Real.sigmoid_zero]; ring

/-- Strict lower bound $\theta^{\mathrm{low}} < \theta$ whenever
$\theta^{\mathrm{low}} < \theta^{\mathrm{upp}}$. -/
theorem lt_boundedParam {low upp : ℝ} (h : low < upp) (z : ℝ) :
    low < boundedParam low upp z := by
  rw [boundedParam_def]
  have := mul_pos (Real.sigmoid_pos z) (sub_pos.mpr h)
  linarith

/-- Strict upper bound $\theta < \theta^{\mathrm{upp}}$ whenever
$\theta^{\mathrm{low}} < \theta^{\mathrm{upp}}$. -/
theorem boundedParam_lt {low upp : ℝ} (h : low < upp) (z : ℝ) :
    boundedParam low upp z < upp := by
  rw [boundedParam_def]
  have := mul_lt_mul_of_pos_right (Real.sigmoid_lt_one z) (sub_pos.mpr h)
  linarith

/-- Membership in the open physical interval $(\theta^{\mathrm{low}}, \theta^{\mathrm{upp}})$. -/
theorem boundedParam_mem_Ioo {low upp : ℝ} (h : low < upp) (z : ℝ) :
    boundedParam low upp z ∈ Set.Ioo low upp := ⟨lt_boundedParam h z, boundedParam_lt h z⟩

/-- Strict monotonicity of `boundedParam low upp` for `low < upp`. -/
theorem strictMono_boundedParam {low upp : ℝ} (h : low < upp) :
    StrictMono (boundedParam low upp) := by
  intro z₁ z₂ hz
  rw [boundedParam_def, boundedParam_def]
  have := mul_lt_mul_of_pos_right (Real.sigmoid_strictMono hz) (sub_pos.mpr h)
  linarith

/-- Exact range of `boundedParam low upp` is the open interval `Set.Ioo low upp` when `low < upp`.
-/
theorem range_boundedParam {low upp : ℝ} (h : low < upp) :
    Set.range (boundedParam low upp) = Set.Ioo low upp := by
  ext y
  refine ⟨by rintro ⟨z, rfl⟩; exact boundedParam_mem_Ioo h z, fun ⟨hlow, hupp⟩ ↦ ?_⟩
  have hmem : (y - low) / (upp - low) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  rw [← Real.range_sigmoid] at hmem
  rcases hmem with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  rw [boundedParam_def, hz]
  field_simp [sub_ne_zero.mpr h.ne']; ring

/-- Coordinatewise sigmoid-bounded parameter vector (`\label{EQbounds}`, line 430):
$\theta_i = \theta_i^{\mathrm{low}} + \sigma(z_i)(\theta_i^{\mathrm{upp}} -
\theta_i^{\mathrm{low}})$. -/
noncomputable def boundedParamVec {p : ℕ} (low upp z : Fin p → ℝ) : Fin p → ℝ :=
  fun i ↦ boundedParam (low i) (upp i) (z i)

@[simp, grind =]
theorem boundedParamVec_apply {p : ℕ} (low upp z : Fin p → ℝ) (i : Fin p) :
    boundedParamVec low upp z i = boundedParam (low i) (upp i) (z i) := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `boundedParam low upp`. -/
theorem contDiff_boundedParam (low upp : ℝ) : ContDiff ℝ ⊤ (boundedParam low upp) := by
  change ContDiff ℝ ⊤ (fun z : ℝ ↦ low + Real.sigmoid z * (upp - low))
  exact contDiff_const.add ((contDiff_sigmoid.of_le le_top).mul contDiff_const)

private lemma abs_sigmoid_sub_le (z₁ z₂ : ℝ) :
    |Real.sigmoid z₁ - Real.sigmoid z₂| ≤ (1 / 4 : ℝ) * |z₁ - z₂| := by
  have hbound : ∀ z ∈ (Set.univ : Set ℝ), ‖deriv Real.sigmoid z‖ ≤ (1 / 4 : ℝ) := fun z _ ↦ by
    rw [Real.deriv_sigmoid, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sigmoid_pos z).le
      (sub_nonneg.mpr (Real.sigmoid_lt_one z).le))]
    nlinarith [sq_nonneg (Real.sigmoid z - 1 / 2)]
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (Real.hasDerivAt_sigmoid z).differentiableAt) hbound convex_univ
    (Set.mem_univ z₂) (Set.mem_univ z₁)

/-- Global Lipschitz bound for `boundedParam low upp` with constant `(upp - low) / 4`, reflecting
$\sup_z \sigma'(z) = \frac{1}{4}$. -/
theorem abs_boundedParam_sub_le {low upp : ℝ} (h : low ≤ upp) (z₁ z₂ : ℝ) :
    |boundedParam low upp z₁ - boundedParam low upp z₂| ≤ ((upp - low) / 4) * |z₁ - z₂| := by
  have heq : boundedParam low upp z₁ - boundedParam low upp z₂ =
      (Real.sigmoid z₁ - Real.sigmoid z₂) * (upp - low) := by
    rw [boundedParam_def, boundedParam_def]; ring
  rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.mpr h)]
  have hsig := abs_sigmoid_sub_le z₁ z₂
  nlinarith [sub_nonneg.mpr h, abs_nonneg (z₁ - z₂)]

/-- Scaled Exponential Linear Unit (SELU) activation (Klambauer et al. 2017, Section 4.1, line 561):
$\mathrm{selu}_{\lambda, \alpha}(x) = \lambda x$ if $x > 0$, else $\lambda \alpha (e^x - 1)$. -/
noncomputable def selu (lam α x : ℝ) : ℝ :=
  if 0 < x then lam * x else lam * α * (Real.exp x - 1)

theorem selu_def (lam α x : ℝ) :
    selu lam α x = if 0 < x then lam * x else lam * α * (Real.exp x - 1) := rfl

@[simp]
theorem selu_zero (lam α : ℝ) : selu lam α 0 = 0 := by
  simp [selu_def]

theorem selu_of_pos {lam α x : ℝ} (hx : 0 < x) : selu lam α x = lam * x := by
  simp [selu_def, hx]

theorem selu_of_nonpos {lam α x : ℝ} (hx : x ≤ 0) :
    selu lam α x = lam * α * (Real.exp x - 1) := by
  simp [selu_def, not_lt.mpr hx]

/-- Continuity of `selu lam α` on `ℝ` for all `lam, α : ℝ`. -/
theorem continuous_selu (lam α : ℝ) : Continuous (selu lam α) := by
  have heq : selu lam α = fun x ↦ if x ≤ 0 then lam * α * (Real.exp x - 1) else lam * x := by
    ext x; by_cases hx : x ≤ 0
    · simp [selu_def, hx, not_lt.mpr hx]
    · simp [selu_def, hx, lt_of_not_ge hx]
  rw [heq]
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    (fun x hx ↦ by subst hx; simp)

private lemma abs_exp_sub_le_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  have hbound : ∀ z ∈ Set.Iic (0 : ℝ), ‖deriv Real.exp z‖ ≤ (1 : ℝ) := fun z hz ↦ by
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
    exact Real.exp_le_one_iff.mpr hz
  simpa only [Real.norm_eq_abs, one_mul] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ Real.differentiableAt_exp)
      hbound (convex_Iic 0) hb ha

private lemma abs_selu_sub_le_of_pos_nonpos {lam α x y : ℝ}
    (hlam : 0 ≤ lam) (hα : 0 ≤ α) (hx : 0 < x) (hy : y ≤ 0) :
    |selu lam α x - selu lam α y| ≤ max lam (lam * α) * |x - y| := by
  rw [selu_of_pos hx, selu_of_nonpos hy]
  have hexp1 : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy
  have h1 : 0 ≤ lam * x := mul_nonneg hlam hx.le
  have h2 : 0 ≤ lam * α * (1 - Real.exp y) :=
    mul_nonneg (mul_nonneg hlam hα) (sub_nonneg.mpr hexp1)
  rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
  have hexp_bound : 1 - Real.exp y ≤ -y := by
    have h0 := abs_exp_sub_le_of_nonpos (le_refl 0) hy
    rw [Real.exp_zero, abs_of_nonneg (sub_nonneg.mpr hexp1), abs_of_nonneg (by linarith)] at h0
    linarith
  have hterm1 : lam * x ≤ max lam (lam * α) * x :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le
  have hterm2 : lam * α * (1 - Real.exp y) ≤ max lam (lam * α) * (-y) :=
    (mul_le_mul_of_nonneg_left hexp_bound (mul_nonneg hlam hα)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  linarith

/-- Global Lipschitz bound for `selu lam α` when `0 ≤ lam` and `0 ≤ α`, with sharp Lipschitz
constant `max lam (lam * α)`. -/
theorem abs_selu_sub_le {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 ≤ α) (x y : ℝ) :
    |selu lam α x - selu lam α y| ≤ max lam (lam * α) * |x - y| := by
  by_cases hx : 0 < x <;> by_cases hy : 0 < y
  · rw [selu_of_pos hx, selu_of_pos hy, ← mul_sub, abs_mul, abs_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · exact abs_selu_sub_le_of_pos_nonpos hlam hα hx (not_lt.mp hy)
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact abs_selu_sub_le_of_pos_nonpos hlam hα hy (not_lt.mp hx)
  · have hx' := not_lt.mp hx; have hy' := not_lt.mp hy
    rw [selu_of_nonpos hx', selu_of_nonpos hy']
    have heq : lam * α * (Real.exp x - 1) - lam * α * (Real.exp y - 1) =
        (lam * α) * (Real.exp x - Real.exp y) := by ring
    rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hlam hα)]
    exact (mul_le_mul_of_nonneg_left (abs_exp_sub_le_of_nonpos hx' hy')
      (mul_nonneg hlam hα)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

/-- Full feedforward neural-network encoder (`NeuralNetwork.ANN`) with activation `act` on hidden
layers and sigmoid-scaled physical bounds `[low, upp]` on its output layer (Section 3.3). -/
noncomputable def evalBoundedEncoder {d p : ℕ} (Φ : ANN) (act : ℝ → ℝ)
    (hin : Φ.inDim = d) (hout : Φ.outDim = p)
    (low upp : Fin p → ℝ) (φ : Fin d → ℝ) : Fin p → ℝ :=
  boundedParamVec low upp (Φ.realizeAt act hin hout φ)

theorem evalBoundedEncoder_def {d p : ℕ} (Φ : ANN) (act : ℝ → ℝ)
    (hin : Φ.inDim = d) (hout : Φ.outDim = p)
    (low upp : Fin p → ℝ) (φ : Fin d → ℝ) :
    evalBoundedEncoder Φ act hin hout low upp φ =
      boundedParamVec low upp (Φ.realizeAt act hin hout φ) := rfl

/-- Every output coordinate of `evalBoundedEncoder` lies strictly inside `(low i, upp i)` whenever
`low i < upp i`, regardless of network weights or input features. -/
theorem evalBoundedEncoder_mem_Ioo {d p : ℕ} (Φ : ANN) (act : ℝ → ℝ)
    (hin : Φ.inDim = d) (hout : Φ.outDim = p)
    {low upp : Fin p → ℝ} (hbounds : ∀ i, low i < upp i)
    (φ : Fin d → ℝ) (i : Fin p) :
    evalBoundedEncoder Φ act hin hout low upp φ i ∈ Set.Ioo (low i) (upp i) :=
  boundedParam_mem_Ioo (hbounds i) _

/-- Continuity of `evalBoundedEncoder` whenever the hidden activation `act` is continuous (in
particular for `selu lam α`). -/
theorem continuous_evalBoundedEncoder {d p : ℕ} (Φ : ANN) {act : ℝ → ℝ} (hact : Continuous act)
    (hin : Φ.inDim = d) (hout : Φ.outDim = p) (low upp : Fin p → ℝ) :
    Continuous (evalBoundedEncoder Φ act hin hout low upp) := by
  refine continuous_pi fun i ↦ ?_
  have hcoord : Continuous (fun φ : Fin d → ℝ ↦ Φ.realizeAt act hin hout φ i) :=
    (continuous_apply i).comp (Φ.continuous_realizeAt hact hin hout)
  exact (contDiff_boundedParam (low i) (upp i)).continuous.comp hcoord

private lemma norm_affineLayer_eval_sub_le {m n : ℕ} (L : AffineLayer m n) (x y : Fin m → ℝ) :
    ‖L.eval x - L.eval y‖ ≤ (∑ i : Fin n, ∑ j : Fin m, |L.weight i j|) * ‖x - y‖ := by
  have hC : 0 ≤ ∑ i : Fin n, ∑ j : Fin m, |L.weight i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))]
  intro i
  have hcoord : (L.eval x - L.eval y) i = ∑ j : Fin m, L.weight i j * (x j - y j) := by
    simp only [Pi.sub_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Real.norm_eq_abs, hcoord]
  calc |∑ j : Fin m, L.weight i j * (x j - y j)|
      ≤ ∑ j : Fin m, |L.weight i j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin m, |L.weight i j| * ‖x - y‖ := by
          simp_rw [abs_mul]
          exact Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) j) (abs_nonneg _)
    _ = (∑ j : Fin m, |L.weight i j|) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i' : Fin n, ∑ j : Fin m, |L.weight i' j|) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun i' : Fin n ↦ ∑ j : Fin m, |L.weight i' j|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
            (norm_nonneg _)

private lemma norm_multidimAct_sub_le {m : ℕ} {act : ℝ → ℝ} {La : ℝ}
    (hLa : 0 ≤ La) (hact : ∀ x y, |act x - act y| ≤ La * |x - y|) (x y : Fin m → ℝ) :
    ‖multidimAct act x - multidimAct act y‖ ≤ La * ‖x - y‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hLa (norm_nonneg _))]
  intro i
  rw [Real.norm_eq_abs, Pi.sub_apply, multidimAct_apply, multidimAct_apply]
  exact (hact (x i) (y i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) i) hLa)

private lemma exists_lipschitz_annChain {m n : ℕ} (c : ANNChain m n)
    {act : ℝ → ℝ} {La : ℝ} (hLa : 0 ≤ La) (hact : ∀ x y, |act x - act y| ≤ La * |x - y|) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ x y : Fin m → ℝ, ‖c.realize act x - c.realize act y‖ ≤ Lc * ‖x - y‖ := by
  induction c with
  | single L =>
    exact ⟨∑ i, ∑ j, |L.weight i j|,
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
      fun x y ↦ by simpa only [ANNChain.realize_single] using norm_affineLayer_eval_sub_le L x y⟩
  | @cons m k n head tail ih =>
    rcases ih with ⟨Ltail, hLtail_nn, hLtail⟩
    let Lhead : ℝ := ∑ i : Fin k, ∑ j : Fin m, |head.weight i j|
    have hLhead_nn : 0 ≤ Lhead :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨Ltail * (La * Lhead), mul_nonneg hLtail_nn (mul_nonneg hLa hLhead_nn), fun x y ↦ ?_⟩
    simp only [ANNChain.realize_cons]
    calc ‖tail.realize act (multidimAct act (head.eval x)) -
            tail.realize act (multidimAct act (head.eval y))‖
        ≤ Ltail * (La * (Lhead * ‖x - y‖)) :=
          (hLtail _ _).trans (mul_le_mul_of_nonneg_left
            ((norm_multidimAct_sub_le hLa hact _ _).trans
              (mul_le_mul_of_nonneg_left (norm_affineLayer_eval_sub_le head x y) hLa)) hLtail_nn)
      _ = (Ltail * (La * Lhead)) * ‖x - y‖ := by ring

private lemma norm_boundedParamVec_sub_le {p : ℕ} {low upp : Fin p → ℝ}
    (hbounds : ∀ i, low i ≤ upp i) (z₁ z₂ : Fin p → ℝ) :
    ‖boundedParamVec low upp z₁ - boundedParamVec low upp z₂‖ ≤
      (∑ i : Fin p, (upp i - low i) / 4) * ‖z₁ - z₂‖ := by
  have hLb : 0 ≤ ∑ i : Fin p, (upp i - low i) / 4 :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sub_nonneg.mpr (hbounds i)) (by norm_num)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hLb (norm_nonneg _))]
  intro i
  rw [Real.norm_eq_abs, Pi.sub_apply, boundedParamVec_apply, boundedParamVec_apply]
  have h1 : |boundedParam (low i) (upp i) (z₁ i) - boundedParam (low i) (upp i) (z₂ i)| ≤
      ((upp i - low i) / 4) * ‖z₁ - z₂‖ :=
    (abs_boundedParam_sub_le (hbounds i) _ _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (z₁ - z₂) i)
        (div_nonneg (sub_nonneg.mpr (hbounds i)) (by norm_num)))
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun j : Fin p ↦ (upp j - low j) / 4)
      (fun j _ ↦ div_nonneg (sub_nonneg.mpr (hbounds j)) (by norm_num)) (Finset.mem_univ i))
    (norm_nonneg _))

/-- Global Lipschitz continuity of `evalBoundedEncoder` on `(Fin d → ℝ) → (Fin p → ℝ)` for any
Lipschitz hidden activation `act` (in particular `selu lam α` via `abs_selu_sub_le`), supporting
the step-size discretization bound in Section 4.5. -/
theorem exists_lipschitz_evalBoundedEncoder {d p : ℕ} (Φ : ANN) {act : ℝ → ℝ} {La : ℝ}
    (hLa : 0 ≤ La) (hact : ∀ x y, |act x - act y| ≤ La * |x - y|)
    (hin : Φ.inDim = d) (hout : Φ.outDim = p)
    {low upp : Fin p → ℝ} (hbounds : ∀ i, low i ≤ upp i) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ φ₁ φ₂ : Fin d → ℝ,
        ‖evalBoundedEncoder Φ act hin hout low upp φ₁ -
          evalBoundedEncoder Φ act hin hout low upp φ₂‖ ≤ L * ‖φ₁ - φ₂‖ := by
  rcases exists_lipschitz_annChain Φ.chain hLa hact with ⟨Lc, hLc_nn, hLc⟩
  let Lb : ℝ := ∑ i : Fin p, (upp i - low i) / 4
  have hLb_nn : 0 ≤ Lb :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sub_nonneg.mpr (hbounds i)) (by norm_num)
  refine ⟨Lb * Lc, mul_nonneg hLb_nn hLc_nn, fun φ₁ φ₂ ↦ ?_⟩
  rw [evalBoundedEncoder_def, evalBoundedEncoder_def, ANN.realizeAt_def, ANN.realizeAt_def]
  have hcast1 : ‖castVec hout.symm (Φ.realize act (castVec hin φ₁)) -
      castVec hout.symm (Φ.realize act (castVec hin φ₂))‖ ≤
      ‖Φ.realize act (castVec hin φ₁) - Φ.realize act (castVec hin φ₂)‖ := by
    subst hout; simp
  have hcast2 : ‖castVec hin φ₁ - castVec hin φ₂‖ ≤ ‖φ₁ - φ₂‖ := by subst hin; simp
  calc ‖boundedParamVec low upp (castVec hout.symm (Φ.realize act (castVec hin φ₁))) -
          boundedParamVec low upp (castVec hout.symm (Φ.realize act (castVec hin φ₂)))‖
      ≤ Lb * ‖castVec hout.symm (Φ.realize act (castVec hin φ₁)) -
              castVec hout.symm (Φ.realize act (castVec hin φ₂))‖ :=
        norm_boundedParamVec_sub_le hbounds _ _
    _ ≤ Lb * (Lc * ‖φ₁ - φ₂‖) :=
        mul_le_mul_of_nonneg_left
          (hcast1.trans ((hLc _ _).trans (mul_le_mul_of_nonneg_left hcast2 hLc_nn))) hLb_nn
    _ = (Lb * Lc) * ‖φ₁ - φ₂‖ := by ring

/-- Predicate characterizing the 5-hidden-layer, 50-unit-per-layer FNN encoder architecture selected
in Section 4.1 (line 561: `dims = [d, 50, 50, 50, 50, 50, p]`). -/
def IsPaperFNNEncoderArch (Φ : ANN) (d p : ℕ) : Prop :=
  Φ.dims = [d, 50, 50, 50, 50, 50, p]

theorem IsPaperFNNEncoderArch.hiddenLength_eq {Φ : ANN} {d p : ℕ}
    (h : IsPaperFNNEncoderArch Φ d p) : Φ.hiddenLength = 5 := by
  have hlen := Φ.length_dims; rw [h] at hlen
  have hl : Φ.length = 6 := by simpa using hlen
  have hhid : Φ.hiddenLength = Φ.length - 1 := rfl
  omega

end BoundedEncoder

/-! ### 2. Isotropic Gaussian Observation Model and Squared-Error MLE -/

section GaussianMLE

/-- Single-observation squared stress error
$\frac{1}{2} \|\boldsymbol{\sigma} - \widehat{\boldsymbol{\sigma}}\|^2$. -/
noncomputable def stepSquaredLoss {Stress : Type*} [SeminormedAddCommGroup Stress]
    (σObs σHat : Stress) : ℝ :=
  (1 / 2 : ℝ) * ‖σObs - σHat‖ ^ 2

theorem stepSquaredLoss_def {Stress : Type*} [SeminormedAddCommGroup Stress]
    (σObs σHat : Stress) :
    stepSquaredLoss σObs σHat = (1 / 2 : ℝ) * ‖σObs - σHat‖ ^ 2 := rfl

/-- Empirical squared-error training loss (`\label{EQloss}`, line 413):
$L = \frac{1}{2} \sum_{n=1}^N \|\boldsymbol{\sigma}_n - \widehat{\boldsymbol{\sigma}}_n\|^2$. -/
noncomputable def squaredLoss {Stress : Type*} [SeminormedAddCommGroup Stress]
    {N : ℕ} (σObs σHat : Fin N → Stress) : ℝ :=
  (1 / 2 : ℝ) * ∑ n : Fin N, ‖σObs n - σHat n‖ ^ 2

theorem squaredLoss_def {Stress : Type*} [SeminormedAddCommGroup Stress]
    {N : ℕ} (σObs σHat : Fin N → Stress) :
    squaredLoss σObs σHat = (1 / 2 : ℝ) * ∑ n : Fin N, ‖σObs n - σHat n‖ ^ 2 := rfl

theorem squaredLoss_eq_sum_step {Stress : Type*} [SeminormedAddCommGroup Stress]
    {N : ℕ} (σObs σHat : Fin N → Stress) :
    squaredLoss σObs σHat = ∑ n : Fin N, stepSquaredLoss (σObs n) (σHat n) := by
  simp only [squaredLoss_def, stepSquaredLoss_def, Finset.mul_sum]

theorem squaredLoss_nonneg {Stress : Type*} [SeminormedAddCommGroup Stress]
    {N : ℕ} (σObs σHat : Fin N → Stress) :
    0 ≤ squaredLoss σObs σHat :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem squaredLoss_eq_zero_iff {Stress : Type*} [NormedAddCommGroup Stress]
    {N : ℕ} (σObs σHat : Fin N → Stress) :
    squaredLoss σObs σHat = 0 ↔ ∀ n, σHat n = σObs n := by
  rw [squaredLoss_def, mul_eq_zero, or_iff_right (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h n ↦ ?_, fun h n _ ↦ by rw [h n, sub_self, norm_zero, sq, mul_zero]⟩
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h n (Finset.mem_univ n))))).symm

/-- Isotropic $d$-dimensional Gaussian observation density with precision $\beta$ (Eq. (408)):
$\mathcal{N}(\boldsymbol{\sigma} \mid \widehat{\boldsymbol{\sigma}}, \beta^{-1} \mathbf{I}_d)
= \left(\frac{\beta}{2\pi}\right)^{d/2} \exp\!\left(-\frac{\beta}{2}
\|\boldsymbol{\sigma} - \widehat{\boldsymbol{\sigma}}\|^2\right)$. -/
noncomputable def gaussianDensity (d : ℕ) (β : ℝ) {Stress : Type*}
    [SeminormedAddCommGroup Stress] (σObs σHat : Stress) : ℝ :=
  (β / (2 * Real.pi)) ^ ((d : ℝ) / 2) * Real.exp (-(β / 2) * ‖σObs - σHat‖ ^ 2)

theorem gaussianDensity_def (d : ℕ) (β : ℝ) {Stress : Type*}
    [SeminormedAddCommGroup Stress] (σObs σHat : Stress) :
    gaussianDensity d β σObs σHat =
      (β / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
        Real.exp (-(β / 2) * ‖σObs - σHat‖ ^ 2) := rfl

theorem gaussianDensity_pos (d : ℕ) {β : ℝ} (hβ : 0 < β) {Stress : Type*}
    [SeminormedAddCommGroup Stress] (σObs σHat : Stress) :
    0 < gaussianDensity d β σObs σHat :=
  mul_pos (Real.rpow_pos_of_pos (div_pos hβ (by positivity)) _) (Real.exp_pos _)

/-- Isotropic Gaussian log-likelihood over `N` independent `d`-dimensional stress observations
under $\boldsymbol{\sigma}_n = \widehat{\boldsymbol{\sigma}}_n + \xi_n$,
$\xi_n \sim \mathcal{N}(\mathbf{0}, \beta^{-1} \mathbf{I}_d)$ (Eqs. (408)–(409)):
$\ell(\beta, L) = \frac{N d}{2} \log \beta - \frac{N d}{2} \log(2\pi) - \beta L$. -/
noncomputable def gaussianLogLikelihood (N d : ℕ) (β L : ℝ) : ℝ :=
  ((N : ℝ) * (d : ℝ) / 2) * Real.log β -
    ((N : ℝ) * (d : ℝ) / 2) * Real.log (2 * Real.pi) - β * L

theorem gaussianLogLikelihood_def (N d : ℕ) (β L : ℝ) :
    gaussianLogLikelihood N d β L =
      ((N : ℝ) * (d : ℝ) / 2) * Real.log β -
        ((N : ℝ) * (d : ℝ) / 2) * Real.log (2 * Real.pi) - β * L := rfl

/-- **Product Gaussian density log-likelihood identity (Eq. (409))**: for $\beta > 0$, the
logarithm of the joint isotropic Gaussian likelihood $\prod_{n=1}^N
\mathcal{N}(\boldsymbol{\sigma}_n \mid \widehat{\boldsymbol{\sigma}}_n, \beta^{-1}\mathbf{I}_d)$
equals `gaussianLogLikelihood N d β (squaredLoss σObs σHat)`. -/
theorem log_prod_gaussianDensity_eq {Stress : Type*} [SeminormedAddCommGroup Stress]
    {N : ℕ} (d : ℕ) {β : ℝ} (hβ : 0 < β) (σObs σHat : Fin N → Stress) :
    Real.log (∏ n : Fin N, gaussianDensity d β (σObs n) (σHat n)) =
      gaussianLogLikelihood N d β (squaredLoss σObs σHat) := by
  rw [Real.log_prod fun n _ ↦ (gaussianDensity_pos d hβ (σObs n) (σHat n)).ne']
  have hbase : 0 < β / (2 * Real.pi) := div_pos hβ (by positivity)
  have hterm : ∀ n : Fin N,
      Real.log (gaussianDensity d β (σObs n) (σHat n)) =
        ((d : ℝ) / 2) * (Real.log β - Real.log (2 * Real.pi)) +
          (-(β / 2) * ‖σObs n - σHat n‖ ^ 2) := fun n ↦ by
    rw [gaussianDensity_def,
      Real.log_mul (Real.rpow_pos_of_pos hbase _).ne' (Real.exp_pos _).ne',
      Real.log_rpow hbase, Real.log_exp, Real.log_div hβ.ne' (by positivity)]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  rw [gaussianLogLikelihood_def, squaredLoss_def]; ring

/-- **Equivalence of Maximum Likelihood Estimation and squared-loss minimization** (Section 3.3,
lines 411–415): for any fixed noise precision $\beta > 0$, maximizing `gaussianLogLikelihood` is
strictly equivalent to minimizing `squaredLoss`. -/
theorem gaussianLogLikelihood_le_iff_squaredLoss_ge (N d : ℕ) {β L₁ L₂ : ℝ} (hβ : 0 < β) :
    gaussianLogLikelihood N d β L₁ ≤ gaussianLogLikelihood N d β L₂ ↔ L₂ ≤ L₁ := by
  rw [gaussianLogLikelihood_def, gaussianLogLikelihood_def]
  exact ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hβ,
    fun h ↦ by have := mul_le_mul_of_nonneg_left h hβ.le; linarith⟩

/-- Maximum-likelihood noise precision $\beta^* = \frac{N d}{2 L}$ for `N` observations in dimension
`d` (reducing to $\frac{N}{2 L}$ for scalar $d = 1$). -/
noncomputable def mlePrecision (N d : ℕ) (L : ℝ) : ℝ :=
  ((N : ℝ) * (d : ℝ)) / (2 * L)

/-- Maximum-likelihood noise component variance
$(\sigma_\xi^2)^* = (\beta^*)^{-1} = \frac{2 L}{N d}$ in
$\xi \sim \mathcal{N}(\mathbf{0}, \beta^{-1} \mathbf{I}_d)$. -/
noncomputable def mleVariance (N d : ℕ) (L : ℝ) : ℝ :=
  (2 * L) / ((N : ℝ) * (d : ℝ))

theorem mleVariance_eq_inv_mlePrecision (N d : ℕ) (L : ℝ) :
    mleVariance N d L = (mlePrecision N d L)⁻¹ := by
  simp [mlePrecision, mleVariance]

/-- In dimension $d = 1$, `mlePrecision N 1 L = N / (2 * L)`, matching the algebraic formula
written on line 416 of the source. -/
theorem mlePrecision_dim_one (N : ℕ) (L : ℝ) :
    mlePrecision N 1 L = (N : ℝ) / (2 * L) := by
  simp [mlePrecision]

/-- **Exact global optimality of `mlePrecision N d L`** for the Gaussian log-likelihood over all
positive precisions $\beta \in (0, \infty)$ when $N \ge 1, d \ge 1, L > 0$, with equality iff
$\beta = \beta^*$. -/
theorem isMaxOn_gaussianLogLikelihood_mlePrecision {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    {L : ℝ} (hL : 0 < L) :
    IsMaxOn (fun β ↦ gaussianLogLikelihood N d β L) (Set.Ioi 0) (mlePrecision N d L) ∧
      ∀ β > 0, gaussianLogLikelihood N d β L =
          gaussianLogLikelihood N d (mlePrecision N d L) L → β = mlePrecision N d L := by
  set M : ℝ := (N : ℝ) * (d : ℝ) / 2
  have hM : 0 < M := by
    dsimp only [M]
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  have hβstar_eq : mlePrecision N d L = M / L := by dsimp only [mlePrecision, M]; ring
  have hβstar_pos : 0 < mlePrecision N d L := by rw [hβstar_eq]; exact div_pos hM hL
  have hdiff : ∀ β > 0,
      gaussianLogLikelihood N d (mlePrecision N d L) L - gaussianLogLikelihood N d β L =
        M * ((β / mlePrecision N d L - 1) - Real.log (β / mlePrecision N d L)) := by
    intro β hβ
    have hlog : Real.log (β / mlePrecision N d L) = Real.log β - Real.log (mlePrecision N d L) :=
      Real.log_div hβ.ne' hβstar_pos.ne'
    rw [gaussianLogLikelihood_def, gaussianLogLikelihood_def, hlog]
    have hprod : mlePrecision N d L * L = (N : ℝ) * (d : ℝ) / 2 := by
      rw [hβstar_eq]; dsimp only [M]; field_simp [hL.ne']
    have hterm : ((N : ℝ) * (d : ℝ) / 2) * (β / mlePrecision N d L) = β * L := by
      rw [← hprod]; field_simp [hβstar_pos.ne']
    dsimp only [M]; linarith [hprod, hterm]
  refine ⟨fun β hβ ↦ ?_, fun β hβ heq ↦ ?_⟩
  · have hsub := hdiff β hβ
    have hlog_le := Real.log_le_sub_one_of_pos (div_pos hβ hβstar_pos)
    have hnn : 0 ≤ M * ((β / mlePrecision N d L - 1) - Real.log (β / mlePrecision N d L)) :=
      mul_nonneg hM.le (by linarith)
    exact sub_nonneg.mp (hsub ▸ hnn)
  · have hsub := hdiff β hβ
    rw [heq, sub_self] at hsub
    have hzero : (β / mlePrecision N d L - 1) - Real.log (β / mlePrecision N d L) = 0 :=
      (mul_eq_zero.mp hsub.symm).resolve_left hM.ne'
    have hlog_eq : Real.log (β / mlePrecision N d L) = β / mlePrecision N d L - 1 := by linarith
    have hexp_eq : Real.exp (β / mlePrecision N d L - 1) = (β / mlePrecision N d L - 1) + 1 := by
      rw [← hlog_eq, Real.exp_log (div_pos hβ hβstar_pos)]; linarith [hlog_eq]
    have hy0 : β / mlePrecision N d L - 1 = 0 := by
      by_contra hne
      linarith [hexp_eq, Real.add_one_lt_exp hne]
    exact (div_eq_one_iff_eq hβstar_pos.ne').mp (by linarith)

/-- **Compiled-source discrepancy counterexample (Section 3.3, line 416)**:
for $N = 10$ observations, dimension $d = 1$, and nonzero empirical misfit $L = 1$ (so
$\sigma_n - \widehat{\sigma}_n$ has squared loss $1$), the literal formula $\beta = N / (2 L) = 5$
equals the MLE precision `mlePrecision 10 1 1 = 5`, whereas the true MLE noise variance in
$\mathcal{N}(0, \beta^{-1} I)$ is $\beta^{-1} = 2 L / N = 1 / 5 \ne 5$; furthermore, in dimension
$d = 3$ with $N = 10, L = 1$, the MLE precision is $N d / (2 L) = 15 \ne N / (2 L) = 5$. -/
theorem erratum_mle_precision_ne_variance :
    mlePrecision 10 1 1 = (10 : ℝ) / (2 * 1) ∧
      mleVariance 10 1 1 ≠ (10 : ℝ) / (2 * 1) ∧
      mlePrecision 10 3 1 ≠ (10 : ℝ) / (2 * 1) := by
  simp only [mlePrecision, mleVariance]
  norm_num

end GaussianMLE

/-! ### 3. Exact Backpropagation Through Time (Section 3.3, Eq. (419)) -/

section BackpropThroughTime

section StateAndStressBPTT

variable {W Param State Strain : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Param] [NormedSpace ℝ Param]
  [NormedAddCommGroup State] [NormedSpace ℝ State]

/-- Ordered composition of state-transition Jacobians
$\prod_{\tilde{t} = s + 1}^{t}
\frac{\partial \boldsymbol{\alpha}_{\tilde{t}}}{\partial \boldsymbol{\alpha}_{\tilde{t}-1}}$
mapping a perturbation in $\boldsymbol{\alpha}_{s+1}$ (produced at step $s$) forward to
$\boldsymbol{\alpha}_{t+1}$ (consumed at step $t \ge s$):
- for $k = 0$ (same step): `id`,
- for $k + 1$: `dαdα (s + k + 1) ∘ stateTransitionProd dαdα s k`. -/
def stateTransitionProd (dαdα : ℕ → (State →L[ℝ] State)) (s : ℕ) :
    ℕ → (State →L[ℝ] State)
  | 0 => ContinuousLinearMap.id ℝ State
  | k + 1 => (dαdα (s + k + 1)).comp (stateTransitionProd dαdα s k)

@[simp, grind =]
theorem stateTransitionProd_zero (dαdα : ℕ → (State →L[ℝ] State)) (s : ℕ) :
    stateTransitionProd dαdα s 0 = ContinuousLinearMap.id ℝ State := rfl

@[simp, grind =]
theorem stateTransitionProd_succ (dαdα : ℕ → (State →L[ℝ] State)) (s k : ℕ) :
    stateTransitionProd dαdα s (k + 1) =
      (dαdα (s + k + 1)).comp (stateTransitionProd dαdα s k) := rfl

/-- Total Fréchet derivative $\frac{\mathrm{d} \boldsymbol{\alpha}_{t+1}}{\mathrm{d} \mathbf{w}}$
of the unrolled internal state after step `t` (`0`-indexed steps $0, \dots, t$):
$\frac{\partial \boldsymbol{\alpha}_t}{\partial \boldsymbol{\theta}_t}
\frac{\partial \boldsymbol{\theta}_t}{\partial \mathbf{w}} +
\sum_{\bar{t}=0}^{t-1} \left(\prod_{\tilde{t}=\bar{t}+1}^{t}
\frac{\partial \boldsymbol{\alpha}_{\tilde{t}}}{\partial \boldsymbol{\alpha}_{\tilde{t}-1}}\right)
\frac{\partial \boldsymbol{\alpha}_{\bar{t}}}{\partial \boldsymbol{\theta}_{\bar{t}}}
\frac{\partial \boldsymbol{\theta}_{\bar{t}}}{\partial \mathbf{w}}$. -/
noncomputable def bpttStateDeriv
    (dαdα : ℕ → (State →L[ℝ] State))
    (dαdθ : ℕ → (Param →L[ℝ] State))
    (dθdw : ℕ → (W →L[ℝ] Param)) (t : ℕ) : W →L[ℝ] State :=
  (dαdθ t).comp (dθdw t) +
    ∑ s ∈ Finset.range t,
      (stateTransitionProd dαdα s (t - s)).comp ((dαdθ s).comp (dθdw s))

/-- **Inductive BPTT state-derivative theorem**: if at each step $s \le t$, the parameter map
`w ↦ θMap w s` has Fréchet derivative `dθdw s` at `w₀` and the state update
`(α, θ) ↦ M.updateState (εPath s) α θ` has partial Fréchet derivatives `dαdα s` and `dαdθ s`
along the unrolled trajectory, then `w ↦ M.unrollState α₀ εPath (θMap w) (t + 1)` is Fréchet
differentiable at `w₀` with exact derivative `bpttStateDeriv dαdα dαdθ dθdw t`. -/
theorem hasFDerivAt_unrollState_bptt
    {Stress : Type*}
    (M : ConstitutiveModel Strain Stress State Param)
    (α₀ : State) (εPath : ℕ → Strain) (θMap : W → ℕ → Param) (w₀ : W)
    (dαdα : ℕ → (State →L[ℝ] State))
    (dαdθ : ℕ → (Param →L[ℝ] State))
    (dθdw : ℕ → (W →L[ℝ] Param))
    (t : ℕ)
    (hθ : ∀ s ≤ t, HasFDerivAt (fun w ↦ θMap w s) (dθdw s) w₀)
    (hA : ∀ s ≤ t, HasFDerivAt
      (fun p : State × Param ↦ M.updateState (εPath s) p.1 p.2)
      ((dαdα s).coprod (dαdθ s))
      (M.unrollState α₀ εPath (θMap w₀) s, θMap w₀ s)) :
    HasFDerivAt (fun w ↦ M.unrollState α₀ εPath (θMap w) (t + 1))
      (bpttStateDeriv dαdα dαdθ dθdw t) w₀ := by
  induction t with
  | zero =>
    have hcomp := (hA 0 (le_refl 0)).comp w₀ ((hasFDerivAt_const α₀ w₀).prodMk (hθ 0 (le_refl 0)))
    have heq : ((dαdα 0).coprod (dαdθ 0)).comp ((0 : W →L[ℝ] State).prod (dθdw 0)) =
        bpttStateDeriv dαdα dαdθ dθdw 0 := by ext dw; simp [bpttStateDeriv]
    rwa [heq] at hcomp
  | succ t ih =>
    have ih' := ih (fun s hs ↦ hθ s (Nat.le_succ_of_le hs)) (fun s hs ↦ hA s (Nat.le_succ_of_le hs))
    have hcomp := (hA (t + 1) (le_refl (t + 1))).comp w₀ (ih'.prodMk (hθ (t + 1) (le_refl (t + 1))))
    have heq : ((dαdα (t + 1)).coprod (dαdθ (t + 1))).comp
        ((bpttStateDeriv dαdα dαdθ dθdw t).prod (dθdw (t + 1))) =
        bpttStateDeriv dαdα dαdθ dθdw (t + 1) := by
      ext dw
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
        ContinuousLinearMap.prod_apply, bpttStateDeriv, FunLike.coe_add, FunLike.coe_sum,
        Pi.add_apply, Finset.sum_apply, map_add, map_sum, Finset.sum_range_succ]
      rw [show t + 1 - t = 1 by omega, stateTransitionProd_succ, stateTransitionProd_zero,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Nat.add_zero]
      have hsum_eq :
          ∑ s ∈ Finset.range t,
              dαdα (t + 1) (stateTransitionProd dαdα s (t - s) (dαdθ s (dθdw s dw))) =
            ∑ s ∈ Finset.range t,
              stateTransitionProd dαdα s (t + 1 - s) (dαdθ s (dθdw s dw)) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hst : s < t := Finset.mem_range.mp hs
        rw [show t + 1 - s = (t - s) + 1 by omega, stateTransitionProd_succ,
          show s + (t - s) + 1 = t + 1 by omega, ContinuousLinearMap.comp_apply]
      rw [hsum_eq]; abel
    rwa [heq] at hcomp

section StressBPTT

variable {Stress : Type*} [NormedAddCommGroup Stress] [NormedSpace ℝ Stress]

/-- Total Fréchet derivative $\frac{\mathrm{d} \widehat{\boldsymbol{\sigma}}_t}{\mathrm{d}
\mathbf{w}}$
matching the curly-brace factor of Eq. (419) (lines 420–424):
$\frac{\partial \widehat{\boldsymbol{\sigma}}_t}{\partial \boldsymbol{\theta}_t}
\frac{\partial \boldsymbol{\theta}_t}{\partial \mathbf{w}}
+ \frac{\partial \widehat{\boldsymbol{\sigma}}_t}{\partial \boldsymbol{\alpha}_t}
  \frac{\partial \boldsymbol{\alpha}_t}{\partial \boldsymbol{\theta}_t}
  \frac{\partial \boldsymbol{\theta}_t}{\partial \mathbf{w}}
+ \frac{\partial \widehat{\boldsymbol{\sigma}}_t}{\partial \boldsymbol{\alpha}_t}
  \sum_{\bar{t}=0}^{t-1}
  \left(\prod_{\tilde{t}=\bar{t}+1}^{t}
    \frac{\partial \boldsymbol{\alpha}_{\tilde{t}}}{\partial
    \boldsymbol{\alpha}_{\tilde{t}-1}}\right)
  \frac{\partial \boldsymbol{\alpha}_{\bar{t}}}{\partial \boldsymbol{\theta}_{\bar{t}}}
  \frac{\partial \boldsymbol{\theta}_{\bar{t}}}{\partial \mathbf{w}}$. -/
noncomputable def bpttStressDeriv
    (dσdθ : Param →L[ℝ] Stress) (dσdα : State →L[ℝ] Stress)
    (dαdα : ℕ → (State →L[ℝ] State)) (dαdθ : ℕ → (Param →L[ℝ] State))
    (dθdw : ℕ → (W →L[ℝ] Param)) (t : ℕ) : W →L[ℝ] Stress :=
  dσdθ.comp (dθdw t) +
    dσdα.comp ((dαdθ t).comp (dθdw t)) +
    dσdα.comp (∑ s ∈ Finset.range t,
      (stateTransitionProd dαdα s (t - s)).comp ((dαdθ s).comp (dθdw s)))

theorem bpttStressDeriv_eq_comp_bpttStateDeriv
    (dσdθ : Param →L[ℝ] Stress) (dσdα : State →L[ℝ] Stress)
    (dαdα : ℕ → (State →L[ℝ] State)) (dαdθ : ℕ → (Param →L[ℝ] State))
    (dθdw : ℕ → (W →L[ℝ] Param)) (t : ℕ) :
    bpttStressDeriv dσdθ dσdα dαdα dαdθ dθdw t =
      dσdθ.comp (dθdw t) + dσdα.comp (bpttStateDeriv dαdα dαdθ dθdw t) := by
  ext dw; simp [bpttStressDeriv, bpttStateDeriv, add_assoc]

/-- **Unrolled stress BPTT derivative theorem**: proves the exact three-term chain-rule expansion
inside the braces of Eq. (419) for the unrolled stress
$\widehat{\boldsymbol{\sigma}}_t(\mathbf{w})$. -/
theorem hasFDerivAt_unrollStress_bptt
    (M : ConstitutiveModel Strain Stress State Param)
    (α₀ : State) (εPath : ℕ → Strain) (θMap : W → ℕ → Param) (w₀ : W) (t : ℕ)
    (dσdθ : Param →L[ℝ] Stress) (dσdα : State →L[ℝ] Stress)
    (dαdα : ℕ → (State →L[ℝ] State)) (dαdθ : ℕ → (Param →L[ℝ] State))
    (dθdw : ℕ → (W →L[ℝ] Param))
    (hθ : ∀ s ≤ t, HasFDerivAt (fun w ↦ θMap w s) (dθdw s) w₀)
    (hA : ∀ s ≤ t, HasFDerivAt
      (fun p : State × Param ↦ M.updateState (εPath s) p.1 p.2)
      ((dαdα s).coprod (dαdθ s))
      (M.unrollState α₀ εPath (θMap w₀) s, θMap w₀ s))
    (hS : HasFDerivAt
      (fun p : State × Param ↦ M.evalStress (εPath t) p.1 p.2)
      (dσdα.coprod dσdθ)
      (M.unrollState α₀ εPath (θMap w₀) (t + 1), θMap w₀ t)) :
    HasFDerivAt (fun w ↦ M.unrollStress α₀ εPath (θMap w) t)
      (bpttStressDeriv dσdθ dσdα dαdα dαdθ dθdw t) w₀ := by
  have hstate := hasFDerivAt_unrollState_bptt M α₀ εPath θMap w₀ dαdα dαdθ dθdw t hθ hA
  have hcomp := hS.comp w₀ (hstate.prodMk (hθ t (le_refl t)))
  have heq : (dσdα.coprod dσdθ).comp ((bpttStateDeriv dαdα dαdθ dθdw t).prod (dθdw t)) =
      bpttStressDeriv dσdθ dσdα dαdα dαdθ dθdw t := by
    rw [bpttStressDeriv_eq_comp_bpttStateDeriv]; ext dw; simp [add_comm]
  rwa [heq] at hcomp

end StressBPTT

end StateAndStressBPTT

section LossBPTT

variable {W Param State Stress Strain : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Param] [NormedSpace ℝ Param]
  [NormedAddCommGroup State] [NormedSpace ℝ State]
  [NormedAddCommGroup Stress] [InnerProductSpace ℝ Stress]

private lemma hasFDerivAt_half_norm_sub_sq
    (σObs : Stress) {f : W → Stress} {df : W →L[ℝ] Stress} {w₀ : W} (hf : HasFDerivAt f df w₀) :
    HasFDerivAt (fun w ↦ stepSquaredLoss σObs (f w))
      ((innerSL ℝ (f w₀ - σObs)).comp df) w₀ := by
  have hmul := ((hasFDerivAt_id (𝕜 := ℝ) (f w₀ - σObs)).norm_sq).const_smul (1 / 2 : ℝ)
  have hlin : (1 / 2 : ℝ) • ((2 : ℕ) • ((innerSL ℝ (id (f w₀ - σObs))).comp
      (ContinuousLinearMap.id ℝ Stress))) = innerSL ℝ (f w₀ - σObs) := by
    rw [ContinuousLinearMap.comp_id, id_eq, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  have hcomp := (hmul.congr_fderiv hlin).comp w₀ (hf.sub_const σObs)
  have hfn : (fun w ↦ stepSquaredLoss σObs (f w)) = fun w ↦ (1 / 2 : ℝ) * ‖f w - σObs‖ ^ 2 :=
    funext fun w ↦ by rw [stepSquaredLoss_def, norm_sub_rev]
  rwa [hfn]

/-- **Headline Backpropagation Through Time (BPTT) theorem (Section 3.3, Eq. (419))**:
for any inner-product stress space `Stress`, the Fréchet derivative of the step-$t$ squared-error
loss $L_t(\mathbf{w}) =
\frac{1}{2} \|\boldsymbol{\sigma}_t - \widehat{\boldsymbol{\sigma}}_t(\mathbf{w})\|^2$
with respect to the network weights $\mathbf{w}$ equals the composition of
$\frac{\partial L_t}{\partial \widehat{\boldsymbol{\sigma}}_t} =
\langle \widehat{\boldsymbol{\sigma}}_t - \boldsymbol{\sigma}_t, \cdot \rangle$
with the three-term unrolled derivative `bpttStressDeriv`:
1. $\frac{\partial \widehat{\boldsymbol{\sigma}}_t}{\partial \boldsymbol{\theta}_t}
   \frac{\partial \boldsymbol{\theta}_t}{\partial \mathbf{w}}$,
2. $\frac{\partial \widehat{\boldsymbol{\sigma}}_t}{\partial \boldsymbol{\alpha}_t}
   \frac{\partial \boldsymbol{\alpha}_t}{\partial \boldsymbol{\theta}_t}
   \frac{\partial \boldsymbol{\theta}_t}{\partial \mathbf{w}}$,
3. $\frac{\partial \widehat{\boldsymbol{\sigma}}_t}{\partial \boldsymbol{\alpha}_t}
   \sum_{\bar{t}=0}^{t-1} (\prod_{\tilde{t}=\bar{t}+1}^{t}
   \frac{\partial \boldsymbol{\alpha}_{\tilde{t}}}{\partial \boldsymbol{\alpha}_{\tilde{t}-1}})
   \frac{\partial \boldsymbol{\alpha}_{\bar{t}}}{\partial \boldsymbol{\theta}_{\bar{t}}}
   \frac{\partial \boldsymbol{\theta}_{\bar{t}}}{\partial \mathbf{w}}$. -/
theorem hasFDerivAt_stepSquaredLoss_bptt
    (M : ConstitutiveModel Strain Stress State Param)
    (α₀ : State) (εPath : ℕ → Strain) (σObs : Stress) (θMap : W → ℕ → Param) (w₀ : W) (t : ℕ)
    (dσdθ : Param →L[ℝ] Stress) (dσdα : State →L[ℝ] Stress)
    (dαdα : ℕ → (State →L[ℝ] State)) (dαdθ : ℕ → (Param →L[ℝ] State))
    (dθdw : ℕ → (W →L[ℝ] Param))
    (hθ : ∀ s ≤ t, HasFDerivAt (fun w ↦ θMap w s) (dθdw s) w₀)
    (hA : ∀ s ≤ t, HasFDerivAt
      (fun p : State × Param ↦ M.updateState (εPath s) p.1 p.2)
      ((dαdα s).coprod (dαdθ s))
      (M.unrollState α₀ εPath (θMap w₀) s, θMap w₀ s))
    (hS : HasFDerivAt
      (fun p : State × Param ↦ M.evalStress (εPath t) p.1 p.2)
      (dσdα.coprod dσdθ)
      (M.unrollState α₀ εPath (θMap w₀) (t + 1), θMap w₀ t)) :
    HasFDerivAt (fun w ↦ stepSquaredLoss σObs (M.unrollStress α₀ εPath (θMap w) t))
      ((innerSL ℝ (M.unrollStress α₀ εPath (θMap w₀) t - σObs)).comp
        (bpttStressDeriv dσdθ dσdα dαdα dαdθ dθdw t)) w₀ :=
  hasFDerivAt_half_norm_sub_sq σObs
    (hasFDerivAt_unrollStress_bptt M α₀ εPath θMap w₀ t dσdθ dσdα dαdα dαdθ dθdw hθ hA hS)

/-- **Concrete non-degenerate BPTT witness**: instantiates `hasFDerivAt_stepSquaredLoss_bptt` on a
1D linear-relaxation / elastic-viscous constitutive model
$\alpha_t = \frac{1}{2} \alpha_{t-1} + \theta \varepsilon_t$,
$\sigma_t = \theta (\varepsilon_t - \alpha_t)$ along a constant unit strain path
$\varepsilon_s = 1$ with parameter map $\theta(w, s) = w$, zero target stress, initial state
$\alpha_0 = 0$, and horizon $t = 2$, verifying both the exact Fréchet derivative formula and
non-vanishing sensitivity $\mathrm{D}_w L_2(1)(1) = \frac{15}{8} \ne 0$. -/
theorem exists_stepSquaredLoss_bptt_witness :
    ∃ (M : ConstitutiveModel ℝ ℝ ℝ ℝ) (α₀ : ℝ) (εPath : ℕ → ℝ) (σObs : ℝ)
      (θMap : ℝ → ℕ → ℝ) (w₀ : ℝ) (t : ℕ)
      (dσdθ : ℝ →L[ℝ] ℝ) (dσdα : ℝ →L[ℝ] ℝ)
      (dαdα : ℕ → (ℝ →L[ℝ] ℝ)) (dαdθ : ℕ → (ℝ →L[ℝ] ℝ))
      (dθdw : ℕ → (ℝ →L[ℝ] ℝ)),
      HasFDerivAt (fun w ↦ stepSquaredLoss σObs (M.unrollStress α₀ εPath (θMap w) t))
        ((innerSL ℝ (M.unrollStress α₀ εPath (θMap w₀) t - σObs)).comp
          (bpttStressDeriv dσdθ dσdα dαdα dαdθ dθdw t)) w₀ ∧
        ((innerSL ℝ (M.unrollStress α₀ εPath (θMap w₀) t - σObs)).comp
          (bpttStressDeriv dσdθ dσdα dαdα dαdθ dθdw t)) 1 ≠ 0 := by
  let M : ConstitutiveModel ℝ ℝ ℝ ℝ :=
    { updateState := fun ε α θ ↦ (1 / 2 : ℝ) * α + θ * ε
      evalStress := fun ε α θ ↦ θ * (ε - α) }
  let dαdα : ℕ → (ℝ →L[ℝ] ℝ) := fun _ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let dαdθ : ℕ → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let dθdw : ℕ → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let dσdα : ℝ →L[ℝ] ℝ := (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let dσdθ : ℝ →L[ℝ] ℝ := (-3 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  refine ⟨M, 0, fun _ ↦ 1, 0, fun w _ ↦ w, 1, 2, dσdθ, dσdα, dαdα, dαdθ, dθdw, ?_, ?_⟩
  · refine hasFDerivAt_stepSquaredLoss_bptt M 0 (fun _ ↦ 1) 0 (fun w _ ↦ w) 1 2
      dσdθ dσdα dαdα dαdθ dθdw (fun s _ ↦ hasFDerivAt_id 1) (fun s _ ↦ ?_) ?_
    · have hfn : (fun p : ℝ × ℝ ↦ M.updateState 1 p.1 p.2) =
          fun p : ℝ × ℝ ↦ ((dαdα s).coprod (dαdθ s)) p := by
        ext p; simp [M, dαdα, dαdθ]
      rw [hfn]; exact ((dαdα s).coprod (dαdθ s)).hasFDerivAt
    · have hu3 : M.unrollState 0 (fun _ ↦ 1) (fun _ ↦ 1) 3 = 7 / 4 := by
        simp only [M, ConstitutiveModel.unrollState_succ, ConstitutiveModel.unrollState_zero]
        norm_num
      have hmul :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
          (p := (M.unrollState 0 (fun _ ↦ 1) (fun _ ↦ 1) 3, 1))).mul
          ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
            (p := (M.unrollState 0 (fun _ ↦ 1) (fun _ ↦ 1) 3, 1))).const_sub 1)
      refine hmul.congr_fderiv ?_
      rw [hu3]; ext <;> simp [dσdα, dσdθ]; norm_num
  · have hstress : M.unrollStress 0 (fun _ ↦ 1) (fun _ ↦ 1) 2 = -3 / 4 := by
      simp only [M, ConstitutiveModel.unrollStress_def, ConstitutiveModel.unrollState_succ,
        ConstitutiveModel.unrollState_zero]
      norm_num
    rw [hstress]
    simp [bpttStressDeriv, stateTransitionProd, dσdθ, dσdα, dαdα, dαdθ, dθdw,
      Finset.sum_range_succ]
    norm_num

end LossBPTT

end BackpropThroughTime

end Papers.arxiv_2301_13547
