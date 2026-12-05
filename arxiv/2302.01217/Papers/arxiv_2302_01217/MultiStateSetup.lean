module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Litu Rout, Advait Parulekar, Constantine
   Caramanis, Sanjay Shakkottai, "A Theoretical Justification for Image Inpainting using
   Denoising Diffusion Probabilistic Models", arXiv:2302.01217 (v1),
   https://arxiv.org/abs/2302.01217v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01217.TwoStateInpainting
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Multi-State DDPM Schedule Setup and Covariance Identities (`arXiv:2302.01217v1`)

This module formalizes the multi-state DDPM schedule expectations, Woodbury normal-equation
identities, exact uncommuted normal equation, and Gaussian second-moment helpers from Section 3.2.4
and Appendices A.5–A.6 of Rout, Parulekar, Caramanis, and Shakkottai (`arXiv:2302.01217v1`):

1. **Uniform Time Expectation & Schedule Coefficients**:
   - `uniformTimeExpectation` over $\{1, \dots, T\}$, closed-form coefficients `multiStateGamma`
     ($\gamma$), `multiStateNu` ($\nu$), `multiStateBarNu` ($\bar{\nu}$), and exact uncommuted
     coefficients `multiStateExactGamma` ($\gamma_{\mathrm{exact}}$) and `multiStateExactNu`
     ($\nu_{\mathrm{exact}}$).
   - Exact $T = 1$ reduction to the two-state solution (`multiStateNu_one`, `multiStateGamma_one`,
     `multiStateBarNu_one`, `multiStateClosedFormWeights_one_eq`).
2. **Augmented Model & Woodbury Normal-Equation Identities**:
   - Augmented $d \times (d + 1)$ parameter matrix `augmentedWeights` and linear predictor
     `augmentedLinearModel` ($\mathbf{W}\mathbf{x}_t + t\mathbf{b}$).
   - Commuted Woodbury product identities from Appendices A.5 and A.6
     (`multiState_woodbury_product_eq`, `multiStateIndep_woodbury_product_eq`) alongside the exact
     uncommuted normal equations (`multiStateExactOptimal_mul_expectedCov`,
     `multiStateIndep_exact_normal_equation`) and coincidence conditions
     (`multiStateClosedForm_eq_exactOptimal`).
3. **Shared Multi-State Gaussian Integration & Uniqueness Helpers**:
   - Three-block independent Gaussian quadratic norm expectation
     `integral_norm_sq_matVecMul_triple_stdGaussian_prod`.
   - Quadratic uniqueness lemma `eq_zero_of_uniformTimeExpectation_trace_add_norm_eq_zero`.

## Main declarations

* `Papers.arxiv_2302_01217.uniformTimeExpectation`
* `Papers.arxiv_2302_01217.multiStateGamma`
* `Papers.arxiv_2302_01217.multiStateNu`
* `Papers.arxiv_2302_01217.multiStateBarNu`
* `Papers.arxiv_2302_01217.augmentedWeights`
* `Papers.arxiv_2302_01217.augmentedLinearModel`
* `Papers.arxiv_2302_01217.multiStateClosedFormWeights`
* `Papers.arxiv_2302_01217.multiStateIndepClosedFormWeights`
* `Papers.arxiv_2302_01217.multiStateClosedFormWeights_one_eq`
* `Papers.arxiv_2302_01217.multiStateIndepClosedFormWeights_one_eq`
* `Papers.arxiv_2302_01217.multiState_woodbury_product_eq`
* `Papers.arxiv_2302_01217.multiStateIndep_woodbury_product_eq`
* `Papers.arxiv_2302_01217.multiStateExactGamma`
* `Papers.arxiv_2302_01217.multiStateExactNu`
* `Papers.arxiv_2302_01217.multiStateExactOptimal_mul_expectedCov`
* `Papers.arxiv_2302_01217.multiStateClosedForm_eq_exactOptimal`

## Source correspondence

* Section 3.2.4 (`subsec:main-slow-jump`) & Appendices A.5–A.6
  (`subsec:prf-thm-gen-d-dim-t-state`, `subsec:prf-cor-gen-d-dim-t-state`):
  `uniformTimeExpectation`, `multiStateGamma`, `multiStateNu`, `multiStateBarNu`,
  `augmentedWeights`, `augmentedLinearModel`, `multiStateClosedFormWeights`,
  `multiStateIndepClosedFormWeights`, `multiState_woodbury_product_eq`,
  `multiStateIndep_woodbury_product_eq`, `multiStateIndep_exact_normal_equation`,
  `multiStateExactGamma`, `multiStateExactNu`, `multiStateExactOptimal_mul_expectedCov`,
  `multiStateClosedForm_eq_exactOptimal`.

## Formalization Notes

* In `arXiv:2302.01217v1`, Appendix A.5 commutes $\mathbb{E}_t$ with matrix inversion;
  `multiState_woodbury_product_eq` records the Appendix A.5 commuted identity while
  `multiStateExactOptimal_mul_expectedCov` and `multiStateClosedForm_eq_exactOptimal` characterize
  the exact uncommuted normal equation and when the two agree.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp Filter
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator BigOperators Topology

namespace Papers.arxiv_2302_01217

/-! ### Uniform Time Expectation and Schedule Coefficients ($\gamma$, $\nu$, $\bar{\nu}$) -/

section ScheduleCoefficients

variable {d k : ℕ}

/-- Uniform expectation $\mathbb{E}_{t \sim \mathrm{Uniform}\{1, \dots, T\}}[f(t)] =
\frac{1}{T} \sum_{t=1}^T f(t)$ over the discrete time steps $\{1, \dots, T\}$. -/
noncomputable def uniformTimeExpectation (T : ℕ) (f : ℕ → ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T, f (s + 1)

lemma uniformTimeExpectation_def (T : ℕ) (f : ℕ → ℝ) :
    uniformTimeExpectation T f = (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T, f (s + 1) := rfl

@[simp]
lemma uniformTimeExpectation_one (f : ℕ → ℝ) :
    uniformTimeExpectation 1 f = f 1 := by
  simp [uniformTimeExpectation]

lemma uniformTimeExpectation_const {T : ℕ} (hT : T ≠ 0) (c : ℝ) :
    uniformTimeExpectation T (fun _ ↦ c) = c := by
  have hTR : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  simp [uniformTimeExpectation, inv_mul_cancel_left₀ hTR]

lemma uniformTimeExpectation_add (T : ℕ) (f g : ℕ → ℝ) :
    uniformTimeExpectation T (fun t ↦ f t + g t) =
      uniformTimeExpectation T f + uniformTimeExpectation T g := by
  simp [uniformTimeExpectation, Finset.sum_add_distrib, mul_add]

lemma uniformTimeExpectation_sub (T : ℕ) (f g : ℕ → ℝ) :
    uniformTimeExpectation T (fun t ↦ f t - g t) =
      uniformTimeExpectation T f - uniformTimeExpectation T g := by
  simp [uniformTimeExpectation, Finset.sum_sub_distrib, mul_sub]

lemma uniformTimeExpectation_const_mul (T : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    uniformTimeExpectation T (fun t ↦ c * f t) = c * uniformTimeExpectation T f := by
  simp [uniformTimeExpectation, ← Finset.mul_sum, mul_left_comm]

/-- For any variance schedule with $\bar{\alpha}_t \ne 1$ on $1 \le t \le T$ ($T \ne 0$),
$\mathbb{E}_t[\frac{1}{1 - \bar{\alpha}_t}] -
\mathbb{E}_t[\frac{\bar{\alpha}_t}{1 - \bar{\alpha}_t}] = 1$. -/
lemma uniformTimeExpectation_inv_sub_alphaBar_div {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hBar : ∀ s ∈ Finset.range T, alphaBar β (s + 1) ≠ 1) :
    uniformTimeExpectation T (fun t ↦ 1 / (1 - alphaBar β t)) -
      uniformTimeExpectation T (fun t ↦ alphaBar β t / (1 - alphaBar β t)) = 1 := by
  rw [← uniformTimeExpectation_sub]
  have hTR : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  rw [uniformTimeExpectation]
  have hSum : ∑ s ∈ Finset.range T,
      (1 / (1 - alphaBar β (s + 1)) - alphaBar β (s + 1) / (1 - alphaBar β (s + 1))) =
      ∑ _s ∈ Finset.range T, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hne : 1 - alphaBar β (s + 1) ≠ 0 := sub_ne_zero.mpr (hBar s hs).symm
    rw [← sub_div, div_self hne]
  rw [hSum]
  simp [inv_mul_cancel₀ hTR]

/-- The isotropic identity coefficient
$\gamma := \mathbb{E}_t[\frac{1}{1 - \bar{\alpha}_t}]
\mathbb{E}_t[\sqrt{\alpha_t}(1 - \bar{\alpha}_{t-1})]$ in the $(T + 1)$-state DDPM closed-form
solution. -/
noncomputable def multiStateGamma (β : ℕ → ℝ) (T : ℕ) : ℝ :=
  uniformTimeExpectation T (fun t ↦ 1 / (1 - alphaBar β t)) *
    uniformTimeExpectation T
      (fun t ↦ Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)))

lemma multiStateGamma_def (β : ℕ → ℝ) (T : ℕ) :
    multiStateGamma β T =
      uniformTimeExpectation T (fun t ↦ 1 / (1 - alphaBar β t)) *
        uniformTimeExpectation T
          (fun t ↦ Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1))) := rfl

/-- The subspace projection coefficient
$\nu := \mathbb{E}_t[\frac{1}{1 - \bar{\alpha}_t}]
\mathbb{E}_t[\bar{\alpha}_{t-1}\sqrt{\alpha_t}] -
\mathbb{E}_t[\frac{\bar{\alpha}_t}{1 - \bar{\alpha}_t}]
\mathbb{E}_t[\sqrt{\alpha_t}]$ in the $(T + 1)$-state DDPM closed-form solution. -/
noncomputable def multiStateNu (β : ℕ → ℝ) (T : ℕ) : ℝ :=
  uniformTimeExpectation T (fun t ↦ 1 / (1 - alphaBar β t)) *
      uniformTimeExpectation T (fun t ↦ alphaBar β (t - 1) * Real.sqrt (alphaStep β t)) -
    uniformTimeExpectation T (fun t ↦ alphaBar β t / (1 - alphaBar β t)) *
      uniformTimeExpectation T (fun t ↦ Real.sqrt (alphaStep β t))

lemma multiStateNu_def (β : ℕ → ℝ) (T : ℕ) :
    multiStateNu β T =
      uniformTimeExpectation T (fun t ↦ 1 / (1 - alphaBar β t)) *
          uniformTimeExpectation T (fun t ↦ alphaBar β (t - 1) * Real.sqrt (alphaStep β t)) -
        uniformTimeExpectation T (fun t ↦ alphaBar β t / (1 - alphaBar β t)) *
          uniformTimeExpectation T (fun t ↦ Real.sqrt (alphaStep β t)) := rfl

/-- The subspace projection coefficient
$\bar{\nu} := \mathbb{E}_t[\frac{1}{1 - \bar{\alpha}_t}]
\mathbb{E}_t[\bar{\alpha}_{t-1}\sqrt{\alpha_t}] -
\mathbb{E}_t[\frac{\bar{\alpha}_t}{1 - \bar{\alpha}_t}]
\mathbb{E}_t[\bar{\alpha}_{t-1}\sqrt{\alpha_t}]$ under independent forward and reverse dispersion
noises. -/
noncomputable def multiStateBarNu (β : ℕ → ℝ) (T : ℕ) : ℝ :=
  uniformTimeExpectation T (fun t ↦ 1 / (1 - alphaBar β t)) *
      uniformTimeExpectation T (fun t ↦ alphaBar β (t - 1) * Real.sqrt (alphaStep β t)) -
    uniformTimeExpectation T (fun t ↦ alphaBar β t / (1 - alphaBar β t)) *
      uniformTimeExpectation T (fun t ↦ alphaBar β (t - 1) * Real.sqrt (alphaStep β t))

lemma multiStateBarNu_def (β : ℕ → ℝ) (T : ℕ) :
    multiStateBarNu β T =
      uniformTimeExpectation T (fun t ↦ 1 / (1 - alphaBar β t)) *
          uniformTimeExpectation T (fun t ↦ alphaBar β (t - 1) * Real.sqrt (alphaStep β t)) -
        uniformTimeExpectation T (fun t ↦ alphaBar β t / (1 - alphaBar β t)) *
          uniformTimeExpectation T
            (fun t ↦ alphaBar β (t - 1) * Real.sqrt (alphaStep β t)) := rfl

/-- When $\bar{\alpha}_t \ne 1$ for $1 \le t \le T$ ($T \ne 0$), the coefficient $\bar{\nu}$
simplifies identically to $\mathbb{E}_t[\bar{\alpha}_{t-1}\sqrt{\alpha_t}]$. -/
theorem multiStateBarNu_eq {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hBar : ∀ s ∈ Finset.range T, alphaBar β (s + 1) ≠ 1) :
    multiStateBarNu β T =
      uniformTimeExpectation T (fun t ↦ alphaBar β (t - 1) * Real.sqrt (alphaStep β t)) := by
  rw [multiStateBarNu, ← sub_mul, uniformTimeExpectation_inv_sub_alphaBar_div hT hBar, one_mul]

/-- Decomposition $\mathbb{E}_t[\bar{\alpha}_{t-1}\sqrt{\alpha_t}] +
\mathbb{E}_t[\sqrt{\alpha_t}(1 - \bar{\alpha}_{t-1})] = \mathbb{E}_t[\sqrt{\alpha_t}]$. -/
lemma uniformTimeExpectation_split_alphaBar_sqrt (β : ℕ → ℝ) (T : ℕ) :
    uniformTimeExpectation T (fun t ↦ alphaBar β (t - 1) * Real.sqrt (alphaStep β t)) +
      uniformTimeExpectation T
        (fun t ↦ Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1))) =
    uniformTimeExpectation T (fun t ↦ Real.sqrt (alphaStep β t)) := by
  rw [← uniformTimeExpectation_add]
  congr 1
  ext t
  ring

/-- When $\bar{\alpha}_t \ne 1$ for $1 \le t \le T$ ($T \ne 0$), the sum $\nu + \gamma$ simplifies
identically to $\mathbb{E}_t[\sqrt{\alpha_t}]$. -/
theorem multiStateNu_add_multiStateGamma {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hBar : ∀ s ∈ Finset.range T, alphaBar β (s + 1) ≠ 1) :
    multiStateNu β T + multiStateGamma β T =
      uniformTimeExpectation T (fun t ↦ Real.sqrt (alphaStep β t)) := by
  have hSplit := uniformTimeExpectation_split_alphaBar_sqrt β T
  calc
    multiStateNu β T + multiStateGamma β T
      = uniformTimeExpectation T (fun t ↦ 1 / (1 - alphaBar β t)) *
          (uniformTimeExpectation T (fun t ↦ alphaBar β (t - 1) * Real.sqrt (alphaStep β t)) +
            uniformTimeExpectation T
              (fun t ↦ Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)))) -
        uniformTimeExpectation T (fun t ↦ alphaBar β t / (1 - alphaBar β t)) *
          uniformTimeExpectation T (fun t ↦ Real.sqrt (alphaStep β t)) := by
        rw [multiStateNu, multiStateGamma]
        ring
    _ = (uniformTimeExpectation T (fun t ↦ 1 / (1 - alphaBar β t)) -
          uniformTimeExpectation T (fun t ↦ alphaBar β t / (1 - alphaBar β t))) *
        uniformTimeExpectation T (fun t ↦ Real.sqrt (alphaStep β t)) := by
        rw [hSplit, sub_mul]
    _ = uniformTimeExpectation T (fun t ↦ Real.sqrt (alphaStep β t)) := by
        rw [uniformTimeExpectation_inv_sub_alphaBar_div hT hBar, one_mul]

/-- For a two-state diffusion model ($T = 1$) with $\beta_1 \ne 0$, the multi-state coefficient
$\nu$ reduces to $\sqrt{1 - \beta_1}$, matching the two-state closed-form weight factor. -/
@[simp]
theorem multiStateNu_one (β : ℕ → ℝ) (hβ : β 1 ≠ 0) :
    multiStateNu β 1 = Real.sqrt (1 - β 1) := by
  simp only [multiStateNu, uniformTimeExpectation_one, Nat.sub_self, alphaBar_zero,
    alphaBar_succ, alphaStep_def, one_mul, sub_sub_cancel]
  calc
    1 / β 1 * Real.sqrt (1 - β 1) - (1 - β 1) / β 1 * Real.sqrt (1 - β 1)
      = ((1 - (1 - β 1)) / β 1) * Real.sqrt (1 - β 1) := by ring
    _ = (β 1 / β 1) * Real.sqrt (1 - β 1) := by ring
    _ = Real.sqrt (1 - β 1) := by rw [div_self hβ, one_mul]

/-- For a two-state diffusion model ($T = 1$), the multi-state isotropic coefficient $\gamma$
vanishes identically: $\gamma = 0$. -/
@[simp]
theorem multiStateGamma_one (β : ℕ → ℝ) :
    multiStateGamma β 1 = 0 := by
  simp [multiStateGamma]

/-- For a two-state diffusion model ($T = 1$) with $\beta_1 \ne 0$, the coefficient $\bar{\nu}$
reduces to $\sqrt{1 - \beta_1}$. -/
@[simp]
theorem multiStateBarNu_one (β : ℕ → ℝ) (hβ : β 1 ≠ 0) :
    multiStateBarNu β 1 = Real.sqrt (1 - β 1) := by
  have h1 := multiStateNu_one β hβ
  simpa [multiStateBarNu, multiStateNu] using h1

end ScheduleCoefficients

/-! ### Augmented Model, Woodbury Identities, and Normal Equations -/

section MultiStateCovariance

variable {d k : ℕ}

/-- Augmented $d \times (d + 1)$ parameter matrix
$\boldsymbol{\theta} = [\mathbf{W}, \mathbf{b}] \in \mathbb{R}^{d \times (d + 1)}$ acting on the
augmented state-time vector $\begin{bmatrix} \mathbf{x}_t \\ t \end{bmatrix} \in \mathbb{R}^{d + 1}$
as $\mathbf{W}\mathbf{x}_t + t \mathbf{b}$. -/
def augmentedWeights (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d ⊕ Unit) ℝ :=
  fun i ↦ Sum.elim (W i) (fun _ ↦ b.ofLp i)

/-- Action of an augmented parameter matrix $\boldsymbol{\theta} = [\mathbf{W}, \mathbf{b}]$ on
$\begin{bmatrix} \mathbf{x}_t \\ t \end{bmatrix}$:
$\mu_{\boldsymbol{\theta}}(\mathbf{x}_t, t) = \mathbf{W}\mathbf{x}_t + t \mathbf{b}$. -/
def augmentedLinearModel (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    (xt : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  matVecMul W xt + t • b

lemma augmentedLinearModel_def (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    (xt : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    augmentedLinearModel W b xt t = matVecMul W xt + t • b := rfl

/-- Explicit matrix-vector equivalence showing `augmentedLinearModel W b xt t` equals
`augmentedWeights W b *ᵥ [xt; t]`. -/
lemma toLp_augmentedWeights_mulVec (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (xt : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    toLp 2 (augmentedWeights W b *ᵥ Sum.elim xt.ofLp (fun _ : Unit ↦ t)) =
      augmentedLinearModel W b xt t := by
  ext i
  simp [augmentedWeights, augmentedLinearModel, mulVec, dotProduct, Fintype.sum_sum_type,
    add_comm, mul_comm]

@[simp]
lemma augmentedLinearModel_zero_right (W : Matrix (Fin d) (Fin d) ℝ)
    (xt : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    augmentedLinearModel W 0 xt t = matVecMul W xt := by
  simp [augmentedLinearModel]

/-- The $(T + 1)$-state closed-form parameter matrix
$\boldsymbol{\theta}^* = [\nu \mathbf{A}\mathbf{A}^T + \gamma \mathbf{I}_d, \mathbf{0}]$ derived
in Appendix A.5. -/
noncomputable def multiStateClosedFormWeights (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (T : ℕ) : Matrix (Fin d) (Fin d ⊕ Unit) ℝ :=
  augmentedWeights
    (multiStateNu β T • (A * Aᵀ) +
      multiStateGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ))
    0

lemma multiStateClosedFormWeights_def (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (T : ℕ) :
    multiStateClosedFormWeights A β T =
      augmentedWeights
        (multiStateNu β T • (A * Aᵀ) +
          multiStateGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ))
        0 := rfl

/-- Action of the Appendix A.5 closed-form augmented matrix `multiStateClosedFormWeights A β T`
on the augmented vector $[\mathbf{x}_t; t]$. -/
lemma multiStateClosedFormWeights_action (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (T : ℕ) (xt : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    toLp 2 (multiStateClosedFormWeights A β T *ᵥ Sum.elim xt.ofLp (fun _ : Unit ↦ t)) =
      augmentedLinearModel
        (multiStateNu β T • (A * Aᵀ) +
          multiStateGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ))
        0 xt t :=
  toLp_augmentedWeights_mulVec _ 0 xt t

/-- The $(T + 1)$-state closed-form parameter matrix
$\boldsymbol{\theta}^* = [\bar{\nu} \mathbf{A}\mathbf{A}^T, \mathbf{0}]$ under independent forward
and reverse dispersion noises (Corollary 10 / Appendix A.6). -/
noncomputable def multiStateIndepClosedFormWeights (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (T : ℕ) : Matrix (Fin d) (Fin d ⊕ Unit) ℝ :=
  augmentedWeights (multiStateBarNu β T • (A * Aᵀ)) 0

lemma multiStateIndepClosedFormWeights_def (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (T : ℕ) :
    multiStateIndepClosedFormWeights A β T =
      augmentedWeights (multiStateBarNu β T • (A * Aᵀ)) 0 := rfl

/-- Action of the Corollary 10 closed-form augmented matrix
`multiStateIndepClosedFormWeights A β T` on the augmented vector $[\mathbf{x}_t; t]$. -/
lemma multiStateIndepClosedFormWeights_action (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (T : ℕ) (xt : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    toLp 2 (multiStateIndepClosedFormWeights A β T *ᵥ Sum.elim xt.ofLp (fun _ : Unit ↦ t)) =
      augmentedLinearModel (multiStateBarNu β T • (A * Aᵀ)) 0 xt t :=
  toLp_augmentedWeights_mulVec _ 0 xt t

/-- At $T = 1$ with $\beta_1 \ne 0$, the spatial block of `multiStateClosedFormWeights` reduces to
`optimalTwoStateWeights A (β 1) = √(1 - β 1) • (A * Aᵀ)`. -/
theorem multiStateClosedFormWeights_one_eq (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (hβ : β 1 ≠ 0) :
    multiStateClosedFormWeights A β 1 =
      augmentedWeights (optimalTwoStateWeights A (β 1)) 0 := by
  simp [multiStateClosedFormWeights, optimalTwoStateWeights_def, hβ]

/-- At $T = 1$ with $\beta_1 \ne 0$, the independent-noise closed-form matrix
`multiStateIndepClosedFormWeights A β 1` reduces to
`augmentedWeights (optimalTwoStateWeights A (β 1)) 0`. -/
theorem multiStateIndepClosedFormWeights_one_eq (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (hβ : β 1 ≠ 0) :
    multiStateIndepClosedFormWeights A β 1 =
      augmentedWeights (optimalTwoStateWeights A (β 1)) 0 := by
  simp [multiStateIndepClosedFormWeights, optimalTwoStateWeights_def, hβ]

/-- Expected step-$t$ Woodbury inverse matrix
$\mathbb{E}_t[(\bar{\alpha}_t \mathbf{A}\mathbf{A}^T + (1 - \bar{\alpha}_t)\mathbf{I}_d)^{-1}] =
\mathbb{E}_t[\frac{1}{1 - \bar{\alpha}_t}]\mathbf{I}_d -
\mathbb{E}_t[\frac{\bar{\alpha}_t}{1 - \bar{\alpha}_t}]\mathbf{A}\mathbf{A}^T$ from Appendix A.5
(Equation `eq:thm-gen-T-states-2` to line 2256). -/
noncomputable def multiStateExpectedStepCovInv (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (T : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  uniformTimeExpectation T (fun t ↦ 1 / (1 - alphaBar β t)) •
      (1 : Matrix (Fin d) (Fin d) ℝ) -
    uniformTimeExpectation T (fun t ↦ alphaBar β t / (1 - alphaBar β t)) • (A * Aᵀ)

/-- Expected cross-covariance matrix
$\mathbb{E}_{\overrightarrow{\mathbf{x}_0}, \boldsymbol{\epsilon}, t}
[\tilde{\mu}_t(\overrightarrow{\mathbf{x}_t}, \overrightarrow{\mathbf{x}_0})
\overrightarrow{\mathbf{x}_t}^T] =
\mathbb{E}_t[\bar{\alpha}_{t-1}\sqrt{\alpha_t}]\mathbf{A}\mathbf{A}^T +
\mathbb{E}_t[\sqrt{\alpha_t}(1 - \bar{\alpha}_{t-1})]\mathbf{I}_d$ when forward and reverse states
share the same dispersion noise $\boldsymbol{\epsilon}$ (Appendix A.5, line 2264). -/
noncomputable def multiStateSharedCrossCov (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (T : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  uniformTimeExpectation T (fun t ↦ alphaBar β (t - 1) * Real.sqrt (alphaStep β t)) •
      (A * Aᵀ) +
    uniformTimeExpectation T
      (fun t ↦ Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1))) •
      (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Expected cross-covariance matrix
$\mathbb{E}_{\overrightarrow{\mathbf{x}_0}, \overrightarrow{\boldsymbol{\epsilon}},
\overleftarrow{\boldsymbol{\epsilon}}, t}
[\tilde{\mu}_t(\overrightarrow{\mathbf{x}_t}, \overrightarrow{\mathbf{x}_0})
\overleftarrow{\mathbf{x}_t}^T] =
\mathbb{E}_t[\bar{\alpha}_{t-1}\sqrt{\alpha_t}]\mathbf{A}\mathbf{A}^T$ when forward and reverse
dispersion noises $\overrightarrow{\boldsymbol{\epsilon}}$ and
$\overleftarrow{\boldsymbol{\epsilon}}$ are independent (Appendix A.6, line 2707). -/
noncomputable def multiStateIndepCrossCov (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (T : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  uniformTimeExpectation T (fun t ↦ alphaBar β (t - 1) * Real.sqrt (alphaStep β t)) •
    (A * Aᵀ)

/-- Exact Appendix A.5 matrix identity (`subsec:prf-thm-gen-d-dim-t-state`, lines 2245–2568):
under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, multiplying `multiStateExpectedStepCovInv A β T`
by `multiStateSharedCrossCov A β T` yields
$\nu \mathbf{A}\mathbf{A}^T + \gamma \mathbf{I}_d$. -/
theorem multiState_woodbury_product_eq {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) (β : ℕ → ℝ) (T : ℕ) :
    multiStateExpectedStepCovInv A β T * multiStateSharedCrossCov A β T =
      multiStateNu β T • (A * Aᵀ) +
        multiStateGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hP : (A * Aᵀ) * (A * Aᵀ) = A * Aᵀ := hA.mul_transpose_mul_self
  have hSum := uniformTimeExpectation_split_alphaBar_sqrt β T
  rw [multiStateExpectedStepCovInv, multiStateSharedCrossCov, multiStateNu, multiStateGamma]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hP]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← hSum]
  ring

/-- Exact Appendix A.6 matrix identity (`subsec:prf-cor-gen-d-dim-t-state`, lines 2689–2750):
under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, multiplying `multiStateExpectedStepCovInv A β T`
by `multiStateIndepCrossCov A β T` yields $\bar{\nu} \mathbf{A}\mathbf{A}^T$. -/
theorem multiStateIndep_woodbury_product_eq {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) (β : ℕ → ℝ) (T : ℕ) :
    multiStateExpectedStepCovInv A β T * multiStateIndepCrossCov A β T =
      multiStateBarNu β T • (A * Aᵀ) := by
  have hP : (A * Aᵀ) * (A * Aᵀ) = A * Aᵀ := hA.mul_transpose_mul_self
  rw [multiStateExpectedStepCovInv, multiStateIndepCrossCov, multiStateBarNu]
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, hP]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The uncommuted expected state covariance matrix
$\Sigma_T := \mathbb{E}_{t, \mathbf{z}_0, \boldsymbol{\epsilon}}
[\mathbf{x}_t \mathbf{x}_t^T] =
\mathbb{E}_t[\bar{\alpha}_t]\mathbf{A}\mathbf{A}^T +
(1 - \mathbb{E}_t[\bar{\alpha}_t])\mathbf{I}_d$. -/
noncomputable def multiStateExpectedCov (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (T : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  uniformTimeExpectation T (fun t ↦ alphaBar β t) • (A * Aᵀ) +
    (1 - uniformTimeExpectation T (fun t ↦ alphaBar β t)) •
      (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, the uncommuted expected covariance matrix
`multiStateExpectedCov A β T` fixes $\mathbf{A}\mathbf{A}^T$, so on $\mathrm{range}(\mathbf{A})$
the commuted and uncommuted inverses coincide identically and Corollary 10 holds unconditionally:
$(\mathbb{E}_t[\bar{\alpha}_t \mathbf{A}\mathbf{A}^T + (1 - \bar{\alpha}_t)\mathbf{I}_d])^{-1}
(\bar{\nu}\mathbf{A}\mathbf{A}^T) = \bar{\nu}\mathbf{A}\mathbf{A}^T$. -/
theorem multiStateIndep_exact_normal_equation {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) (β : ℕ → ℝ) (T : ℕ) :
    (multiStateBarNu β T • (A * Aᵀ)) * multiStateExpectedCov A β T =
      multiStateBarNu β T • (A * Aᵀ) := by
  have hP : (A * Aᵀ) * (A * Aᵀ) = A * Aᵀ := hA.mul_transpose_mul_self
  rw [multiStateExpectedCov, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hP]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact orthogonal-complement coefficient
$\gamma_{\mathrm{exact}} := (\mathbb{E}_t[1 - \bar{\alpha}_t])^{-1}
\mathbb{E}_t[\sqrt{\alpha_t}(1 - \bar{\alpha}_{t-1})]$ of the uncommuted $(T + 1)$-state MMSE
normal equation when forward and reverse states share the same noise $\boldsymbol{\epsilon}$. -/
noncomputable def multiStateExactGamma (β : ℕ → ℝ) (T : ℕ) : ℝ :=
  (uniformTimeExpectation T (fun t ↦ 1 - alphaBar β t))⁻¹ *
    uniformTimeExpectation T
      (fun t ↦ Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)))

lemma multiStateExactGamma_def (β : ℕ → ℝ) (T : ℕ) :
    multiStateExactGamma β T =
      (uniformTimeExpectation T (fun t ↦ 1 - alphaBar β t))⁻¹ *
        uniformTimeExpectation T
          (fun t ↦ Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1))) := rfl

/-- Exact subspace coefficient
$\nu_{\mathrm{exact}} := \mathbb{E}_t[\sqrt{\alpha_t}] - \gamma_{\mathrm{exact}}$ of the
uncommuted $(T + 1)$-state MMSE normal equation when forward and reverse states share the same
noise $\boldsymbol{\epsilon}$. -/
noncomputable def multiStateExactNu (β : ℕ → ℝ) (T : ℕ) : ℝ :=
  uniformTimeExpectation T (fun t ↦ Real.sqrt (alphaStep β t)) -
    multiStateExactGamma β T

lemma multiStateExactNu_def (β : ℕ → ℝ) (T : ℕ) :
    multiStateExactNu β T =
      uniformTimeExpectation T (fun t ↦ Real.sqrt (alphaStep β t)) -
        multiStateExactGamma β T := rfl

/-- The uncommuted exact MMSE matrix
$\mathbf{W}_{\mathrm{exact}}^* := \nu_{\mathrm{exact}}\mathbf{A}\mathbf{A}^T +
\gamma_{\mathrm{exact}}\mathbf{I}_d$ satisfies the exact normal equation
$\mathbf{W}_{\mathrm{exact}}^* \Sigma_T = \mathrm{multiStateSharedCrossCov}\ \mathbf{A}\ \beta\ T$
under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$ and
$\mathbb{E}_t[1 - \bar{\alpha}_t] \ne 0$ ($T \ne 0$). -/
theorem multiStateExactOptimal_mul_expectedCov {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hDenom : uniformTimeExpectation T (fun t ↦ 1 - alphaBar β t) ≠ 0) :
    (multiStateExactNu β T • (A * Aᵀ) +
        multiStateExactGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ)) *
      multiStateExpectedCov A β T =
    multiStateSharedCrossCov A β T := by
  have hP : (A * Aᵀ) * (A * Aᵀ) = A * Aᵀ := hA.mul_transpose_mul_self
  have h1Sub : uniformTimeExpectation T (fun t ↦ 1 - alphaBar β t) =
      1 - uniformTimeExpectation T (fun t ↦ alphaBar β t) := by
    rw [uniformTimeExpectation_sub, uniformTimeExpectation_const hT]
  have hSum := uniformTimeExpectation_split_alphaBar_sqrt β T
  have hCoeff2 :
      multiStateExactGamma β T *
        (1 - uniformTimeExpectation T (fun t ↦ alphaBar β t)) =
      uniformTimeExpectation T
        (fun t ↦ Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1))) := by
    rw [multiStateExactGamma, h1Sub, mul_right_comm,
      inv_mul_cancel₀ (h1Sub ▸ hDenom), one_mul]
  have hCoeff1 :
      multiStateExactNu β T * uniformTimeExpectation T (fun t ↦ alphaBar β t) +
        multiStateExactNu β T *
          (1 - uniformTimeExpectation T (fun t ↦ alphaBar β t)) +
        multiStateExactGamma β T *
          uniformTimeExpectation T (fun t ↦ alphaBar β t) =
      uniformTimeExpectation T
        (fun t ↦ alphaBar β (t - 1) * Real.sqrt (alphaStep β t)) := by
    have hNu : multiStateExactNu β T =
        uniformTimeExpectation T (fun t ↦ Real.sqrt (alphaStep β t)) -
          multiStateExactGamma β T := rfl
    linarith [hNu, hCoeff2, hSum]
  calc
    (multiStateExactNu β T • (A * Aᵀ) +
        multiStateExactGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ)) *
      multiStateExpectedCov A β T
      = (multiStateExactNu β T * uniformTimeExpectation T (fun t ↦ alphaBar β t) +
          multiStateExactNu β T *
            (1 - uniformTimeExpectation T (fun t ↦ alphaBar β t)) +
          multiStateExactGamma β T *
            uniformTimeExpectation T (fun t ↦ alphaBar β t)) • (A * Aᵀ) +
        (multiStateExactGamma β T *
          (1 - uniformTimeExpectation T (fun t ↦ alphaBar β t))) •
          (1 : Matrix (Fin d) (Fin d) ℝ) := by
        rw [multiStateExpectedCov]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, hP]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
    _ = multiStateSharedCrossCov A β T := by
        rw [multiStateSharedCrossCov, hCoeff1, hCoeff2]

/-- Whenever $k = d$ (so $\mathbf{A}\mathbf{A}^T = \mathbf{I}_d$) or
$\mathbb{E}_t[(1 - \bar{\alpha}_t)^{-1}] = (\mathbb{E}_t[1 - \bar{\alpha}_t])^{-1}$ (in particular
for $T = 1$ or any constant cumulative schedule $\bar{\alpha}_t$), the Appendix A.5 closed-form
matrix $\nu \mathbf{A}\mathbf{A}^T + \gamma \mathbf{I}_d$ coincides with the uncommuted MMSE
solution $\nu_{\mathrm{exact}} \mathbf{A}\mathbf{A}^T + \gamma_{\mathrm{exact}} \mathbf{I}_d$. -/
theorem multiStateClosedForm_eq_exactOptimal {A : Matrix (Fin d) (Fin k) ℝ}
    {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hBar : ∀ s ∈ Finset.range T, alphaBar β (s + 1) ≠ 1)
    (hCond : A * Aᵀ = 1 ∨
      uniformTimeExpectation T (fun t ↦ 1 / (1 - alphaBar β t)) =
        (uniformTimeExpectation T (fun t ↦ 1 - alphaBar β t))⁻¹) :
    multiStateNu β T • (A * Aᵀ) +
        multiStateGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ) =
      multiStateExactNu β T • (A * Aᵀ) +
        multiStateExactGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rcases hCond with hFull | hEqInv
  · rw [hFull, ← add_smul, ← add_smul, multiStateNu_add_multiStateGamma hT hBar,
      multiStateExactNu, sub_add_cancel]
  · have hGamma : multiStateGamma β T = multiStateExactGamma β T := by
      rw [multiStateGamma, multiStateExactGamma, hEqInv]
    have hNu : multiStateNu β T = multiStateExactNu β T := by
      have hSum := multiStateNu_add_multiStateGamma hT hBar
      rw [multiStateExactNu, ← hGamma]
      linarith
    rw [hNu, hGamma]

end MultiStateCovariance

/-! ### Shared Multi-State Gaussian Integration and Quadratic Uniqueness Helpers -/

section MultiStateHelpers

variable {d k : ℕ}

/-- Expected squared Euclidean norm of a three-block independent Gaussian affine form:
$\mathbb{E}_{\mathbf{z}_1, (\mathbf{z}_2, \mathbf{z}_3)}
[\|\mathbf{M}_1 \mathbf{z}_1 + \mathbf{M}_2 \mathbf{z}_2 + \mathbf{M}_3 \mathbf{z}_3 +
\mathbf{c}\|^2] =
\mathrm{Tr}(\mathbf{M}_1 \mathbf{M}_1^T) + \mathrm{Tr}(\mathbf{M}_2 \mathbf{M}_2^T) +
\mathrm{Tr}(\mathbf{M}_3 \mathbf{M}_3^T) + \|\mathbf{c}\|^2$. -/
theorem integral_norm_sq_matVecMul_triple_stdGaussian_prod {n₁ n₂ n₃ : ℕ}
    (M₁ : Matrix (Fin d) (Fin n₁) ℝ) (M₂ : Matrix (Fin d) (Fin n₂) ℝ)
    (M₃ : Matrix (Fin d) (Fin n₃) ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    ∫ p : EuclideanSpace ℝ (Fin n₁) ×
        (EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₃)),
      ‖matVecMul M₁ p.1 + matVecMul M₂ p.2.1 + matVecMul M₃ p.2.2 + c‖ ^ 2
        ∂((stdGaussian (EuclideanSpace ℝ (Fin n₁))).prod
          ((stdGaussian (EuclideanSpace ℝ (Fin n₂))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin n₃))))) =
      (M₁ * M₁ᵀ).trace + (M₂ * M₂ᵀ).trace + (M₃ * M₃ᵀ).trace + ‖c‖ ^ 2 := by
  set μ₁ := stdGaussian (EuclideanSpace ℝ (Fin n₁))
  set μ₂ := stdGaussian (EuclideanSpace ℝ (Fin n₂))
  set μ₃ := stdGaussian (EuclideanSpace ℝ (Fin n₃))
  have hL₂ : MemLp (fun z₂ : EuclideanSpace ℝ (Fin n₂) ↦ matVecMul M₂ z₂) 2 μ₂ := by
    change MemLp (fun z₂ ↦ matCLM M₂ z₂) 2 μ₂
    exact (matCLM M₂).comp_memLp' IsGaussian.memLp_two_id
  have hL₃ : MemLp (fun z₃ : EuclideanSpace ℝ (Fin n₃) ↦ matVecMul M₃ z₃) 2 μ₃ := by
    change MemLp (fun z₃ ↦ matCLM M₃ z₃) 2 μ₃
    exact (matCLM M₃).comp_memLp' IsGaussian.memLp_two_id
  have hP₂ : MemLp (fun q : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₃) ↦
      matVecMul M₂ q.1) 2 (μ₂.prod μ₃) := hL₂.comp_fst μ₃
  have hP₃ : MemLp (fun q : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₃) ↦
      matVecMul M₃ q.2) 2 (μ₂.prod μ₃) := hL₃.comp_snd μ₂
  have hL₁ : MemLp (fun z₁ : EuclideanSpace ℝ (Fin n₁) ↦ matVecMul M₁ z₁) 2 μ₁ := by
    change MemLp (fun z₁ ↦ matCLM M₁ z₁) 2 μ₁
    exact (matCLM M₁).comp_memLp' IsGaussian.memLp_two_id
  have hIntProd : Integrable (fun p : EuclideanSpace ℝ (Fin n₁) ×
      (EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₃)) ↦
      ‖matVecMul M₁ p.1 + (matVecMul M₂ p.2.1 + matVecMul M₃ p.2.2) + c‖ ^ 2)
      (μ₁.prod (μ₂.prod μ₃)) := by
    have hP₁ : MemLp (fun p : EuclideanSpace ℝ (Fin n₁) ×
        (EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₃)) ↦
        matVecMul M₁ p.1) 2 (μ₁.prod (μ₂.prod μ₃)) := hL₁.comp_fst (μ₂.prod μ₃)
    have hP₂₃ : MemLp (fun p : EuclideanSpace ℝ (Fin n₁) ×
        (EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₃)) ↦
        matVecMul M₂ p.2.1 + matVecMul M₃ p.2.2) 2 (μ₁.prod (μ₂.prod μ₃)) :=
      (hP₂.add hP₃).comp_snd μ₁
    have hAll : MemLp (fun p : EuclideanSpace ℝ (Fin n₁) ×
        (EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₃)) ↦
        matVecMul M₁ p.1 + (matVecMul M₂ p.2.1 + matVecMul M₃ p.2.2) + c)
        2 (μ₁.prod (μ₂.prod μ₃)) :=
      (hP₁.add hP₂₃).add (memLp_const c)
    exact (memLp_two_iff_integrable_sq_norm hAll.aestronglyMeasurable).mp hAll
  have hReorder :
      (fun p : EuclideanSpace ℝ (Fin n₁) ×
          (EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₃)) ↦
        ‖matVecMul M₁ p.1 + matVecMul M₂ p.2.1 + matVecMul M₃ p.2.2 + c‖ ^ 2) =
      (fun p ↦ ‖matVecMul M₁ p.1 + (matVecMul M₂ p.2.1 + matVecMul M₃ p.2.2) + c‖ ^ 2) := by
    ext p
    simp only [add_assoc]
  rw [hReorder, integral_prod _ hIntProd]
  have hInner : ∀ z₁ : EuclideanSpace ℝ (Fin n₁),
      ∫ q : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₃),
        ‖matVecMul M₁ z₁ + (matVecMul M₂ q.1 + matVecMul M₃ q.2) + c‖ ^ 2 ∂(μ₂.prod μ₃) =
      (M₂ * M₂ᵀ).trace + (M₃ * M₃ᵀ).trace + ‖matVecMul M₁ z₁ + c‖ ^ 2 := by
    intro z₁
    have hEq : (fun q : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₃) ↦
        ‖matVecMul M₁ z₁ + (matVecMul M₂ q.1 + matVecMul M₃ q.2) + c‖ ^ 2) =
      (fun q ↦ ‖matVecMul M₂ q.1 + matVecMul M₃ q.2 + (matVecMul M₁ z₁ + c)‖ ^ 2) := by
      ext q
      congr 1
      abel_nf
    rw [hEq, integral_norm_sq_matVecMul_add_stdGaussian_prod]
  simp_rw [hInner]
  have hIntConst : Integrable (fun _ : EuclideanSpace ℝ (Fin n₁) ↦
      (M₂ * M₂ᵀ).trace + (M₃ * M₃ᵀ).trace) μ₁ := integrable_const _
  have hIntSq₁ : Integrable (fun z₁ : EuclideanSpace ℝ (Fin n₁) ↦
      ‖matVecMul M₁ z₁ + c‖ ^ 2) μ₁ := by
    have hM₁c : MemLp (fun z₁ : EuclideanSpace ℝ (Fin n₁) ↦ matVecMul M₁ z₁ + c) 2 μ₁ :=
      hL₁.add (memLp_const c)
    exact (memLp_two_iff_integrable_sq_norm hM₁c.aestronglyMeasurable).mp hM₁c
  rw [integral_add hIntConst hIntSq₁, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hSq₁Val : ∫ z₁ : EuclideanSpace ℝ (Fin n₁), ‖matVecMul M₁ z₁ + c‖ ^ 2 ∂μ₁ =
      (M₁ * M₁ᵀ).trace + ‖c‖ ^ 2 := by
    have hProdVal := integral_norm_sq_matVecMul_add_stdGaussian_prod
      (n₁ := n₁) (n₂ := 0) M₁ (0 : Matrix (Fin d) (Fin 0) ℝ) c
    have hFstEq :
        (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin 0) ↦
          ‖matVecMul M₁ p.1 + matVecMul (0 : Matrix (Fin d) (Fin 0) ℝ) p.2 + c‖ ^ 2) =
        (fun p ↦ ‖matVecMul M₁ p.1 + c‖ ^ 2) := by
      ext p
      simp
    rw [hFstEq, integral_fun_fst (fun z₁ ↦ ‖matVecMul M₁ z₁ + c‖ ^ 2), probReal_univ,
      one_smul] at hProdVal
    simpa using hProdVal
  rw [hSq₁Val]
  ring

/-- Common uniqueness argument for quadratic $(T + 1)$-state matrix/bias excess loss sums:
if $\mathbb{E}_t[\bar{\alpha}_t \mathrm{Tr}(\Delta \mathbf{A} (\Delta \mathbf{A})^T) +
(1 - \bar{\alpha}_t)\mathrm{Tr}(\Delta \Delta^T) + t^2 \|\mathbf{b}\|^2] = 0$ with
$0 \le \alpha_t$ and $0 \le \bar{\alpha}_t < 1$, then $\Delta = 0$ and $\mathbf{b} = 0$. -/
theorem eq_zero_of_uniformTimeExpectation_trace_add_norm_eq_zero
    {A : Matrix (Fin d) (Fin k) ℝ} {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hα : ∀ s ∈ Finset.range T, 0 ≤ alphaStep β (s + 1))
    (hBar0 : ∀ s ∈ Finset.range T, 0 ≤ alphaBar β s)
    (hBar1 : ∀ s ∈ Finset.range T, alphaBar β (s + 1) < 1)
    {Δ : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)}
    (hZero : uniformTimeExpectation T (fun t ↦
        alphaBar β t * ((Δ * A) * (Δ * A)ᵀ).trace +
          (1 - alphaBar β t) * (Δ * Δᵀ).trace +
          (t : ℝ) ^ 2 * ‖b‖ ^ 2) = 0) :
    Δ = 0 ∧ b = 0 := by
  rw [uniformTimeExpectation] at hZero
  have hTR : (T : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hT)
  have hSumZero :
      ∑ s ∈ Finset.range T,
        (alphaBar β (s + 1) * ((Δ * A) * (Δ * A)ᵀ).trace +
          (1 - alphaBar β (s + 1)) * (Δ * Δᵀ).trace +
          ((s + 1 : ℕ) : ℝ) ^ 2 * ‖b‖ ^ 2) = 0 :=
    (mul_eq_zero.mp hZero).resolve_left hTR
  have hNonneg : ∀ s ∈ Finset.range T,
      0 ≤ alphaBar β (s + 1) * ((Δ * A) * (Δ * A)ᵀ).trace +
        (1 - alphaBar β (s + 1)) * (Δ * Δᵀ).trace +
        ((s + 1 : ℕ) : ℝ) ^ 2 * ‖b‖ ^ 2 := by
    intro s hs
    have hBarSuccNonneg : 0 ≤ alphaBar β (s + 1) := by
      rw [alphaBar_succ]
      exact mul_nonneg (hBar0 s hs) (hα s hs)
    have h1Sub : 0 ≤ 1 - alphaBar β (s + 1) := sub_nonneg.mpr (hBar1 s hs).le
    have hTr1 : 0 ≤ ((Δ * A) * (Δ * A)ᵀ).trace := trace_mul_transpose_nonneg _
    have hTr2 : 0 ≤ (Δ * Δᵀ).trace := trace_mul_transpose_nonneg _
    positivity
  have h0_mem : 0 ∈ Finset.range T := Finset.mem_range.mpr (Nat.pos_of_ne_zero hT)
  have hTerm0 := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hSumZero 0 h0_mem
  have hBar1Nonneg : 0 ≤ alphaBar β 1 := by
    rw [alphaBar_succ]
    exact mul_nonneg (hBar0 0 h0_mem) (hα 0 h0_mem)
  have h1SubPos : 0 < 1 - alphaBar β 1 := sub_pos.mpr (hBar1 0 h0_mem)
  have hP1 : 0 ≤ alphaBar β 1 * ((Δ * A) * (Δ * A)ᵀ).trace :=
    mul_nonneg hBar1Nonneg (trace_mul_transpose_nonneg _)
  have hP2 : 0 ≤ (1 - alphaBar β 1) * (Δ * Δᵀ).trace :=
    mul_nonneg h1SubPos.le (trace_mul_transpose_nonneg _)
  have hP3 : 0 ≤ ((0 + 1 : ℕ) : ℝ) ^ 2 * ‖b‖ ^ 2 := by positivity
  have hP2Zero : (1 - alphaBar β 1) * (Δ * Δᵀ).trace = 0 := by linarith
  have hP3Zero : ((0 + 1 : ℕ) : ℝ) ^ 2 * ‖b‖ ^ 2 = 0 := by linarith
  have hΔZero : Δ = 0 :=
    (trace_mul_transpose_eq_zero_iff Δ).mp
      ((mul_eq_zero.mp hP2Zero).resolve_left h1SubPos.ne')
  have hbZero : b = 0 := by
    simpa using hP3Zero
  exact ⟨hΔZero, hbZero⟩

end MultiStateHelpers

end Papers.arxiv_2302_01217

end
