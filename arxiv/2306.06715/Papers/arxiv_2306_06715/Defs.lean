module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Costantini, Giovanni Neglia,
   Thrasyvoulos Spyropoulos, "FedDec: Peer-to-peer Aided Federated Learning", arXiv:2306.06715
   (v1), https://arxiv.org/abs/2306.06715v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2306_06715.UsefulBounds

/-!
# System Model, FedDec Algorithm, and Standing Assumptions

Defines the federated learning objective, FedDec algorithm iterates,
heterogeneity and variance constants, mixing-matrix second-moment Gram matrix, and the stochastic
setup from
`versions/arxiv/3_model_and_algorithm.tex` and `versions/arxiv/4_analysis.tex` of
`arXiv:2306.06715v1`, together with basic measurability and $L^2$ integrability lemmas.

## Main declarations

- **Objective & algorithm constants**:
  - `Papers.arxiv_2306_06715.fedDecGlobalCost`:
    $f(\mathbf{z}) = \frac{1}{n}\sum_i F_i(\mathbf{z})$.
  - `Papers.arxiv_2306_06715.fedDecHeterogeneity`:
    $\Gamma = \frac{1}{n}\sum_i (F_i(\mathbf{z}^*) - F_i(\mathbf{z}_i^*))$.
  - `Papers.arxiv_2306_06715.fedDecAvgSigmaSq`:
    $\overline{\sigma}^2 = \frac{1}{n}\sum_i \sigma_i^2$.
  - `Papers.arxiv_2306_06715.fedDecStepsize`, `Papers.arxiv_2306_06715.fedDecGamma`,
    `Papers.arxiv_2306_06715.fedDecAlpha`, `Papers.arxiv_2306_06715.fedDecB`,
    `Papers.arxiv_2306_06715.miniBatchGradEst`.
  - `Papers.arxiv_2306_06715.expectedMixGram`: $\mathbb{E}_W[W W^T]$, with symmetry and
    doubly-stochastic preservation (`expectedMixGram_isSymm`,
    `expectedMixGram_mem_doublyStochastic`).
- **FedDec iterates**:
  - `Papers.arxiv_2306_06715.fedDecXHalf`, `Papers.arxiv_2306_06715.fedDecMix`,
    `Papers.arxiv_2306_06715.fedDecBroadcast`, `Papers.arxiv_2306_06715.fedDecZ`,
    `Papers.arxiv_2306_06715.fedDecX`, `Papers.arxiv_2306_06715.fedDecXHalfAt`,
    `Papers.arxiv_2306_06715.fedDecAvg`, `Papers.arxiv_2306_06715.fedDecAvg_fedDecMix`,
    `Papers.arxiv_2306_06715.fedDecZ_eq_fedDecAvg`.
- **Randomness indexing & regularity**:
  - `Papers.arxiv_2306_06715.FedDecRandIdx`, `Papers.arxiv_2306_06715.FedDecRandCodomain`,
    `Papers.arxiv_2306_06715.fedDecRandFamily`.
  - `Papers.arxiv_2306_06715.fedDecZ_memLp`, `Papers.arxiv_2306_06715.fedDecX_memLp`.

## Source correspondence

- `versions/arxiv/3_model_and_algorithm.tex`.
- `versions/arxiv/4_analysis.tex`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2306_06715

open scoped RealInnerProductSpace Matrix BigOperators
open Finset MeasureTheory ProbabilityTheory

/-! ### System Model Objectives and Constants -/

section ObjectiveConstants

variable {d n : ℕ}

/-- Global federated cost $f(\mathbf{z}) = \frac{1}{n} \sum_{i=1}^n F_i(\mathbf{z})$. -/
noncomputable def fedDecGlobalCost (F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, F i z

theorem fedDecGlobalCost_def (F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    fedDecGlobalCost F z = (n : ℝ)⁻¹ * ∑ i : Fin n, F i z := by rfl

@[simp, grind =]
theorem fedDecGlobalCost_apply (F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    fedDecGlobalCost F z = (n : ℝ)⁻¹ * ∑ i : Fin n, F i z := by rfl

/-- Mini-batch stochastic gradient estimator (`3_model_and_algorithm.tex:61-63`):
$\nabla F_i(\mathbf{z}_i, \xi_i) = \frac{1}{m} \sum_{j=1}^m \nabla F_i(\mathbf{z}_i, \psi_i^j)$. -/
noncomputable def miniBatchGradEst (m : ℕ) {Ψ : Type*}
    (sampleGrad : Fin n → EuclideanSpace ℝ (Fin d) → Ψ → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (z : EuclideanSpace ℝ (Fin d)) (ξi : Fin m → Ψ) :
    EuclideanSpace ℝ (Fin d) :=
  (m : ℝ)⁻¹ • ∑ j : Fin m, sampleGrad i z (ξi j)

theorem miniBatchGradEst_def (m : ℕ) {Ψ : Type*}
    (sampleGrad : Fin n → EuclideanSpace ℝ (Fin d) → Ψ → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (z : EuclideanSpace ℝ (Fin d)) (ξi : Fin m → Ψ) :
    miniBatchGradEst m sampleGrad i z ξi =
      (m : ℝ)⁻¹ • ∑ j : Fin m, sampleGrad i z (ξi j) := by rfl

@[simp, grind =]
theorem miniBatchGradEst_apply (m : ℕ) {Ψ : Type*}
    (sampleGrad : Fin n → EuclideanSpace ℝ (Fin d) → Ψ → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (z : EuclideanSpace ℝ (Fin d)) (ξi : Fin m → Ψ) :
    miniBatchGradEst m sampleGrad i z ξi =
      (m : ℝ)⁻¹ • ∑ j : Fin m, sampleGrad i z (ξi j) := by rfl

/-- Heterogeneity constant $\Gamma = \frac{1}{n} \sum_{i=1}^n (F_i(\mathbf{z}^*) -
F_i(\mathbf{z}_i^*))$. -/
noncomputable def fedDecHeterogeneity (F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (zStar : EuclideanSpace ℝ (Fin d)) (zLocalStar : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (F i zStar - F i (zLocalStar i))

theorem fedDecHeterogeneity_def (F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (zStar : EuclideanSpace ℝ (Fin d)) (zLocalStar : Fin n → EuclideanSpace ℝ (Fin d)) :
    fedDecHeterogeneity F zStar zLocalStar =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (F i zStar - F i (zLocalStar i)) := by rfl

@[simp, grind =]
theorem fedDecHeterogeneity_apply (F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (zStar : EuclideanSpace ℝ (Fin d)) (zLocalStar : Fin n → EuclideanSpace ℝ (Fin d)) :
    fedDecHeterogeneity F zStar zLocalStar =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (F i zStar - F i (zLocalStar i)) := by rfl

/-- Heterogeneity $\Gamma \ge 0$ when each `zLocalStar i` globally minimizes `F i`. -/
theorem fedDecHeterogeneity_nonneg {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {zStar : EuclideanSpace ℝ (Fin d)} {zLocalStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ i, IsMinOn (F i) Set.univ (zLocalStar i)) :
    0 ≤ fedDecHeterogeneity F zStar zLocalStar := by
  rw [fedDecHeterogeneity_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sum_nonneg fun i _ ↦ ?_)
  exact sub_nonneg.mpr (hmin i (Set.mem_univ zStar))

/-- Average variance $\overline{\sigma}^2 = \frac{1}{n} \sum_{i=1}^n \sigma_i^2$. -/
noncomputable def fedDecAvgSigmaSq (σ : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (σ i) ^ 2

theorem fedDecAvgSigmaSq_def (σ : Fin n → ℝ) :
    fedDecAvgSigmaSq σ = (n : ℝ)⁻¹ * ∑ i : Fin n, (σ i) ^ 2 := by rfl

@[simp, grind =]
theorem fedDecAvgSigmaSq_apply (σ : Fin n → ℝ) :
    fedDecAvgSigmaSq σ = (n : ℝ)⁻¹ * ∑ i : Fin n, (σ i) ^ 2 := by rfl

theorem fedDecAvgSigmaSq_nonneg (σ : Fin n → ℝ) : 0 ≤ fedDecAvgSigmaSq σ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Diminishing stepsize schedule $\eta_t = \frac{2}{\mu(t + \gamma)}$. -/
noncomputable def fedDecStepsize (μ γ : ℝ) (t : ℕ) : ℝ :=
  2 / (μ * (γ + t))

theorem fedDecStepsize_def (μ γ : ℝ) (t : ℕ) :
    fedDecStepsize μ γ t = 2 / (μ * (γ + t)) := by rfl

@[simp, grind =]
theorem fedDecStepsize_apply (μ γ : ℝ) (t : ℕ) :
    fedDecStepsize μ γ t = 2 / (μ * (γ + t)) := by rfl

/-- Stepsize offset $\gamma = \max\{8(L/\mu) - 1, H\}$. -/
noncomputable def fedDecGamma (L μ : ℝ) (H : ℕ) : ℝ :=
  max (8 * (L / μ) - 1) (H : ℝ)

theorem fedDecGamma_def (L μ : ℝ) (H : ℕ) :
    fedDecGamma L μ H = max (8 * (L / μ) - 1) (H : ℝ) := by rfl

/-- When $1 \le H$, $\gamma = \max\{8(L/\mu) - 1, H\} \ge 1$. -/
theorem one_le_fedDecGamma (L μ : ℝ) {H : ℕ} (hH : 1 ≤ H) :
    1 ≤ fedDecGamma L μ H := by
  rw [fedDecGamma_def]
  exact (show (1 : ℝ) ≤ H by exact_mod_cast hH).trans (le_max_right _ _)

/-- Positivity of `fedDecStepsize μ γ t` for `0 < μ` and `0 < γ`. -/
theorem fedDecStepsize_pos {μ γ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) (t : ℕ) :
    0 < fedDecStepsize μ γ t := by
  rw [fedDecStepsize_def]
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hden : 0 < μ * (γ + t) := mul_pos hμ (by linarith)
  exact div_pos zero_lt_two hden

/-- Monotonicity (`Antitone`) of `fedDecStepsize μ γ` for `0 < μ` and `0 < γ`. -/
theorem fedDecStepsize_antitone {μ γ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) :
    Antitone (fedDecStepsize μ γ) := by
  intro t₁ t₂ ht
  rw [fedDecStepsize_def, fedDecStepsize_def]
  have ht₁ : (0 : ℝ) ≤ t₁ := Nat.cast_nonneg t₁
  have ht₁₂ : (t₁ : ℝ) ≤ t₂ := by exact_mod_cast ht
  exact div_le_div_of_nonneg_left zero_le_two (mul_pos hμ (by linarith))
    (mul_le_mul_of_nonneg_left (by linarith) hμ.le)

/-- For $\gamma = \max\{8(L/\mu) - 1, H\}$ and $t \ge 1$, $\eta_t \le \frac{1}{4L}$
(`4_analysis.tex:131`). -/
theorem fedDecStepsize_le_one_div_four_mul {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (H : ℕ)
    {t : ℕ} (ht : 1 ≤ t) :
    fedDecStepsize μ (fedDecGamma L μ H) t ≤ 1 / (4 * L) := by
  rw [fedDecStepsize_def]
  have hγ : 8 * (L / μ) - 1 ≤ fedDecGamma L μ H := le_max_left _ _
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hsum : 8 * (L / μ) ≤ fedDecGamma L μ H + t := by linarith
  have hmul : 8 * L ≤ μ * (fedDecGamma L μ H + t) := by
    have h1 := mul_le_mul_of_nonneg_left hsum hμ.le
    have h2 : μ * (8 * (L / μ)) = 8 * L := by field_simp [hμ.ne']
    linarith
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

/-- For $\gamma = \max\{8(L/\mu) - 1, H\}$ (`1 ≤ H`), $\eta_t \le 2 \eta_{t+H}$
(`4_analysis.tex:131`). -/
theorem fedDecStepsize_le_two_mul_add {μ : ℝ} (hμ : 0 < μ) (L : ℝ) {H : ℕ} (hH : 1 ≤ H)
    (t : ℕ) :
    fedDecStepsize μ (fedDecGamma L μ H) t ≤
      2 * fedDecStepsize μ (fedDecGamma L μ H) (t + H) := by
  rw [fedDecStepsize_def, fedDecStepsize_def]
  have hγ1 : 1 ≤ fedDecGamma L μ H := one_le_fedDecGamma L μ hH
  have hγH : (H : ℝ) ≤ fedDecGamma L μ H := le_max_right _ _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hden1 : 0 < μ * (fedDecGamma L μ H + t) := mul_pos hμ (by linarith)
  have hden2 : 0 < μ * (fedDecGamma L μ H + ((t + H : ℕ) : ℝ)) := by
    push_cast; exact mul_pos hμ (by linarith)
  have hrhs : 2 * (2 / (μ * (fedDecGamma L μ H + ((t + H : ℕ) : ℝ)))) =
      4 / (μ * (fedDecGamma L μ H + ((t + H : ℕ) : ℝ))) := by ring
  rw [hrhs, div_le_div_iff₀ hden1 hden2]
  push_cast
  nlinarith

/-- Spectral penalty $\alpha = \frac{|\widehat{\lambda}_2|}{1 - |\widehat{\lambda}_2|}$. -/
noncomputable def fedDecAlpha (lam2 : ℝ) : ℝ :=
  lam2 / (1 - lam2)

theorem fedDecAlpha_def (lam2 : ℝ) : fedDecAlpha lam2 = lam2 / (1 - lam2) := by rfl

theorem fedDecAlpha_nonneg {lam2 : ℝ} (h0 : 0 ≤ lam2) (h1 : lam2 < 1) :
    0 ≤ fedDecAlpha lam2 :=
  div_nonneg h0 (sub_pos.mpr h1).le

/-- Composite convergence constant
$B = (4/K + 8)\alpha H G^2 + 6 L \Gamma + \overline{\sigma}^2 / n$. -/
noncomputable def fedDecB (K H n : ℕ) (L α G Γ avgSigmaSq : ℝ) : ℝ :=
  (4 / (K : ℝ) + 8) * α * (H : ℝ) * G ^ 2 + 6 * L * Γ + avgSigmaSq / (n : ℝ)

theorem fedDecB_def (K H n : ℕ) (L α G Γ avgSigmaSq : ℝ) :
    fedDecB K H n L α G Γ avgSigmaSq =
      (4 / (K : ℝ) + 8) * α * (H : ℝ) * G ^ 2 + 6 * L * Γ + avgSigmaSq / (n : ℝ) := by rfl

theorem fedDecB_nonneg {K H n : ℕ} {L α G Γ avgSigmaSq : ℝ}
    (hL : 0 ≤ L) (hα : 0 ≤ α) (hΓ : 0 ≤ Γ) (hσ : 0 ≤ avgSigmaSq) :
    0 ≤ fedDecB K H n L α G Γ avgSigmaSq := by
  rw [fedDecB_def]
  have h1 : 0 ≤ (4 / (K : ℝ) + 8) * α * (H : ℝ) * G ^ 2 := by positivity
  have h2 : 0 ≤ 6 * L * Γ := by positivity
  have h3 : 0 ≤ avgSigmaSq / (n : ℝ) := by positivity
  linarith

/-- Expected mixing Gram matrix $\widehat{M} = \mathbb{E}_W[W W^T]$. -/
noncomputable def expectedMixGram {Ω : Type*} [MeasurableSpace Ω] (μP : Measure Ω)
    (W₀ : Ω → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, (W₀ ω * (W₀ ω)ᵀ) i j ∂μP

theorem expectedMixGram_def {Ω : Type*} [MeasurableSpace Ω] (μP : Measure Ω)
    (W₀ : Ω → Matrix (Fin n) (Fin n) ℝ) :
    expectedMixGram μP W₀ = Matrix.of fun i j ↦ ∫ ω, (W₀ ω * (W₀ ω)ᵀ) i j ∂μP := by rfl

@[simp, grind =]
theorem expectedMixGram_apply {Ω : Type*} [MeasurableSpace Ω] (μP : Measure Ω)
    (W₀ : Ω → Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    expectedMixGram μP W₀ i j = ∫ ω, (W₀ ω * (W₀ ω)ᵀ) i j ∂μP := by rfl

/-- `expectedMixGram μP W₀` is always a symmetric matrix. -/
theorem expectedMixGram_isSymm {Ω : Type*} [MeasurableSpace Ω] (μP : Measure Ω)
    (W₀ : Ω → Matrix (Fin n) (Fin n) ℝ) :
    (expectedMixGram μP W₀).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, expectedMixGram_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma integral_finset_sum_aux {Ω ι E : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μP) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μP = ∑ i ∈ s, ∫ ω, f i ω ∂μP := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : ∀ i : ι, i ∈ s → Integrable (f i) μP := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hint_s : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μP := by
      clear ha ih hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        have heq : (fun ω ↦ ∑ i ∈ insert b t, f i ω) = fun ω ↦ f b ω + ∑ i ∈ t, f i ω := by
          ext ω; exact sum_insert hb
        rw [heq]
        exact (hsum b (mem_insert_self b t)).add (iht fun i hi ↦ hsum i (mem_insert_of_mem hi))
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact sum_insert ha
    rw [heq, integral_add (hf a (mem_insert_self a s)) hint_s, ih hsum, sum_insert ha]

/-- When `W₀` takes values in `doublyStochastic ℝ (Fin n)` on a probability space,
`expectedMixGram μP W₀` is also doubly stochastic (hence satisfies `1 ᵥ* M = 1`). -/
theorem expectedMixGram_mem_doublyStochastic {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) [IsProbabilityMeasure μP]
    {W₀ : Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ i j, Measurable fun ω ↦ W₀ ω i j)
    (hW_ds : ∀ ω, W₀ ω ∈ doublyStochastic ℝ (Fin n)) :
    expectedMixGram μP W₀ ∈ doublyStochastic ℝ (Fin n) := by
  have hprod_ds : ∀ ω, W₀ ω * (W₀ ω)ᵀ ∈ doublyStochastic ℝ (Fin n) := fun ω ↦
    Submonoid.mul_mem _ (hW_ds ω) (transpose_mem_doublyStochastic_iff.mpr (hW_ds ω))
  have hint : ∀ i j : Fin n, Integrable (fun ω ↦ (W₀ ω * (W₀ ω)ᵀ) i j) μP := fun i j ↦ by
    have hm : Measurable (fun ω ↦ (W₀ ω * (W₀ ω)ᵀ) i j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.measurable_sum _ fun k _ ↦ (hW_meas i k).mul (hW_meas j k)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic (hprod_ds ω))]
    exact le_one_of_mem_doublyStochastic (hprod_ds ω)
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [expectedMixGram_apply]
    exact integral_nonneg fun ω ↦ nonneg_of_mem_doublyStochastic (hprod_ds ω)
  · simp_rw [expectedMixGram_apply]
    rw [← integral_finset_sum_aux _ fun j _ ↦ hint i j]
    have h1 : ∀ ω, ∑ j : Fin n, (W₀ ω * (W₀ ω)ᵀ) i j = 1 := fun ω ↦
      sum_row_of_mem_doublyStochastic (hprod_ds ω) i
    simp [h1]
  · simp_rw [expectedMixGram_apply]
    rw [← integral_finset_sum_aux _ fun i _ ↦ hint i j]
    have h1 : ∀ ω, ∑ i : Fin n, (W₀ ω * (W₀ ω)ᵀ) i j = 1 := fun ω ↦
      sum_col_of_mem_doublyStochastic (hprod_ds ω) j
    simp [h1]

/-- Column-sum identity `1 ᵥ* expectedMixGram μP W₀ = 1` for doubly-stochastic random matrices. -/
theorem expectedMixGram_vecMul_one {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) [IsProbabilityMeasure μP]
    {W₀ : Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ i j, Measurable fun ω ↦ W₀ ω i j)
    (hW_ds : ∀ ω, W₀ ω ∈ doublyStochastic ℝ (Fin n)) :
    (1 : Fin n → ℝ) ᵥ* expectedMixGram μP W₀ = 1 :=
  one_vecMul_of_mem_doublyStochastic (expectedMixGram_mem_doublyStochastic μP hW_meas hW_ds)

end ObjectiveConstants

/-! ### FedDec Algorithm Updates and Iterates -/

section AlgorithmIterates

variable {d n K : ℕ} {Ξ : Type*}

/-- Local stochastic gradient half-step $\mathbf{x}_i^{t+1/2} = \mathbf{z}_i^t -
\eta_t \nabla F_i(\mathbf{z}_i^t, \xi_i^t)$. -/
noncomputable def fedDecXHalf (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ →
    EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin n) (ξti : Ξ) : EuclideanSpace ℝ (Fin d) :=
  z i - η t • gradEst i (z i) ξti

theorem fedDecXHalf_def (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ →
    EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin n) (ξti : Ξ) :
    fedDecXHalf gradEst η z t i ξti = z i - η t • gradEst i (z i) ξti := by rfl

@[simp, grind =]
theorem fedDecXHalf_apply (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ →
    EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin n) (ξti : Ξ) :
    fedDecXHalf gradEst η z t i ξti = z i - η t • gradEst i (z i) ξti := by rfl

/-- Peer-to-peer neighbor averaging $\mathbf{x}_i^{t+1} = \sum_{j=1}^n W_{ij}^t
\mathbf{x}_j^{t+1/2}$. -/
noncomputable def fedDecMix (W : Matrix (Fin n) (Fin n) ℝ)
    (xHalf : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin n, W i j • xHalf j

theorem fedDecMix_def (W : Matrix (Fin n) (Fin n) ℝ)
    (xHalf : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    fedDecMix W xHalf i = ∑ j : Fin n, W i j • xHalf j := by rfl

@[simp, grind =]
theorem fedDecMix_apply (W : Matrix (Fin n) (Fin n) ℝ)
    (xHalf : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    fedDecMix W xHalf i = ∑ j : Fin n, W i j • xHalf j := by rfl

/-- Server synchronization / broadcast step: when $H \mid t_{\mathrm{next}}$, average the
sampled nodes `S` and broadcast to all agents; otherwise keep `xNext`. -/
noncomputable def fedDecBroadcast (K H : ℕ) (S : Fin K → Fin n) (tNext : ℕ)
    (xNext : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  if H ∣ tNext then (K : ℝ)⁻¹ • ∑ l : Fin K, xNext (S l) else xNext i

theorem fedDecBroadcast_def (K H : ℕ) (S : Fin K → Fin n) (tNext : ℕ)
    (xNext : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    fedDecBroadcast K H S tNext xNext i =
      if H ∣ tNext then (K : ℝ)⁻¹ • ∑ l : Fin K, xNext (S l) else xNext i := by rfl

@[simp]
theorem fedDecBroadcast_of_dvd {K H : ℕ} (S : Fin K → Fin n) {tNext : ℕ}
    (hdvd : H ∣ tNext) (xNext : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    fedDecBroadcast K H S tNext xNext i = (K : ℝ)⁻¹ • ∑ l : Fin K, xNext (S l) := by
  simp [fedDecBroadcast_def, hdvd]

@[simp]
theorem fedDecBroadcast_of_not_dvd {K H : ℕ} (S : Fin K → Fin n) {tNext : ℕ}
    (hdvd : ¬ H ∣ tNext) (xNext : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    fedDecBroadcast K H S tNext xNext i = xNext i := by
  simp [fedDecBroadcast_def, hdvd]

variable {Ω : Type*}

/-- FedDec local parameter iterates $\mathbf{z}_i^t(\omega)$.
Initialization at $t = 1$ sets $\mathbf{z}_i^1 = \mathbf{z}^1$ (and $t = 0$ is padded with
$\mathbf{z}^1$), and each step $t \ge 1$ computes $\mathbf{z}^{t+1}$ from $\mathbf{z}^t$ via
`fedDecXHalf`, `fedDecMix`, and `fedDecBroadcast`. -/
noncomputable def fedDecZ (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Fin n → Ω → Ξ) (S : ℕ → Fin K → Ω → Fin n)
    (η : ℕ → ℝ) : ℕ → Ω → Fin n → EuclideanSpace ℝ (Fin d)
  | 0, _, _ => z₁
  | 1, _, _ => z₁
  | m + 2, ω, i =>
    let zPrev := fedDecZ H z₁ gradEst W ξ S η (m + 1) ω
    let xHalf := fun j ↦ fedDecXHalf gradEst η zPrev (m + 1) j (ξ (m + 1) j ω)
    let xNext := fedDecMix (W (m + 1) ω) xHalf
    fedDecBroadcast K H (fun l ↦ S (m + 2) l ω) (m + 2) xNext i

/-- Half-step iterate $\mathbf{x}_i^{t+1/2}(\omega) = \mathbf{z}_i^t(\omega) -
\eta_t \nabla F_i(\mathbf{z}_i^t(\omega), \xi_i^t(\omega))$. -/
noncomputable def fedDecXHalfAt (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Fin n → Ω → Ξ) (S : ℕ → Fin K → Ω → Fin n)
    (η : ℕ → ℝ) (t : ℕ) (ω : Ω) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  fedDecXHalf gradEst η (fedDecZ H z₁ gradEst W ξ S η t ω) t i (ξ t i ω)

/-- Mixed post-averaging iterate $\mathbf{x}_i^t(\omega)$ for $t \ge 2$ (`0` and `1` default to
`z₁`). -/
noncomputable def fedDecX (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Fin n → Ω → Ξ) (S : ℕ → Fin K → Ω → Fin n)
    (η : ℕ → ℝ) : ℕ → Ω → Fin n → EuclideanSpace ℝ (Fin d)
  | 0, _, _ => z₁
  | 1, _, _ => z₁
  | m + 2, ω, i =>
    fedDecMix (W (m + 1) ω) (fedDecXHalfAt H z₁ gradEst W ξ S η (m + 1) ω) i

@[simp]
theorem fedDecZ_zero (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (ξ : ℕ → Fin n → Ω → Ξ)
    (S : ℕ → Fin K → Ω → Fin n) (η : ℕ → ℝ) (ω : Ω) (i : Fin n) :
    fedDecZ H z₁ gradEst W ξ S η 0 ω i = z₁ := by rfl

@[simp]
theorem fedDecZ_one (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (ξ : ℕ → Fin n → Ω → Ξ)
    (S : ℕ → Fin K → Ω → Fin n) (η : ℕ → ℝ) (ω : Ω) (i : Fin n) :
    fedDecZ H z₁ gradEst W ξ S η 1 ω i = z₁ := by rfl

@[simp]
theorem fedDecX_zero (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (ξ : ℕ → Fin n → Ω → Ξ)
    (S : ℕ → Fin K → Ω → Fin n) (η : ℕ → ℝ) (ω : Ω) (i : Fin n) :
    fedDecX H z₁ gradEst W ξ S η 0 ω i = z₁ := by rfl

@[simp]
theorem fedDecX_one (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (ξ : ℕ → Fin n → Ω → Ξ)
    (S : ℕ → Fin K → Ω → Fin n) (η : ℕ → ℝ) (ω : Ω) (i : Fin n) :
    fedDecX H z₁ gradEst W ξ S η 1 ω i = z₁ := by rfl

theorem fedDecXHalfAt_def (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (ξ : ℕ → Fin n → Ω → Ξ)
    (S : ℕ → Fin K → Ω → Fin n) (η : ℕ → ℝ) (t : ℕ) (ω : Ω) (i : Fin n) :
    fedDecXHalfAt H z₁ gradEst W ξ S η t ω i =
      fedDecZ H z₁ gradEst W ξ S η t ω i -
        η t • gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω) := by rfl

theorem fedDecX_succ {H : ℕ} (z₁ : EuclideanSpace ℝ (Fin d))
    (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (ξ : ℕ → Fin n → Ω → Ξ)
    (S : ℕ → Fin K → Ω → Fin n) (η : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    fedDecX H z₁ gradEst W ξ S η (t + 1) ω =
      fedDecMix (W t ω) (fedDecXHalfAt H z₁ gradEst W ξ S η t ω) := by
  ext i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

theorem fedDecZ_succ {H : ℕ} (z₁ : EuclideanSpace ℝ (Fin d))
    (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (ξ : ℕ → Fin n → Ω → Ξ)
    (S : ℕ → Fin K → Ω → Fin n) (η : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    fedDecZ H z₁ gradEst W ξ S η (t + 1) ω =
      fedDecBroadcast K H (fun l ↦ S (t + 1) l ω) (t + 1)
        (fedDecX H z₁ gradEst W ξ S η (t + 1) ω) := by
  ext i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Agent-averaged iterate $\overline{\mathbf{z}}^t(\omega) = \frac{1}{n} \sum_{i=1}^n
\mathbf{z}_i^t(\omega)$. -/
noncomputable def fedDecAvg (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, v i

theorem fedDecAvg_def (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    fedDecAvg n v = (n : ℝ)⁻¹ • ∑ i : Fin n, v i := by rfl

@[simp, grind =]
theorem fedDecAvg_apply (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    fedDecAvg n v = (n : ℝ)⁻¹ • ∑ i : Fin n, v i := by rfl

theorem fedDecAvg_const [NeZero n] (x : EuclideanSpace ℝ (Fin d)) :
    fedDecAvg n (fun _ : Fin n ↦ x) = x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [fedDecAvg_def, sum_const, card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hn0, one_smul]

/-- Mixing with a doubly stochastic matrix preserves the agent average:
$\overline{\mathbf{x}}^{t+1} = \overline{\mathbf{x}}^{t+1/2}$ (`8_A2_proofs.tex:15-18`). -/
theorem fedDecAvg_fedDecMix {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n))
    (xHalf : Fin n → EuclideanSpace ℝ (Fin d)) :
    fedDecAvg n (fedDecMix W xHalf) = fedDecAvg n xHalf := by
  rw [fedDecAvg_def, fedDecAvg_def]
  congr 1
  simp only [fedDecMix_apply]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_smul, sum_col_of_mem_doublyStochastic hW j, one_smul]

/-- When $t \ge 1$ and $t = 1$ or $H \mid t$, all agents share the same parameter $\mathbf{z}_i^t =
\overline{\mathbf{z}}^t$. -/
theorem fedDecZ_eq_fedDecAvg [NeZero n] (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (ξ : ℕ → Fin n → Ω → Ξ)
    (S : ℕ → Fin K → Ω → Fin n) (η : ℕ → ℝ) {t : ℕ}
    (ht : t = 1 ∨ (2 ≤ t ∧ H ∣ t)) (ω : Ω) (i : Fin n) :
    fedDecZ H z₁ gradEst W ξ S η t ω i =
      fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) := by
  rcases ht with rfl | ⟨ht2, hdvd⟩
  · have hfun : fedDecZ H z₁ gradEst W ξ S η 1 ω = fun _ ↦ z₁ :=
      funext (fedDecZ_one H z₁ gradEst W ξ S η ω)
    rw [hfun, fedDecAvg_const]
  · obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hconst : ∀ j : Fin n, fedDecZ H z₁ gradEst W ξ S η (m + 1) ω j =
        (K : ℝ)⁻¹ • ∑ l : Fin K, fedDecX H z₁ gradEst W ξ S η (m + 1) ω (S (m + 1) l ω) := by
      intro j
      rw [fedDecZ_succ z₁ gradEst W ξ S η hm1 ω, fedDecBroadcast_of_dvd _ hdvd]
    rw [hconst i]
    have hfun : fedDecZ H z₁ gradEst W ξ S η (m + 1) ω =
        fun _ ↦ (K : ℝ)⁻¹ • ∑ l : Fin K,
          fedDecX H z₁ gradEst W ξ S η (m + 1) ω (S (m + 1) l ω) := funext hconst
    rw [hfun, fedDecAvg_const]

/-- Outside server synchronization rounds (`1 ≤ t` and `¬ H ∣ t`, with initialization `t = 1` where
both `fedDecZ` and `fedDecX` equal `z₁`), $\mathbf{z}_i^t = \mathbf{x}_i^t$ and hence
$\overline{\mathbf{z}}^t = \overline{\mathbf{x}}^t$ (`3_model_and_algorithm.tex:116`,
`4_analysis.tex:67`). -/
theorem fedDecAvg_fedDecZ_eq_fedDecX_of_not_dvd (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (ξ : ℕ → Fin n → Ω → Ξ)
    (S : ℕ → Fin K → Ω → Fin n) (η : ℕ → ℝ) {t : ℕ}
    (ht : 1 ≤ t) (hdvd : ¬ H ∣ t) (ω : Ω) :
    fedDecZ H z₁ gradEst W ξ S η t ω = fedDecX H z₁ gradEst W ξ S η t ω ∧
    fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) =
      fedDecAvg n (fedDecX H z₁ gradEst W ξ S η t ω) := by
  have hZX : fedDecZ H z₁ gradEst W ξ S η t ω = fedDecX H z₁ gradEst W ξ S η t ω := by
    rcases eq_or_lt_of_le ht with rfl | ht2
    · ext i
      rw [fedDecZ_one, fedDecX_one]
    · obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
      have hm1 : 1 ≤ m := by omega
      ext i
      rw [fedDecZ_succ z₁ gradEst W ξ S η hm1 ω, fedDecBroadcast_of_not_dvd _ hdvd]
  exact ⟨hZX, congrArg (fedDecAvg n) hZX⟩

end AlgorithmIterates

/-! ### Randomness Indexing, Measurability, and $L^2$ Stability -/

section MeasurabilityAndMemLp

universe u

/-- Index type for all independent random draws across time steps, agents, and server samples. -/
inductive FedDecRandIdx (n K : ℕ) : Type
  | mix (t : ℕ) : FedDecRandIdx n K
  | batch (t : ℕ) (i : Fin n) : FedDecRandIdx n K
  | server (t : ℕ) (l : Fin K) : FedDecRandIdx n K
  deriving DecidableEq

/-- Fiber codomain for each index in `FedDecRandIdx n K`. -/
abbrev FedDecRandCodomain (n : ℕ) {K : ℕ} (Ξ : Type u) : FedDecRandIdx n K → Type u
  | .mix _ => ULift.{u} (Fin n → Fin n → ℝ)
  | .batch _ _ => Ξ
  | .server _ _ => ULift.{u} (Fin n)

/-- Measurable space structure on each fiber of `FedDecRandCodomain`. -/
instance instMeasurableSpaceFedDecRandCodomain {n K : ℕ} {Ξ : Type u}
    [MeasurableSpace Ξ] :
    (idx : FedDecRandIdx n K) → MeasurableSpace (FedDecRandCodomain n Ξ idx)
  | .mix _ => inferInstanceAs (MeasurableSpace (ULift.{u} (Fin n → Fin n → ℝ)))
  | .batch _ _ => ‹MeasurableSpace Ξ›
  | .server _ _ => inferInstanceAs (MeasurableSpace (ULift.{u} (Fin n)))

/-- Dependently-typed family of all random draws `(W, ξ, S)` for `ProbabilityTheory.iIndepFun`. -/
def fedDecRandFamily {Ω : Type*} {Ξ : Type u} {n K : ℕ}
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Fin n → Ω → Ξ)
    (S : ℕ → Fin K → Ω → Fin n) :
    (idx : FedDecRandIdx n K) → Ω → FedDecRandCodomain n Ξ idx
  | .mix t => fun ω ↦ ULift.up (fun i j ↦ W t ω i j)
  | .batch t i => ξ t i
  | .server t l => fun ω ↦ ULift.up (S t l ω)

@[simp]
theorem fedDecRandFamily_mix {Ω : Type*} {Ξ : Type u} {n K : ℕ}
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (ξ : ℕ → Fin n → Ω → Ξ)
    (S : ℕ → Fin K → Ω → Fin n) (t : ℕ) :
    fedDecRandFamily W ξ S (.mix t) = fun ω ↦ ULift.up (fun i j ↦ W t ω i j) := by rfl

@[simp]
theorem fedDecRandFamily_batch {Ω : Type*} {Ξ : Type u} {n K : ℕ}
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (ξ : ℕ → Fin n → Ω → Ξ)
    (S : ℕ → Fin K → Ω → Fin n) (t : ℕ) (i : Fin n) :
    fedDecRandFamily W ξ S (.batch t i) = ξ t i := by rfl

@[simp]
theorem fedDecRandFamily_server {Ω : Type*} {Ξ : Type u} {n K : ℕ}
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (ξ : ℕ → Fin n → Ω → Ξ)
    (S : ℕ → Fin K → Ω → Fin n) (t : ℕ) (l : Fin K) :
    fedDecRandFamily W ξ S (.server t l) = fun ω ↦ ULift.up (S t l ω) := by rfl

/-- Measurability of `fedDecRandFamily W ξ S` at every index. -/
theorem measurable_fedDecRandFamily {Ω : Type*} {Ξ : Type u} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n K : ℕ}
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (idx : FedDecRandIdx n K) :
    Measurable (fedDecRandFamily W ξ S idx) := by
  cases idx with
  | mix t =>
    exact measurable_up.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hW_meas t i j)
  | batch t i => exact hξ_meas t i
  | server t l => exact measurable_up.comp (hS_meas t l)

/-- Measurability of `fedDecZ t` and `fedDecX t` by induction on `t`. -/
theorem measurable_fedDecZ_and_fedDecX {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d n K : ℕ} (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ) :
    ∀ t : ℕ, Measurable (fedDecZ H z₁ gradEst W ξ S η t) ∧
      Measurable (fedDecX H z₁ gradEst W ξ S η t) := by
  intro t
  induction t with
  | zero =>
    exact ⟨measurable_pi_iff.mpr fun _ ↦ measurable_const,
      measurable_pi_iff.mpr fun _ ↦ measurable_const⟩
  | succ t ih =>
    cases t with
    | zero =>
      exact ⟨measurable_pi_iff.mpr fun _ ↦ measurable_const,
        measurable_pi_iff.mpr fun _ ↦ measurable_const⟩
    | succ m =>
      have hZ_prev : Measurable (fedDecZ H z₁ gradEst W ξ S η (m + 1)) := ih.1
      have hXHalf : ∀ i : Fin n, Measurable (fun ω ↦
          fedDecXHalfAt H z₁ gradEst W ξ S η (m + 1) ω i) := fun i ↦ by
        simp only [fedDecXHalfAt_def]
        have hz_i : Measurable (fun ω ↦ fedDecZ H z₁ gradEst W ξ S η (m + 1) ω i) :=
          (measurable_pi_apply i).comp hZ_prev
        have hg : Measurable (fun ω ↦
            gradEst i (fedDecZ H z₁ gradEst W ξ S η (m + 1) ω i) (ξ (m + 1) i ω)) :=
          (hgrad_meas i).comp (hz_i.prodMk (hξ_meas (m + 1) i))
        exact hz_i.sub ((continuous_const_smul (η (m + 1))).measurable.comp hg)
      have hX_succ : Measurable (fedDecX H z₁ gradEst W ξ S η (m + 2)) := by
        rw [measurable_pi_iff]
        intro i
        have heqX : (fun ω ↦ fedDecX H z₁ gradEst W ξ S η (m + 2) ω i) =
            fun ω ↦ ∑ j : Fin n, W (m + 1) ω i j •
              fedDecXHalfAt H z₁ gradEst W ξ S η (m + 1) ω j := by
          ext ω
          rw [fedDecX_succ z₁ gradEst W ξ S η (Nat.succ_pos m), fedDecMix_apply]
        rw [heqX]
        refine Finset.measurable_sum _ fun j _ ↦ ?_
        exact continuous_smul.measurable.comp ((hW_meas (m + 1) i j).prodMk (hXHalf j))
      have hZ_succ : Measurable (fedDecZ H z₁ gradEst W ξ S η (m + 2)) := by
        have hstep : fedDecZ H z₁ gradEst W ξ S η (m + 2) = fun ω ↦
            fedDecBroadcast K H (fun l ↦ S (m + 2) l ω) (m + 2)
              (fedDecX H z₁ gradEst W ξ S η (m + 2) ω) :=
          funext (fedDecZ_succ z₁ gradEst W ξ S η (Nat.succ_pos m))
        rw [hstep, measurable_pi_iff]
        intro i
        by_cases hdvd : H ∣ m + 2
        · simp only [fedDecBroadcast_of_dvd _ hdvd]
          refine (continuous_const_smul (K : ℝ)⁻¹).measurable.comp
            (Finset.measurable_sum _ fun l _ ↦ ?_)
          have heq : (fun ω ↦ fedDecX H z₁ gradEst W ξ S η (m + 2) ω (S (m + 2) l ω)) =
              fun ω ↦ ∑ k : Fin n, (S (m + 2) l ⁻¹' {k}).indicator
                (fun ω' ↦ fedDecX H z₁ gradEst W ξ S η (m + 2) ω' k) ω := by
            ext ω
            rw [sum_eq_single (S (m + 2) l ω)]
            · simp
            · intro k _ hk; simp [Set.indicator_of_notMem, hk.symm]
            · intro h; exact absurd (mem_univ _) h
          rw [heq]
          refine Finset.measurable_sum _ fun k _ ↦ ?_
          exact ((measurable_pi_apply k).comp hX_succ).indicator
            (hS_meas (m + 2) l (measurableSet_singleton k))
        · simp only [fedDecBroadcast_of_not_dvd _ hdvd]
          exact (measurable_pi_apply i).comp hX_succ
      exact ⟨hZ_succ, hX_succ⟩

theorem measurable_fedDecZ {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d n K : ℕ} (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ) (t : ℕ) :
    Measurable (fedDecZ H z₁ gradEst W ξ S η t) :=
  (measurable_fedDecZ_and_fedDecX H z₁ hgrad_meas hW_meas hξ_meas hS_meas η t).1

theorem measurable_fedDecX {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d n K : ℕ} (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ) (t : ℕ) :
    Measurable (fedDecX H z₁ gradEst W ξ S η t) :=
  (measurable_fedDecZ_and_fedDecX H z₁ hgrad_meas hW_meas hξ_meas hS_meas η t).2

private lemma memLp_finset_sum_aux {Ω ι E : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [NormedAddCommGroup E] {p : ENNReal} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μP) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μP := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        (fun ω ↦ f a ω + ∑ i ∈ s, f i ω) := by
      ext ω; exact sum_insert ha
    rw [heq]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- Every component `fedDecZ t · i` and `fedDecX t · i` belongs to $L^2(\mu_P)$ whenever
`gradEst i (fedDecZ t · i) (ξ t i ·)` belongs to $L^2(\mu_P)$ for `t ≥ 1` and `W t` is doubly
stochastic. -/
theorem memLp_fedDecZ_and_fedDecX {Ω Ξ : Type*} [MeasurableSpace Ω] (μP : Measure Ω)
    [IsFiniteMeasure μP] [MeasurableSpace Ξ] {d n K : ℕ} (H : ℕ)
    (z₁ : EuclideanSpace ℝ (Fin d))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ)
    (hgrad_L2 : ∀ t, 1 ≤ t → ∀ i, MemLp (fun ω ↦
      gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω)) 2 μP) :
    ∀ t : ℕ, (∀ i : Fin n, MemLp (fun ω ↦ fedDecZ H z₁ gradEst W ξ S η t ω i) 2 μP) ∧
      (∀ i : Fin n, MemLp (fun ω ↦ fedDecX H z₁ gradEst W ξ S η t ω i) 2 μP) := by
  intro t
  have hm := measurable_fedDecZ_and_fedDecX H z₁ hgrad_meas hW_meas hξ_meas hS_meas η
  induction t with
  | zero => exact ⟨fun _ ↦ memLp_const _, fun _ ↦ memLp_const _⟩
  | succ t ih =>
    cases t with
    | zero => exact ⟨fun _ ↦ memLp_const _, fun _ ↦ memLp_const _⟩
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hXHalf_L2 : ∀ i : Fin n, MemLp (fun ω ↦
          fedDecXHalfAt H z₁ gradEst W ξ S η (m + 1) ω i) 2 μP := fun i ↦ by
        have h_eq : (fun ω ↦ fedDecXHalfAt H z₁ gradEst W ξ S η (m + 1) ω i) =
            fun ω ↦ fedDecZ H z₁ gradEst W ξ S η (m + 1) ω i -
              η (m + 1) • gradEst i (fedDecZ H z₁ gradEst W ξ S η (m + 1) ω i)
                (ξ (m + 1) i ω) := funext fun ω ↦ fedDecXHalfAt_def H z₁ gradEst W ξ S η _ ω i
        rw [h_eq]
        exact (ih.1 i).sub ((hgrad_L2 (m + 1) hm1 i).const_smul (η (m + 1)))
      have hX_L2 : ∀ i : Fin n,
          MemLp (fun ω ↦ fedDecX H z₁ gradEst W ξ S η (m + 2) ω i) 2 μP := fun i ↦ by
        have h_meas : AEStronglyMeasurable
            (fun ω ↦ fedDecX H z₁ gradEst W ξ S η (m + 2) ω i) μP :=
          ((measurable_pi_apply i).comp (hm (m + 2)).2).aestronglyMeasurable
        have hdom : ∀ ω : Ω, ‖fedDecX H z₁ gradEst W ξ S η (m + 2) ω i‖ ≤
            ∑ j : Fin n, ‖fedDecXHalfAt H z₁ gradEst W ξ S η (m + 1) ω j‖ := fun ω ↦ by
          rw [fedDecX_succ z₁ gradEst W ξ S η hm1, fedDecMix_apply]
          refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg
            (nonneg_of_mem_doublyStochastic (hW_ds (m + 1) hm1 ω))]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (le_one_of_mem_doublyStochastic (hW_ds (m + 1) hm1 ω))
        have hsum_L2 : MemLp (fun ω ↦ ∑ j : Fin n,
            ‖fedDecXHalfAt H z₁ gradEst W ξ S η (m + 1) ω j‖) 2 μP :=
          memLp_finset_sum_aux univ fun j _ ↦ (hXHalf_L2 j).norm
        exact hsum_L2.mono' h_meas (Filter.Eventually.of_forall hdom)
      have hZ_L2 : ∀ i : Fin n,
          MemLp (fun ω ↦ fedDecZ H z₁ gradEst W ξ S η (m + 2) ω i) 2 μP := fun i ↦ by
        have h_meas : AEStronglyMeasurable
            (fun ω ↦ fedDecZ H z₁ gradEst W ξ S η (m + 2) ω i) μP :=
          ((measurable_pi_apply i).comp (hm (m + 2)).1).aestronglyMeasurable
        by_cases hdvd : H ∣ m + 2
        · have hdom : ∀ ω : Ω, ‖fedDecZ H z₁ gradEst W ξ S η (m + 2) ω i‖ ≤
              (K : ℝ)⁻¹ * ∑ _l : Fin K, ∑ j : Fin n,
                ‖fedDecX H z₁ gradEst W ξ S η (m + 2) ω j‖ := fun ω ↦ by
            rw [fedDecZ_succ z₁ gradEst W ξ S η hm1, fedDecBroadcast_of_dvd _ hdvd,
              norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))]
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun l _ ↦ ?_))
              (inv_nonneg.mpr (Nat.cast_nonneg K))
            exact single_le_sum (fun j _ ↦ norm_nonneg _) (mem_univ (S (m + 2) l ω))
          have hsum_L2 : MemLp (fun ω ↦ (K : ℝ)⁻¹ * ∑ _l : Fin K, ∑ j : Fin n,
              ‖fedDecX H z₁ gradEst W ξ S η (m + 2) ω j‖) 2 μP :=
            (memLp_finset_sum_aux univ fun _ _ ↦
              memLp_finset_sum_aux univ fun j _ ↦ (hX_L2 j).norm).const_mul _
          exact hsum_L2.mono' h_meas (Filter.Eventually.of_forall hdom)
        · have heq : (fun ω ↦ fedDecZ H z₁ gradEst W ξ S η (m + 2) ω i) =
              fun ω ↦ fedDecX H z₁ gradEst W ξ S η (m + 2) ω i := by
            ext ω
            rw [fedDecZ_succ z₁ gradEst W ξ S η hm1,
              fedDecBroadcast_of_not_dvd _ hdvd]
          rw [heq]
          exact hX_L2 i
      exact ⟨hZ_L2, hX_L2⟩

theorem fedDecZ_memLp {Ω Ξ : Type*} [MeasurableSpace Ω] (μP : Measure Ω)
    [IsFiniteMeasure μP] [MeasurableSpace Ξ] {d n K : ℕ} (H : ℕ)
    (z₁ : EuclideanSpace ℝ (Fin d))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ)
    (hgrad_L2 : ∀ t, 1 ≤ t → ∀ i, MemLp (fun ω ↦
      gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω)) 2 μP)
    (t : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ fedDecZ H z₁ gradEst W ξ S η t ω i) 2 μP :=
  (memLp_fedDecZ_and_fedDecX μP H z₁ hgrad_meas hW_meas hW_ds hξ_meas hS_meas η hgrad_L2 t).1 i

theorem fedDecX_memLp {Ω Ξ : Type*} [MeasurableSpace Ω] (μP : Measure Ω)
    [IsFiniteMeasure μP] [MeasurableSpace Ξ] {d n K : ℕ} (H : ℕ)
    (z₁ : EuclideanSpace ℝ (Fin d))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ)
    (hgrad_L2 : ∀ t, 1 ≤ t → ∀ i, MemLp (fun ω ↦
      gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω)) 2 μP)
    (t : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ fedDecX H z₁ gradEst W ξ S η t ω i) 2 μP :=
  (memLp_fedDecZ_and_fedDecX μP H z₁ hgrad_meas hW_meas hW_ds hξ_meas hS_meas η hgrad_L2 t).2 i

end MeasurabilityAndMemLp

end Papers.arxiv_2306_06715
