module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philip Kennerberg and Ernst C. Wit, "Optimal worst-risk minimization in structural equation models
with random coefficients", arXiv:2307.15350 (v1), https://arxiv.org/abs/2307.15350. Original paper
copyright (c) 2023 Philip Kennerberg and Ernst C. Wit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_15350/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2307_15350.MatrixPencil
public import Papers.arxiv_2307_15350.RiskDecomp

import Mathlib.Probability.StrongLaw

/-!
# Empirical Moment Estimators, Euclidean Distance, and SLLN Convergence

Formalization of the Section 4 empirical moment estimators, Euclidean parameterizations,
`shiftedEnvParam` ($\tau$-weighted worst-risk objective), and coordinatewise Strong Law of Large
Numbers convergence (`ae_tendsto_empEnvParam`, `ae_tendsto_multiEnvParam`) for Kennerberg and Wit
(2023), *Optimal worst-risk minimization in structural equation models with random coefficients*
(`arXiv:2307.15350v1`).

## Main declarations

- **Empirical & population moments/risks**: `empCovSecondMoment`, `empCrossMoment`, `empTargetSq`,
  `empPredRisk`, `empEnvParam`, `popEnvParam`, `quadFormOfEnvParam`, `shiftedEnvParam`,
  `worstRiskSupOfParam`, `worstRiskMinimizersOfParam`.
- **Euclidean distances**: `euclidDist`, `setEuclidDist`, `tendsto_iff_euclidDist_tendsto_zero`.
- **Strong Law convergence**: `ae_tendsto_empEnvParam`, `ae_tendsto_multiEnvParam`.

## Source correspondence

From `arXiv_version.tex` (`arXiv:2307.15350v1`):
- Section 4 (`\eqref{plugin}`, lines 474–490): `empPredRisk`, `empEnvParam`, `worstRiskSupOfParam`,
  `worstRiskMinimizersOfParam`.
- Section 4.1 (`a_i, b_i, c_i`, empirical $\hat{a}_i, \hat{b}_i, \hat{c}_i$, and SLLN convergence,
  lines 491–513, 1026–1060): `empCovSecondMoment`, `empCrossMoment`, `empTargetSq`,
  `popEnvParam`, `ae_tendsto_empEnvParam`, `ae_tendsto_multiEnvParam`.

## Formalization Notes

- Lines 469, 504, 532, and 909 write $\gamma$ in $(G_+^i + \gamma G_\Delta^i)$ where matching
  $(1+\tau) R_{A_i} - \tau R_O$ requires $\gamma = 1 + 2\tau$; `shiftedEnvParam` uses the exact
  $\tau$-weights $(1+\tau)\theta_i - \tau\theta_O$.
-/

@[expose] public section

namespace Papers.arxiv_2307_15350

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped Topology ENNReal Function

section MomentEstimationDefs

variable {Ω : Type*} {p k : ℕ}

/-- Empirical covariate second-moment matrix `m⁻¹ ∑_{t < m} X_t X_tᵀ`. -/
noncomputable def empCovSecondMoment (X : ℕ → Ω → Fin p → ℝ) (m : ℕ) (ω : Ω) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun u v ↦ (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, X t ω u * X t ω v

lemma empCovSecondMoment_def (X : ℕ → Ω → Fin p → ℝ) (m : ℕ) (ω : Ω) :
    empCovSecondMoment X m ω =
      Matrix.of fun u v ↦ (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, X t ω u * X t ω v := rfl

@[simp, grind =]
lemma empCovSecondMoment_apply (X : ℕ → Ω → Fin p → ℝ) (m : ℕ) (ω : Ω) (u v : Fin p) :
    empCovSecondMoment X m ω u v = (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, X t ω u * X t ω v := rfl

lemma empCovSecondMoment_isSymm (X : ℕ → Ω → Fin p → ℝ) (m : ℕ) (ω : Ω) :
    (empCovSecondMoment X m ω).IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, empCovSecondMoment_apply]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _

/-- Empirical cross-moment vector `m⁻¹ ∑_{t < m} X_t Y_t`. -/
noncomputable def empCrossMoment (X : ℕ → Ω → Fin p → ℝ) (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    Fin p → ℝ :=
  fun u ↦ (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, X t ω u * Y t ω

lemma empCrossMoment_def (X : ℕ → Ω → Fin p → ℝ) (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    empCrossMoment X Y m ω = fun u ↦ (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, X t ω u * Y t ω := rfl

@[simp, grind =]
lemma empCrossMoment_apply (X : ℕ → Ω → Fin p → ℝ) (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω)
    (u : Fin p) :
    empCrossMoment X Y m ω u = (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, X t ω u * Y t ω := rfl

/-- Empirical target second moment `m⁻¹ ∑_{t < m} Y_t^2`. -/
noncomputable def empTargetSq (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, (Y t ω) ^ 2

lemma empTargetSq_def (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    empTargetSq Y m ω = (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, (Y t ω) ^ 2 := rfl

/-- Empirical prediction risk `m⁻¹ ∑_{t < m} (Y_t - β ⋅ X_t)^2`. -/
noncomputable def empPredRisk (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → Fin p → ℝ) (m : ℕ) (ω : Ω)
    (β : Fin p → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, (Y t ω - β ⬝ᵥ X t ω) ^ 2

lemma empPredRisk_def (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → Fin p → ℝ) (m : ℕ) (ω : Ω)
    (β : Fin p → ℝ) :
    empPredRisk Y X m ω β = (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, (Y t ω - β ⬝ᵥ X t ω) ^ 2 := rfl

/-- Empirical second-moment parameter vector packed in `EnvParam p`. -/
noncomputable def empEnvParam (X : ℕ → Ω → Fin p → ℝ) (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    EnvParam p :=
  envParamOf (empCovSecondMoment X m ω) (empCrossMoment X Y m ω) (empTargetSq Y m ω)

lemma empEnvParam_def (X : ℕ → Ω → Fin p → ℝ) (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    empEnvParam X Y m ω =
      envParamOf (empCovSecondMoment X m ω) (empCrossMoment X Y m ω) (empTargetSq Y m ω) := rfl

@[simp]
lemma symMatrixOf_empEnvParam (X : ℕ → Ω → Fin p → ℝ) (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    symMatrixOf (empEnvParam X Y m ω) = empCovSecondMoment X m ω :=
  symMatrixOf_envParamOf (empCovSecondMoment_isSymm X m ω) _ _

@[simp]
lemma crossVecOf_empEnvParam (X : ℕ → Ω → Fin p → ℝ) (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    crossVecOf (empEnvParam X Y m ω) = empCrossMoment X Y m ω := by
  rw [empEnvParam_def, crossVecOf_envParamOf]

@[simp]
lemma targetSqOf_empEnvParam (X : ℕ → Ω → Fin p → ℝ) (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    targetSqOf (empEnvParam X Y m ω) = empTargetSq Y m ω := by
  rw [empEnvParam_def, targetSqOf_envParamOf]

/-- Population second-moment parameter vector packed in `EnvParam p`. -/
noncomputable def popEnvParam [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Fin p → ℝ)
    (Y : Ω → ℝ) : EnvParam p :=
  envParamOf (covSecondMoment μ X) (crossMoment μ X Y) (∫ ω, (Y ω) ^ 2 ∂μ)

lemma popEnvParam_def [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Fin p → ℝ) (Y : Ω → ℝ) :
    popEnvParam μ X Y =
      envParamOf (covSecondMoment μ X) (crossMoment μ X Y) (∫ ω, (Y ω) ^ 2 ∂μ) := rfl

lemma covSecondMoment_isSymm [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Fin p → ℝ) :
    (covSecondMoment μ X).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, covSecondMoment_apply]
  congr 1; funext ω; exact mul_comm _ _

@[simp]
lemma symMatrixOf_popEnvParam [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Fin p → ℝ)
    (Y : Ω → ℝ) : symMatrixOf (popEnvParam μ X Y) = covSecondMoment μ X :=
  symMatrixOf_envParamOf (covSecondMoment_isSymm μ X) _ _

@[simp]
lemma crossVecOf_popEnvParam [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Fin p → ℝ)
    (Y : Ω → ℝ) : crossVecOf (popEnvParam μ X Y) = crossMoment μ X Y := by
  rw [popEnvParam_def, crossVecOf_envParamOf]

@[simp]
lemma targetSqOf_popEnvParam [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Fin p → ℝ)
    (Y : Ω → ℝ) : targetSqOf (popEnvParam μ X Y) = ∫ ω, (Y ω) ^ 2 ∂μ := by
  rw [popEnvParam_def, targetSqOf_envParamOf]

/-- Quadratic risk form associated with `θ : EnvParam p`:
`βᵀ G β - 2 bᵀ β + c`. -/
def quadFormOfEnvParam (θ : EnvParam p) (β : Fin p → ℝ) : ℝ :=
  β ⬝ᵥ (symMatrixOf θ *ᵥ β) - 2 * (crossVecOf θ ⬝ᵥ β) + targetSqOf θ

lemma quadFormOfEnvParam_def (θ : EnvParam p) (β : Fin p → ℝ) :
    quadFormOfEnvParam θ β =
      β ⬝ᵥ (symMatrixOf θ *ᵥ β) - 2 * (crossVecOf θ ⬝ᵥ β) + targetSqOf θ := rfl

lemma quadFormOfEnvParam_empEnvParam (X : ℕ → Ω → Fin p → ℝ) (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω)
    (β : Fin p → ℝ) :
    quadFormOfEnvParam (empEnvParam X Y m ω) β = empPredRisk Y X m ω β := by
  rw [quadFormOfEnvParam_def, empPredRisk_def]
  simp only [symMatrixOf_empEnvParam, crossVecOf_empEnvParam, targetSqOf_empEnvParam]
  have h1 : β ⬝ᵥ (empCovSecondMoment X m ω *ᵥ β) =
      (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, (β ⬝ᵥ X t ω) ^ 2 := by
    calc β ⬝ᵥ (empCovSecondMoment X m ω *ᵥ β)
        = ∑ u : Fin p, ∑ v : Fin p, (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m,
            (β u * X t ω u) * (β v * X t ω v) := by
          simp only [dotProduct, Matrix.mulVec, empCovSecondMoment_apply]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
          calc β u * (((m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, X t ω u * X t ω v) * β v)
              = (m : ℝ)⁻¹ * ((β u * β v) * ∑ t ∈ Finset.range m, X t ω u * X t ω v) := by ring
            _ = (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, (β u * X t ω u) * (β v * X t ω v) := by
                congr 1; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ = (m : ℝ)⁻¹ * ∑ u : Fin p, ∑ v : Fin p, ∑ t ∈ Finset.range m,
            (β u * X t ω u) * (β v * X t ω v) := by
          simp_rw [← Finset.mul_sum]
      _ = (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, (β ⬝ᵥ X t ω) ^ 2 := by
          congr 1
          calc ∑ u : Fin p, ∑ v : Fin p, ∑ t ∈ Finset.range m, (β u * X t ω u) * (β v * X t ω v)
              = ∑ u : Fin p, ∑ t ∈ Finset.range m, ∑ v : Fin p,
                  (β u * X t ω u) * (β v * X t ω v) :=
                Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
            _ = ∑ t ∈ Finset.range m, ∑ u : Fin p, ∑ v : Fin p,
                  (β u * X t ω u) * (β v * X t ω v) := Finset.sum_comm
            _ = ∑ t ∈ Finset.range m, (β ⬝ᵥ X t ω) ^ 2 := by
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_comm
  have h2 : empCrossMoment X Y m ω ⬝ᵥ β =
      (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, (β ⬝ᵥ X t ω) * Y t ω := by
    calc empCrossMoment X Y m ω ⬝ᵥ β
        = ∑ u : Fin p, (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, (β u * X t ω u) * Y t ω := by
          simp only [dotProduct, empCrossMoment_apply]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          calc ((m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, X t ω u * Y t ω) * β u
              = (m : ℝ)⁻¹ * (β u * ∑ t ∈ Finset.range m, X t ω u * Y t ω) := by ring
            _ = (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, (β u * X t ω u) * Y t ω := by
                congr 1; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ = (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, (β ⬝ᵥ X t ω) * Y t ω := by
          rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [dotProduct, Finset.sum_mul]
  have hsq : ∑ t ∈ Finset.range m, (Y t ω - β ⬝ᵥ X t ω) ^ 2 =
      (∑ t ∈ Finset.range m, (β ⬝ᵥ X t ω) ^ 2) -
        2 * (∑ t ∈ Finset.range m, (β ⬝ᵥ X t ω) * Y t ω) +
        ∑ t ∈ Finset.range m, (Y t ω) ^ 2 := by
    have hpt (t : ℕ) : (Y t ω - β ⬝ᵥ X t ω) ^ 2 =
        (β ⬝ᵥ X t ω) ^ 2 - 2 * ((β ⬝ᵥ X t ω) * Y t ω) + (Y t ω) ^ 2 := by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2, empTargetSq_def, hsq]
  ring

lemma predRisk_eq_quadFormOfEnvParam [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    {X : Ω → Fin p → ℝ} (hY : MemLp Y 2 μ) (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 μ)
    (β : Fin p → ℝ) :
    predRisk μ Y X β = quadFormOfEnvParam (popEnvParam μ X Y) β := by
  rw [predRisk_eq_quadForm hY hX β, quadFormOfEnvParam_def, symMatrixOf_popEnvParam,
    crossVecOf_popEnvParam, targetSqOf_popEnvParam]

/-- Worst-risk shifted parameter vector `(1 + τ) • θ₁ - τ • θ₀`. -/
def shiftedEnvParam (τ : ℝ) (θ₀ θ₁ : EnvParam p) : EnvParam p := (1 + τ) • θ₁ - τ • θ₀

lemma shiftedEnvParam_def (τ : ℝ) (θ₀ θ₁ : EnvParam p) :
    shiftedEnvParam τ θ₀ θ₁ = (1 + τ) • θ₁ - τ • θ₀ := rfl

@[simp]
lemma shiftedEnvParam_zero (θ₀ θ₁ : EnvParam p) : shiftedEnvParam 0 θ₀ θ₁ = θ₁ := by
  simp [shiftedEnvParam_def]

@[simp]
lemma symMatrixOf_shiftedEnvParam (τ : ℝ) (θ₀ θ₁ : EnvParam p) :
    symMatrixOf (shiftedEnvParam τ θ₀ θ₁) =
      (1 + τ) • symMatrixOf θ₁ - τ • symMatrixOf θ₀ := by
  ext i j; simp [shiftedEnvParam_def, symMatrixOf_apply]

@[simp]
lemma crossVecOf_shiftedEnvParam (τ : ℝ) (θ₀ θ₁ : EnvParam p) :
    crossVecOf (shiftedEnvParam τ θ₀ θ₁) =
      (1 + τ) • crossVecOf θ₁ - τ • crossVecOf θ₀ := by
  ext i; simp [shiftedEnvParam_def, crossVecOf_apply]

@[simp]
lemma targetSqOf_shiftedEnvParam (τ : ℝ) (θ₀ θ₁ : EnvParam p) :
    targetSqOf (shiftedEnvParam τ θ₀ θ₁) = (1 + τ) * targetSqOf θ₁ - τ * targetSqOf θ₀ := by
  simp [shiftedEnvParam_def, targetSqOf_def]

lemma quadFormOfEnvParam_shiftedEnvParam (τ : ℝ) (θ₀ θ₁ : EnvParam p) (β : Fin p → ℝ) :
    quadFormOfEnvParam (shiftedEnvParam τ θ₀ θ₁) β =
      (1 + τ) * quadFormOfEnvParam θ₁ β - τ * quadFormOfEnvParam θ₀ β := by
  rw [quadFormOfEnvParam_def, quadFormOfEnvParam_def, quadFormOfEnvParam_def,
    dotProduct_comm (crossVecOf (shiftedEnvParam τ θ₀ θ₁)) β,
    dotProduct_comm (crossVecOf θ₁) β, dotProduct_comm (crossVecOf θ₀) β]
  simp only [symMatrixOf_shiftedEnvParam, crossVecOf_shiftedEnvParam, targetSqOf_shiftedEnvParam,
    sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- Worst-risk envelope objective computed from second-moment parameters `(θ₀, θ)`. -/
def worstRiskSupOfParam (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p) (hk : 0 < k)
    (β : Fin p → ℝ) : ℝ :=
  worstRiskSup τ (quadFormOfEnvParam θ₀) (fun i ↦ quadFormOfEnvParam (θ i)) hk β

lemma worstRiskSupOfParam_def (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p) (hk : 0 < k)
    (β : Fin p → ℝ) :
    worstRiskSupOfParam τ θ₀ θ hk β =
      worstRiskSup τ (quadFormOfEnvParam θ₀) (fun i ↦ quadFormOfEnvParam (θ i)) hk β := rfl

lemma worstRiskSupOfParam_eq_sup {τ : ℝ} (hτ : 0 ≤ 1 + τ) (θ₀ : EnvParam p)
    (θ : Fin k → EnvParam p) (hk : 0 < k) (β : Fin p → ℝ) :
    worstRiskSupOfParam τ θ₀ θ hk β =
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun i ↦ quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i)) β) := by
  rw [worstRiskSupOfParam_def, worstRiskSup_def]
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  apply le_antisymm
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ quadFormOfEnvParam (θ i) β)
    rw [hi₀, ← quadFormOfEnvParam_shiftedEnvParam τ θ₀ (θ i₀) β]
    exact Finset.le_sup'
      (fun i ↦ quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i)) β) (Finset.mem_univ i₀)
  · refine Finset.sup'_le hne _ fun i _ ↦ ?_
    rw [quadFormOfEnvParam_shiftedEnvParam]
    have hle := Finset.le_sup' (fun j ↦ quadFormOfEnvParam (θ j) β) (Finset.mem_univ i)
    linarith [mul_le_mul_of_nonneg_left hle hτ]

/-- Set of global minimizers of `worstRiskSupOfParam τ θ₀ θ hk`. -/
def worstRiskMinimizersOfParam (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p) (hk : 0 < k) :
    Set (Fin p → ℝ) :=
  {β | IsMinOn (worstRiskSupOfParam τ θ₀ θ hk) Set.univ β}

lemma worstRiskMinimizersOfParam_def (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (hk : 0 < k) :
    worstRiskMinimizersOfParam τ θ₀ θ hk =
      {β | IsMinOn (worstRiskSupOfParam τ θ₀ θ hk) Set.univ β} := rfl

@[simp]
lemma mem_worstRiskMinimizersOfParam_iff (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (hk : 0 < k) (β : Fin p → ℝ) :
    β ∈ worstRiskMinimizersOfParam τ θ₀ θ hk ↔
      ∀ β', worstRiskSupOfParam τ θ₀ θ hk β ≤ worstRiskSupOfParam τ θ₀ θ hk β' := by
  simp [worstRiskMinimizersOfParam_def, isMinOn_univ_iff]

lemma worstRiskMinimizersOfParam_popEnvParam [MeasurableSpace Ω] {μ : Measure Ω}
    {Y₀ : Ω → ℝ} {X₀ : Ω → Fin p → ℝ} {Y : Fin k → Ω → ℝ} {X : Fin k → Ω → Fin p → ℝ}
    (hY₀ : MemLp Y₀ 2 μ) (hX₀ : ∀ j, MemLp (fun ω ↦ X₀ ω j) 2 μ)
    (hY : ∀ i, MemLp (Y i) 2 μ) (hX : ∀ i j, MemLp (fun ω ↦ X i ω j) 2 μ)
    (τ : ℝ) (hk : 0 < k) :
    worstRiskMinimizersOfParam τ (popEnvParam μ X₀ Y₀)
        (fun i ↦ popEnvParam μ (X i) (Y i)) hk =
      worstRiskMinimizers τ (predRisk μ Y₀ X₀) (fun i ↦ predRisk μ (Y i) (X i)) hk := by
  ext β
  simp only [mem_worstRiskMinimizersOfParam_iff, mem_worstRiskMinimizers_iff,
    worstRiskSupOfParam_def, worstRiskSup_def, predRisk_eq_quadFormOfEnvParam hY₀ hX₀,
    fun i ↦ predRisk_eq_quadFormOfEnvParam (hY i) (hX i)]

/-- Euclidean $\ell^2$ distance on `Fin p → ℝ`, matching `dist` on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def euclidDist {p : ℕ} (x y : Fin p → ℝ) : ℝ :=
  dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin p)) (WithLp.toLp 2 y)

lemma euclidDist_def {p : ℕ} (x y : Fin p → ℝ) :
    euclidDist x y =
      dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin p)) (WithLp.toLp 2 y) := rfl

lemma euclidDist_eq_sqrt {p : ℕ} (x y : Fin p → ℝ) :
    euclidDist x y = √(∑ i : Fin p, (x i - y i) ^ 2) := by
  rw [euclidDist_def, EuclideanSpace.dist_eq]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.dist_eq, sq_abs]

@[simp]
lemma euclidDist_self {p : ℕ} (x : Fin p → ℝ) : euclidDist x x = 0 := by
  simp [euclidDist_def]

lemma euclidDist_nonneg {p : ℕ} (x y : Fin p → ℝ) : 0 ≤ euclidDist x y :=
  dist_nonneg

lemma euclidDist_comm {p : ℕ} (x y : Fin p → ℝ) : euclidDist x y = euclidDist y x :=
  dist_comm _ _

lemma euclidDist_triangle {p : ℕ} (x y z : Fin p → ℝ) :
    euclidDist x z ≤ euclidDist x y + euclidDist y z :=
  dist_triangle _ _ _

lemma euclidDist_eq_zero {p : ℕ} {x y : Fin p → ℝ} : euclidDist x y = 0 ↔ x = y := by
  rw [euclidDist_def, dist_eq_zero]; exact (WithLp.equiv 2 (Fin p → ℝ)).symm.injective.eq_iff

lemma tendsto_iff_euclidDist_tendsto_zero {ι : Type*} {l : Filter ι} {p : ℕ}
    {x_n : ι → Fin p → ℝ} {x : Fin p → ℝ} :
    Tendsto x_n l (𝓝 x) ↔ Tendsto (fun n ↦ euclidDist (x_n n) x) l (𝓝 0) := by
  constructor
  · intro ht
    have hsq : Tendsto (fun n ↦ ∑ i : Fin p, (x_n n i - x i) ^ 2) l (𝓝 0) := by
      have h0 : ∑ _i : Fin p, (x _i - x _i) ^ 2 = 0 := by simp
      rw [← h0]
      exact tendsto_finsetSum _ fun i _ ↦
        (((tendsto_pi_nhds.mp ht) i).sub tendsto_const_nhds).pow 2
    simpa only [euclidDist_eq_sqrt, Real.sqrt_zero] using hsq.sqrt
  · intro ht
    rw [tendsto_pi_nhds]
    intro i
    have hbound (n : ι) : |x_n n i - x i| ≤ euclidDist (x_n n) x := by
      rw [euclidDist_eq_sqrt, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x_n n j - x j)) (Finset.mem_univ i))
    have habs : Tendsto (fun n ↦ |x_n n i - x i|) l (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ ↦ abs_nonneg _) hbound
    rw [tendsto_iff_norm_sub_tendsto_zero]; simpa only [Real.norm_eq_abs] using habs

/-- Euclidean point-to-set distance $\mathrm{dist}(x, S) = \inf_{y \in S} \|x - y\|_2$. -/
noncomputable def setEuclidDist {p : ℕ} (x : Fin p → ℝ) (S : Set (Fin p → ℝ)) : ℝ :=
  Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin p)) (WithLp.toLp 2 '' S)

lemma setEuclidDist_def {p : ℕ} (x : Fin p → ℝ) (S : Set (Fin p → ℝ)) :
    setEuclidDist x S =
      Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin p)) (WithLp.toLp 2 '' S) := rfl

@[simp]
lemma setEuclidDist_singleton {p : ℕ} (x y : Fin p → ℝ) :
    setEuclidDist x {y} = euclidDist x y := by
  simp [setEuclidDist_def, euclidDist_def]

lemma setEuclidDist_nonneg {p : ℕ} (x : Fin p → ℝ) (S : Set (Fin p → ℝ)) :
    0 ≤ setEuclidDist x S :=
  Metric.infDist_nonneg

lemma setEuclidDist_le_euclidDist_of_mem {p : ℕ} {x y : Fin p → ℝ} {S : Set (Fin p → ℝ)}
    (hy : y ∈ S) : setEuclidDist x S ≤ euclidDist x y :=
  Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ hy)

end MomentEstimationDefs

/-! ### Strong Law of Large Numbers for Empirical Moment Parameters -/

section StrongLawParams

variable {Ω : Type*} {p k : ℕ}

/-- Coordinatewise Strong Law of Large Numbers for empirical environment second moments:
for an i.i.d. sequence `{(Y_t, X_t)}` with `MemLp 2` components, `empEnvParam X Y m ω →
popEnvParam μ (X 0) (Y 0)` almost surely as `m → ∞`. -/
theorem ae_tendsto_empEnvParam [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → Fin p → ℝ}
    (hY : MemLp (Y 0) 2 μ) (hX : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on fun t ω ↦ (Y t ω, X t ω)))
    (hident : ∀ t, IdentDistrib (fun ω ↦ (Y t ω, X t ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun m ↦ empEnvParam X Y m ω) atTop (𝓝 (popEnvParam μ (X 0) (Y 0))) := by
  let φ : EnvParamIdx p → ℝ × (Fin p → ℝ) → ℝ
    | Sum.inl idx => fun z ↦ z.2 idx.1.1 * z.2 idx.1.2
    | Sum.inr (Sum.inl j) => fun z ↦ z.2 j * z.1
    | Sum.inr (Sum.inr ()) => fun z ↦ z.1 ^ 2
  have hφ_meas (e : EnvParamIdx p) : Measurable (φ e) := by
    cases e with
    | inl idx =>
      exact ((measurable_pi_apply idx.1.1).comp measurable_snd).mul
        ((measurable_pi_apply idx.1.2).comp measurable_snd)
    | inr e => cases e with
      | inl j => exact ((measurable_pi_apply j).comp measurable_snd).mul measurable_fst
      | inr _ => exact measurable_fst.pow_const 2
  have hφ_int (e : EnvParamIdx p) :
      Integrable (fun ω ↦ φ e (Y 0 ω, X 0 ω)) μ := by
    cases e with
    | inl idx => exact (hX idx.1.1).integrable_mul (hX idx.1.2)
    | inr e => cases e with
      | inl j => exact (hX j).integrable_mul hY
      | inr _ => exact hY.integrable_sq
  have hae (e : EnvParamIdx p) :
      ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ t ∈ Finset.range m, φ e (Y t ω, X t ω))
        atTop (𝓝 (∫ ω, φ e (Y 0 ω, X 0 ω) ∂μ)) :=
    strong_law_ae (fun t ω ↦ φ e (Y t ω, X t ω)) (hφ_int e)
      (fun i j hij ↦ (hindep hij).comp (hφ_meas e) (hφ_meas e))
      fun t ↦ (hident t).comp (hφ_meas e)
  filter_upwards [ae_all_iff.mpr hae] with ω hω
  rw [tendsto_pi_nhds]
  intro e
  cases e with
  | inl idx =>
    simpa only [smul_eq_mul, empEnvParam_def, popEnvParam_def, envParamOf_inl,
      empCovSecondMoment_apply, covSecondMoment_apply, φ] using hω (Sum.inl idx)
  | inr e => cases e with
    | inl j =>
      simpa only [smul_eq_mul, empEnvParam_def, popEnvParam_def, envParamOf_inr_inl,
        empCrossMoment_apply, crossMoment_apply, φ] using hω (Sum.inr (Sum.inl j))
    | inr u =>
      cases u
      simpa only [smul_eq_mul, empEnvParam_def, popEnvParam_def, envParamOf_inr_inr,
        empTargetSq_def, φ] using hω (Sum.inr (Sum.inr ()))

/-- Joint almost-sure SLLN convergence across all `k + 1` environments (without cross-environment
independence assumptions) as `n : Fin (k + 1) → ℕ` tends to `atTop`, i.e., as
`min_e n e → ∞`. -/
theorem ae_tendsto_multiEnvParam [MeasurableSpace Ω] {μ : Measure Ω}
    {Y_samp : Fin (k + 1) → ℕ → Ω → ℝ} {X_samp : Fin (k + 1) → ℕ → Ω → Fin p → ℝ}
    (hY : ∀ e, MemLp (Y_samp e 0) 2 μ) (hX : ∀ e j, MemLp (fun ω ↦ X_samp e 0 ω j) 2 μ)
    (hindep : ∀ e, Pairwise ((· ⟂ᵢ[μ] ·) on fun t ω ↦ (Y_samp e t ω, X_samp e t ω)))
    (hident : ∀ e t,
      IdentDistrib (fun ω ↦ (Y_samp e t ω, X_samp e t ω)) (fun ω ↦ (Y_samp e 0 ω, X_samp e 0 ω))
        μ μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : Fin (k + 1) → ℕ ↦ fun e ↦ empEnvParam (X_samp e) (Y_samp e) (n e) ω)
      atTop (𝓝 (fun e ↦ popEnvParam μ (X_samp e 0) (Y_samp e 0))) := by
  have hae (e : Fin (k + 1)) :=
    ae_tendsto_empEnvParam (hY e) (hX e) (hindep e) (hident e)
  filter_upwards [ae_all_iff.mpr hae] with ω hω
  rw [tendsto_pi_nhds]
  intro e
  have hproj : Tendsto (fun n : Fin (k + 1) → ℕ ↦ n e) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨fun _ ↦ b, fun n hn ↦ hn e⟩
  exact (hω e).comp hproj

end StrongLawParams

end Papers.arxiv_2307_15350
